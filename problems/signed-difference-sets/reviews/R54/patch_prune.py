# patch_prune.py: one-off edit of xrow.py: list pruning through small subgroups of the dual (arc consistency).
# For a subgroup S whose classes have a small product of list sizes, every assignment of S's classes passing all tests
# on subgroups of S is enumerated (xsearch2.exe, mark mode); a list element that occurs in none of them cannot occur
# in a solution (the tests are necessary conditions), so it is removed. Kept as a record of the change.
NL = chr(10)
s = open('xrow.py', encoding='utf-8').read()
if 'def prune_pass' in s:
    raise SystemExit('already patched')

def rep(old, new, count=1):
    global s
    assert s.count(old) >= 1, old
    s = s.replace(old, new, count)

# the subgroup of each non-cyclic check is kept with it (third field)
rep("        checks[max(inside)].append((len(S), [(q, classes[q]['emap'][reps]) for q in inside]))",
    "        checks[max(inside)].append((len(S), [(q, classes[q]['emap'][reps]) for q in inside], S))")
rep("        checks[nc - 1].append((v, [(q, classes[q]['emap']) for q in range(nc)]))",
    "        checks[nc - 1].append((v, [(q, classes[q]['emap']) for q in range(nc)], full))")
rep("            for size, parts in checks[p]:" + NL + "                t2 = np.zeros(size, dtype=np.int64)",
    "            for size, parts, _S in checks[p]:" + NL + "                t2 = np.zeros(size, dtype=np.int64)")
rep("    if full not in cyc_sets and not any(sz == v for sz, _ in checks[nc - 1]):",
    "    if full not in cyc_sets and not any(c3[0] == v for c3 in checks[nc - 1]):")

# the Rust call as a helper, with the mark field; then the pruning passes
a = s.index("    if engine == 'rust':")
b = s.index("        if not outp or not outp[0].startswith('status'): raise Cut('xsearch failed')")
helper = NL.join([
    "    def run_rust(pos, first, mark, seconds):",
    "        # the search on the classes at positions `pos` (a subgroup's classes, or all): returns the output lines",
    "        import subprocess",
    "        here = os.path.dirname(os.path.abspath(__file__))",
    "        os.makedirs(os.path.join(here, 'tmp'), exist_ok=True)",
    "        path = os.path.join(here, 'tmp', 'xs_%d.txt' % os.getpid())",
    "        mp = {p: i for i, p in enumerate(pos)}",
    "        inset = set(pos)",
    "        Sset = None if len(pos) == nc else frozenset().union(*[classes[p]['orb'] for p in pos])",
    "        with open(path, 'w') as f:",
    "            f.write('%d %d %d %d %d %d %d' % (v, k, 1 if first else 0, 1 if tests else 0, max(1, int(seconds)), len(pos), 1 if mark else 0) + NL)",
    "            for p in pos:",
    "                c = classes[p]",
    "                f.write('%d %d' % (c['w'], len(c['co'])) + NL)",
    "                f.write(' '.join(map(str, c['co'].ravel().tolist())) + NL)",
    "                f.write('%d' % len(sub_idx[p]) + NL)",
    "                for q, ix in sub_idx[p]: f.write(str(mp[q]) + ' ' + ' '.join(map(str, np.asarray(ix).tolist())) + NL)",
    "                chk = [c3 for c3 in checks[p] if Sset is None or c3[2] <= Sset]",
    "                f.write('%d' % len(chk) + NL)",
    "                for size, parts, _S in chk:",
    "                    f.write('%d %d' % (size, len(parts)) + NL)",
    "                    for q, ix in parts: f.write(str(mp[q]) + ' ' + ' '.join(map(str, np.asarray(ix).tolist())) + NL)",
    "        outp = subprocess.run([os.path.join(here, 'xsearch2.exe'), path], capture_output=True, text=True).stdout.split(NL)",
    "        try: os.remove(path)",
    "        except OSError: pass",
    "        return outp",
    "    def prune_pass(limit_log, seconds):",
    "        # arc consistency through the subgroups with a small product of list sizes; returns (changed, dead)",
    "        import math as _m",
    "        changed = False",
    "        for S in sorted(subs, key=len):",
    "            if len(S) == 1 or time.time() > deadline: continue",
    "            pos = [p for p in range(nc) if classes[p]['rep'] in S]",
    "            if len(pos) < 3: continue",
    "            if sum(_m.log(max(1, len(classes[p]['co']))) for p in pos) > limit_log: continue",
    "            outp = run_rust(pos, False, True, seconds)",
    "            if not outp or not outp[0].startswith('status') or outp[0].split()[1] != 'complete': continue",
    "            info['prune_calls'] = info.get('prune_calls', 0) + 1",
    "            for l in outp[1:]:",
    "                if not l.startswith('used'): continue",
    "                t = l.split(); p = pos[int(t[1])]; keep = [int(x) for x in t[2:]]",
    "                if len(keep) < len(classes[p]['co']):",
    "                    classes[p]['co'] = classes[p]['co'][keep]; changed = True",
    "                    if not keep: return changed, True",
    "        return changed, False",
    "    if engine == 'rust' and prune and tests and not count_all:",
    "        import math as _m",
    "        before = [len(c['co']) for c in classes]",
    "        for _round in range(4):",
    "            ch, dead = prune_pass(_m.log(prune_limit), 20)",
    "            if dead:",
    "                info.update(sizes_before_pruning=before, wall=round(time.time() - t0, 1), nodes=0)",
    "                return dict(status='none', reason='complete: a list is empty after pruning through subgroups (no assignment on a subgroup passes its tests)', **info)",
    "            if not ch: break",
    "        info['sizes_before_pruning'] = before; info['sizes'] = [len(c['co']) for c in classes]",
    "    if engine == 'rust':",
    "        left = max(1, int(deadline - time.time()))",
    "        outp = run_rust(list(range(nc)), not count_all, False, left)",
    ""])
s = s[:a] + helper + s[b:]
rep("count_all=False, engine='rust', reorder=False):", "count_all=False, engine='rust', reorder=False, prune=False, prune_limit=3_000_000):")
open('xrow.py', 'w', encoding='utf-8').write(s)
print('patched')
