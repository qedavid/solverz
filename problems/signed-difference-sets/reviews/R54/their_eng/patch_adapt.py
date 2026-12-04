# One-off patch: adds the adaptive ideal search to spec4.py (branch over the conjugate pairs of primes; a node is
# closed when the lattice of the constraints so far has few enough vectors of trace norm phi(M) n to list them all).
s = open('spec4.py', encoding='utf-8').read()

old = "        qch = [sum(c, ()) for c in itertools.product(*per)]\n        choices.append((q, P, qch))\n"
new = ("        cnt = math.prod(len(o) for o in per)\n"
       "        qch = [sum(c, ()) for c in itertools.product(*per)] if cnt <= ADAPT_FROM else None\n"
       "        choices.append((q, P, qch, per, cnt))\n")
assert old in s; s = s.replace(old, new)

old = "    nideals = math.prod(len(c[2]) for c in choices)\n    st['ideals'] = st.get('ideals', 0) + nideals\n    if nideals > IDEAL_CAP: raise Cut(f'ideals {nideals}')\n"
new = "    nideals = math.prod(c[4] for c in choices)\n    st['ideals'] = st.get('ideals', 0) + nideals\n"
assert old in s; s = s.replace(old, new)

old = "    sols = []\n    combos = list(itertools.product(*[c[2] for c in choices]))\n"
new = '''    sols = []
    if nideals > ADAPT_FROM:
        # adaptive: branch over the conjugate pairs of primes; close a node as soon as every vector of trace norm
        # phi(M) n of its lattice can be listed (a solution has exactly one exponent vector, so nothing is lost)
        pairs = [(q, P, opts) for (q, P, _, per, _) in choices for opts in per]
        pairs.sort(key=lambda t: len(t[2]))
        Gline = ' '.join(str(int(x)) for x in np.array(G, dtype=object).ravel())
        path = os.path.join(HERE, 'tmp', 'latad_%d.txt' % os.getpid())
        os.makedirs(os.path.dirname(path), exist_ok=True)
        def run_one(W, cap):
            with open(path, 'w') as f:
                f.write('%d 1 %d %d' % (d, target, cap) + chr(10) + Gline + chr(10) + ' '.join(map(str, W.ravel().tolist())) + chr(10))
            out = subprocess.run([LATMIN, path], capture_output=True, text=True).stdout.split(chr(10))
            ok, vecs = None, []
            for line in out:
                if line.startswith('L'): ok = line.split()[2] == 'ok'
                elif line.startswith('v'):
                    p = line.split()
                    if int(p[1]) == target: vecs.append(np.array([int(t) for t in p[2:]], dtype=object) @ Bas)
            if ok is None: raise Cut('latmin failed')
            return ok, vecs
        def node(t, rows):
            if time.time() > deadline: raise Cut('time')
            st['lattices'] = st.get('lattices', 0) + 1
            if st['lattices'] > ADAPT_LATTICES: raise Cut('adaptive lattices')
            W = dual_basis(hnf_mod(np.vstack(rows), N), N) if rows else np.eye(d, dtype=np.int64)
            last = t == len(pairs)
            ok, vecs = run_one(W, FP_NODES if last else ADAPT_CAP)
            if ok:
                for al in vecs:
                    if R.is_norm(al, n): sols.append(tuple(int(x) for x in al))
                return
            if last: raise Cut('fp nodes')
            q, P, opts = pairs[t]
            for opt in opts:
                new = []
                for i, a in opt:
                    if a == 0: continue
                    T_, A = block(q, P, i, a)
                    new.append((N // q ** A) * T_)
                node(t + 1, rows + new)
        try: node(0, [])
        finally:
            try: os.remove(path)
            except OSError: pass
        sols = sorted(set(sols))
        return np.array(sols, dtype=np.int64).reshape(len(sols), R.d)
    combos = list(itertools.product(*[c[2] for c in choices]))
'''
assert old in s; s = s.replace(old, new)

old = "        for (q, P, _), vec in zip(choices, combo):\n"
new = "        for (q, P, _, _, _), vec in zip(choices, combo):\n"
assert s.count(old) == 1; s = s.replace(old, new)
old = "        perms = {sx: [prime_perm(P, sx) for (q, P, _) in choices] for sx in stab}\n"
new = "        perms = {sx: [prime_perm(P, sx) for (q, P, _, _, _) in choices] for sx in stab}\n"
assert old in s; s = s.replace(old, new)

old = "STATS = {}\n"
new = ("STATS = {}\nADAPT_FROM = 3000         # more ideals than this: adaptive branch-and-close instead of one lattice per ideal\n"
       "ADAPT_CAP = 20000         # Fincke-Pohst nodes allowed when trying to close an inner node\n"
       "ADAPT_LATTICES = 200000   # lattices allowed in one adaptive search\n")
assert old in s; s = s.replace(old, new, 1)
open('spec4.py', 'w', encoding='utf-8').write(s)
print('patched')
