# xrow.py: independent exact decision of one row SDS(v, k, lam, [a1,..,ar]) from the exact lists of xeng.py.
# Own code (brief 4). D in {0,+-1}^G with D D^(-1) = n + lam G  <=>  chi_0(D) = +-s, |chi(D)|^2 = n for chi != 1.
# Every chi(D) of order w is one of the alpha in Z[zeta_w] with alpha conj(alpha) = n (xeng.full_list, exact).
# Depth-first over the Galois classes of characters; at every completed subgroup H of the dual the partial inversion
# sum_{chi in H} chi(D) conj(chi)(g) = |H| * D(g + H^perp) is tested (divisible by |H|, |.| <= v/|H|, support count).
# Translation: the basis characters of prime-power order take their values up to rotation (CRT); sign: s >= 0.
import sys, os, math, time, itertools, json, re
import numpy as np
import xeng as X

class Cut(Exception):
    pass
NL = chr(10)

LIST_CACHE = {}
LIST_SEC = 600
def get_list(w, n):
    key = (w, n)
    if key not in LIST_CACHE:
        path = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lists', 'x_%d_%d.npy' % (w, n))
        if os.path.exists(path): LIST_CACHE[key] = np.load(path)
        else:
            t0 = time.time(); X.DEADLINE = t0 + LIST_SEC
            try: L = X.full_list(w, n)
            except X.Timeout: raise Cut('list (%d,%d) timeout' % (w, n))
            finally: X.DEADLINE = None
            A = np.array(L, dtype=np.int64).reshape(len(L), X.euler_phi(w))
            LIST_CACHE[key] = A
            if time.time() - t0 > 3 and A.size < 3_000_000: np.save(path, A)
    return LIST_CACHE[key]

def parse_key(key):
    m = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', key)
    return [int(x) for x in m.group(4).split(',')], int(m.group(2)), int(m.group(3))

def autocorr_ok(inv, k, lam, Dflat):
    D = np.array(Dflat, dtype=np.int64).reshape(inv)
    if int(np.abs(D).max()) > 1 or int(np.abs(D).sum()) != k: return False
    for idx in np.ndindex(*inv):
        sh = D
        for ax, s in enumerate(idx): sh = np.roll(sh, -s, axis=ax)
        if int((sh * D).sum()) != (k if not any(idx) else lam): return False
    return True

def decide(inv, k, lam, sec=300, sub_cap=3000, normalise=True, tests=True, count_all=False, engine='rust', reorder=False, prune=False, prune_limit=3_000_000):
    """Returns dict(status = none | set | cut, ...). With count_all: counts every D (normalised) instead of stopping."""
    t0 = time.time(); deadline = t0 + sec
    v = math.prod(inv); n = k - lam
    info = dict(v=v, n=n)
    s2 = n + lam * v
    s = math.isqrt(s2) if s2 >= 0 else -1
    if s < 0 or s * s != s2: return dict(status='none', reason='n + lam v is not a square', **info)
    E = math.lcm(*inv)
    els = list(itertools.product(*[range(a) for a in inv]))
    wts = [E // a for a in inv]
    r = len(inv)
    def pair(u, g): return sum(u[i] * g[i] * wts[i] for i in range(r)) % E
    U = X.units(E)
    basis = set()
    for i, a in enumerate(inv):
        for p in X.prime_factors(a):
            pa = p ** X.valuation(a, p)
            u = [0] * r; u[i] = a // pa; basis.add(tuple(u))
    seen, classes = set(), []
    for u in els:
        if u in seen: continue
        orb = {tuple(t * x % a for x, a in zip(u, inv)) for t in U}
        seen |= orb
        hit = sorted(orb & basis)
        rep = hit[0] if hit else min(orb)
        g = math.gcd(E, *[x * w for x, w in zip(rep, wts)]) if any(rep) else E
        w = E // g
        emap = np.array([(pair(rep, h) // g) % w for h in els], dtype=np.int64)
        classes.append(dict(rep=rep, w=w, emap=emap, orb=orb, norm=bool(hit) and normalise))
    classes.sort(key=lambda c: (c['w'], c['rep']))
    assert classes[0]['w'] == 1
    nc = len(classes)
    # lists and contributions
    for c in classes:
        w = c['w']
        if w == 1:
            c['co'] = np.array([[s]], dtype=np.int64); continue
        L = get_list(w, n)
        if len(L) == 0:
            return dict(status='none', reason='no alpha in Z[zeta_%d] with alpha conj(alpha) = %d' % (w, n), empty=(w, n), **info)
        if c['norm']:
            R = X.Ring.get(w)
            mu = w if w % 2 == 0 else 2 * w
            rots = [R.root_matrix(j * (mu // w)) for j in range(1, w)]          # multiplication by zeta_w^j
            keep = np.ones(len(L), dtype=bool)
            Lt = [tuple(a) for a in L.tolist()]
            for Rm in rots:
                Im = (L @ Rm).tolist()
                for i2 in range(len(L)):
                    if keep[i2] and tuple(Im[i2]) < Lt[i2]: keep[i2] = False
            L = L[keep]
        R = X.Ring.get(w)
        TR = np.array([[R.tr[(j - e) % w] for e in range(w)] for j in range(R.d)], dtype=np.int64)   # Tr(zeta^j zeta^-e)
        c['co'] = L @ TR
    info['sizes'] = [len(c['co']) for c in classes]
    # subgroups of the dual
    def add(a, b): return tuple((x + y) % m for x, y, m in zip(a, b, inv))
    zero = tuple([0] * r)
    def close(S, u):
        S = set(S); cur = [zero]; x = u
        cyc = [zero]
        while x != zero: cyc.append(x); x = add(x, u)
        return frozenset(add(a, b) for a in S for b in cyc)
    subs = {frozenset([zero])}
    queue = [frozenset([zero])]
    capped = False
    while queue and tests:
        S = queue.pop()
        for c in classes[1:]:
            if c['rep'] in S: continue
            T = close(S, c['rep'])
            if T not in subs:
                if len(subs) >= sub_cap: capped = True; break
                subs.add(T); queue.append(T)
        if capped: break
    full = frozenset(els)
    subs.add(full)
    info['subgroups'] = len(subs); info['subgroups_capped'] = capped
    if reorder:
        # greedy order: repeatedly the subgroup whose unplaced classes have the smallest product of list sizes;
        # inside a subgroup by character order, so every class still comes after the classes inside its <chi>
        import math as _m
        inside_of = [[q for q, c in enumerate(classes) if c['rep'] in S] for S in subs]
        sizes_of = [len(S) for S in subs]
        lg = [_m.log(max(1, len(c['co']))) for c in classes]
        placed, order = {0}, [0]
        while len(order) < nc:
            best = None
            for ins, sz in zip(inside_of, sizes_of):
                rest = [q for q in ins if q not in placed]
                if not rest: continue
                key = (round(sum(lg[q] for q in rest), 9), sz)
                if best is None or key < best[0]: best = (key, rest)
            for q in sorted(best[1], key=lambda q: (classes[q]['w'], q)):
                placed.add(q); order.append(q)
        classes = [classes[q] for q in order]
    info['sizes'] = [len(c['co']) for c in classes]
    cyc_reps, sub_idx = [None] * nc, [None] * nc
    for p, c in enumerate(classes):
        w = c['w']
        reps = np.array([int(np.nonzero(c['emap'] == e)[0][0]) for e in range(w)])
        cyc_reps[p] = reps
        H = close([zero], c['rep'])
        sub_idx[p] = [(q, c2['emap'][reps]) for q, c2 in enumerate(classes) if q != p and c2['rep'] in H]
        assert all(q < p for q, _ in sub_idx[p]) and len(H) == w
        c['H'] = H
    checks = [[] for _ in range(nc)]
    cyc_sets = {c['H'] for c in classes}
    for S in subs:
        if S in cyc_sets: continue
        inside = [q for q, c in enumerate(classes) if c['rep'] in S]
        sig = {}
        for gi in range(v):
            sig.setdefault(tuple(int(classes[q]['emap'][gi]) for q in inside), gi)
        assert len(sig) == len(S)
        reps = np.array(sorted(sig.values()))
        checks[max(inside)].append((len(S), [(q, classes[q]['emap'][reps]) for q in inside], S))
    if full not in cyc_sets and not any(c3[0] == v for c3 in checks[nc - 1]):
        checks[nc - 1].append((v, [(q, classes[q]['emap']) for q in range(nc)], full))
    # hash of the lists by residues mod w
    for c in classes:
        w = c['w']; d = {}
        res = c['co'] % w
        for j in range(len(res)): d.setdefault(res[j].tobytes(), []).append(j)
        c['sig'] = d
    chosen = [None] * nc
    found = []
    nodes = 0
    def ok_sums(tot, size):
        if (tot % size).any(): return False
        if not tests and size != v: return True            # control mode: integrality only, everything else at the leaf
        f = v // size
        q = np.abs(tot // size)
        if int(q.max()) > f: return False
        sa = int(q.sum())
        if sa > k or (k - sa) % 2: return False
        return int((2 * ((f - q) // 2)).sum()) >= k - sa
    def rec(p):
        nonlocal nodes
        if p == nc:
            tot = np.zeros(v, dtype=np.int64)
            for q, c in enumerate(classes): tot += chosen[q][c['emap']]
            assert not (tot % v).any()
            D = tot // v
            assert autocorr_ok(inv, k, lam, D), 'leaf is not an SDS'
            found.append(D)
            return
        c = classes[p]; w = c['w']
        base = np.zeros(w, dtype=np.int64)
        for q, ix in sub_idx[p]: base += chosen[q][ix]
        cands = c['sig'].get(((-base) % w).tobytes())
        if not cands: return
        co = c['co']
        for j in cands:
            nodes += 1
            if not (nodes & 255) and time.time() > deadline: raise Cut('time')
            cj = co[j]
            if not ok_sums(base + cj, w): continue
            chosen[p] = cj
            good = True
            for size, parts, _S in checks[p]:
                t2 = np.zeros(size, dtype=np.int64)
                for q, ix in parts: t2 += chosen[q][ix]
                if not ok_sums(t2, size): good = False; break
            if good:
                rec(p + 1)
                if found and not count_all: return
        chosen[p] = None
    def run_rust(pos, first, mark, seconds):
        # the search on the classes at positions `pos` (a subgroup's classes, or all): returns the output lines
        import subprocess
        here = os.path.dirname(os.path.abspath(__file__))
        os.makedirs(os.path.join(here, 'tmp'), exist_ok=True)
        path = os.path.join(here, 'tmp', 'xs_%d.txt' % os.getpid())
        mp = {p: i for i, p in enumerate(pos)}
        inset = set(pos)
        Sset = None if len(pos) == nc else frozenset().union(*[classes[p]['orb'] for p in pos])
        with open(path, 'w') as f:
            f.write('%d %d %d %d %d %d %d' % (v, k, 1 if first else 0, 1 if tests else 0, max(1, int(seconds)), len(pos), 1 if mark else 0) + NL)
            for p in pos:
                c = classes[p]
                f.write('%d %d' % (c['w'], len(c['co'])) + NL)
                f.write(' '.join(map(str, c['co'].ravel().tolist())) + NL)
                f.write('%d' % len(sub_idx[p]) + NL)
                for q, ix in sub_idx[p]: f.write(str(mp[q]) + ' ' + ' '.join(map(str, np.asarray(ix).tolist())) + NL)
                chk = [c3 for c3 in checks[p] if Sset is None or c3[2] <= Sset]
                f.write('%d' % len(chk) + NL)
                for size, parts, _S in chk:
                    f.write('%d %d' % (size, len(parts)) + NL)
                    for q, ix in parts: f.write(str(mp[q]) + ' ' + ' '.join(map(str, np.asarray(ix).tolist())) + NL)
        outp = subprocess.run([os.path.join(here, 'xsearch2.exe'), path], capture_output=True, text=True).stdout.split(NL)
        try: os.remove(path)
        except OSError: pass
        return outp
    def prune_pass(limit_log, seconds):
        # arc consistency through the subgroups with a small product of list sizes; returns (changed, dead)
        import math as _m
        changed = False
        for S in sorted(subs, key=len):
            if len(S) == 1 or time.time() > t0 + 0.4 * sec: continue
            pos = [p for p in range(nc) if classes[p]['rep'] in S]
            if len(pos) < 3: continue
            if sum(_m.log(max(1, len(classes[p]['co']))) for p in pos) > limit_log: continue
            outp = run_rust(pos, False, True, seconds)
            if not outp or not outp[0].startswith('status') or outp[0].split()[1] != 'complete': continue
            info['prune_calls'] = info.get('prune_calls', 0) + 1
            for l in outp[1:]:
                if not l.startswith('used'): continue
                t = l.split(); p = pos[int(t[1])]; keep = [int(x) for x in t[2:]]
                if len(keep) < len(classes[p]['co']):
                    classes[p]['co'] = classes[p]['co'][keep]; changed = True
                    if not keep: return changed, True
        return changed, False
    if engine == 'rust' and prune and tests and not count_all:
        import math as _m
        before = [len(c['co']) for c in classes]
        for _round in range(4):
            ch, dead = prune_pass(_m.log(prune_limit), 20)
            if dead:
                info.update(sizes_before_pruning=before, wall=round(time.time() - t0, 1), nodes=0)
                return dict(status='none', reason='complete: a list is empty after pruning through subgroups (no assignment on a subgroup passes its tests)', **info)
            if not ch: break
        info['sizes_before_pruning'] = before; info['sizes'] = [len(c['co']) for c in classes]
    if engine == 'rust':
        left = max(1, int(deadline - time.time()))
        outp = run_rust(list(range(nc)), not count_all, False, left)
        if not outp or not outp[0].startswith('status'): raise Cut('xsearch failed')
        hd = outp[0].split(); status = hd[1]; nodes = int(hd[3]); cnt = int(hd[5])
        info.update(nodes=nodes, wall=round(time.time() - t0, 1))
        sols = [[int(x) for x in l.split()[1:]] for l in outp[1:] if l.startswith('sol')]
        for ch in sols:
            tot = np.zeros(v, dtype=np.int64)
            for q, c in enumerate(classes): tot += c['co'][ch[q]][c['emap']]
            assert not (tot % v).any()
            D = tot // v
            assert autocorr_ok(inv, k, lam, D), 'leaf is not an SDS'
            found.append(D)
        if status == 'cut' and not found: return dict(status='cut', reason='time', **info)
        if found:
            D = found[0]
            digits = ''.join('+' if x == 1 else ('-' if x == -1 else '0') for x in D.tolist())
            return dict(status='set', set=digits, count=cnt, **info)
        return dict(status='none', reason='complete search over the exact lists: no D', **info)
    try: rec(0)
    except Cut as e:
        return dict(status='cut', reason=str(e), nodes=nodes, wall=round(time.time() - t0, 1), **info)
    info.update(nodes=nodes, wall=round(time.time() - t0, 1))
    if found:
        D = found[0]
        digits = ''.join('+' if x == 1 else ('-' if x == -1 else '0') for x in D.tolist())
        return dict(status='set', set=digits, count=len(found), **info)
    return dict(status='none', reason='complete search over the exact lists: no D', **info)

if __name__ == '__main__':
    inv, k, lam = parse_key(sys.argv[1]); sec = float(sys.argv[2]) if len(sys.argv) > 2 else 300
    try: res = decide(inv, k, lam, sec)
    except Cut as e: res = dict(status='cut', reason=str(e))
    print(json.dumps(res, default=str))
