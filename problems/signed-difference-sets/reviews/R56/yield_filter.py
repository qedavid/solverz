# Step 4: per row, per prime p | gcd(v, n), one order-p character chi of U: enumerate every
# X in Z[zeta_p][V], constant on the T3-orbits (orbitform.py), with coefficients in the fibre value set,
# total minimal support <= k, and XX^(-1) = n exactly. A character with no X kills the row.
# Usage: yield_filter.py <mode> [args]
#   modes: exists | ids N1,N2,... | open-count | sample <per-stratum> <seed> | all <from> <to>
import csv, re, sys, math, itertools, time, random, collections
from chan import Split, reduce, mul, weight_check, prime_factors
from orbitform import best_t
P = r'problems/signed-difference-sets/'
NODECAP = 300000; RAWCAP = 2000000; ROWSEC = 8
class Cut(Exception): pass

def order_p_characters(sp, p):
    seen = set()
    for c, u, ex in sp.characters():
        if u != p: continue
        key = min(tuple(j * e % p for e in ex) for j in range(1, p))
        if key in seen: continue
        seen.add(key); yield c, ex

def value_set(p, M, k, budget):
    """reduced value -> (trace norm, minimal support). Raw c_j in [-M, M], sum |c_j| <= k."""
    M = min(M, k)
    if (2 * M + 1) ** p > RAWCAP: return None
    out = {}
    for c in itertools.product(range(-M, M + 1), repeat=p):
        s = sum(abs(a) for a in c)
        if s > k: continue
        tr = p * sum(a * a for a in c) - sum(c) ** 2
        if tr > budget: continue
        key = reduce(c, p)
        if key not in out or out[key][1] > s: out[key] = (tr, s)
    return out

def norm_is(x, p, n):
    raw = list(x) + [0] * (p - len(x))
    conj = [raw[(-j) % p] for j in range(p)]
    return reduce(mul(raw, conj, p), p) == reduce([n] + [0] * (p - 1), p)

def channel_count(sp, p, k, orbs, deadline, stop_at=1):
    """Number of valid X found (stops at stop_at). Raises Cut."""
    n = sp.n
    orbs = sorted(orbs, key=len, reverse=True)
    L = [len(o) for o in orbs]
    budget = (p - 1) * n
    F = value_set(p, sp.U // p, k, budget)
    if F is None: raise Cut('value set')
    vals = sorted(((tr, s, key) for key, (tr, s) in F.items() if tr > 0))
    deg = p - 1
    nodes = [0]; found = [0]
    X = {}
    full = (1 << (budget + 1)) - 1
    traces = sorted({tr for tr, _, _ in vals})
    reach = [1] * (len(L) + 1)          # bit r of reach[i]: trace r is reachable with orbits i..
    for i in range(len(L) - 1, -1, -1):
        mk = reach[i + 1]
        for tr in traces:
            if L[i] * tr > budget: break
            mk |= (reach[i + 1] << (L[i] * tr)) & full
        reach[i] = mk
    def rec(i, rem, supp, S):
        if found[0] >= stop_at: return
        nodes[0] += 1
        if nodes[0] > NODECAP or time.time() > deadline: raise Cut('nodes')
        if rem == 0:
            if norm_is(S, p, n):
                Xraw = {h: list(a) + [0] * (p - len(a)) for h, a in X.items()}
                if weight_check(sp, Xraw, p): found[0] += 1
            return
        if i == len(L) or not (reach[i] >> rem) & 1: return
        rec(i + 1, rem, supp, S)
        for tr, s, key in vals:
            if L[i] * tr > rem: break
            if L[i] * s > supp: continue
            for h in orbs[i]: X[h] = key
            rec(i + 1, rem - L[i] * tr, supp - L[i] * s, tuple(a + L[i] * b for a, b in zip(S, key)))
            for h in orbs[i]: del X[h]
    rec(0, budget, k, tuple([0] * deg))
    return found[0], len(L), nodes[0]

def parse(key):
    m = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', key)
    return int(m.group(1)), int(m.group(2)), int(m.group(3)), [int(x) for x in m.group(4).split(',')]

def hypothesis(sp):
    """[(p, t, classes)] for the primes p | gcd(v, n) with an admissible t = 1 mod p acting nontrivially on V."""
    out = []
    if not sp.P or sp.V == 1: return out
    for p in sp.P:
        bt = best_t(sp, p)
        if bt: out.append((p, bt[0], bt[1]))
    return out

def test_row(v, k, lam, inv):
    """dead: for some p, no translate class has a channel. alive: every p has one. cut: undecided."""
    sp = Split(inv, k - lam)
    hyp = hypothesis(sp)
    if not hyp: return 'na', []
    deadline = time.time() + ROWSEC
    det, status = [], 'alive'
    for p, t, classes in hyp:
        res = []
        try:
            for g, orbs in classes:
                cnt, norb, nodes = channel_count(sp, p, k, orbs, deadline)
                res.append((norb, nodes, cnt))
                if cnt: break
            if all(c == 0 for _, _, c in res):
                det.append((p, sp.U, t, len(classes), [r[0] for r in res], 'none')); return 'dead', det
            det.append((p, sp.U, t, len(classes), res[-1][0], 'X'))
        except Cut as e:
            det.append((p, sp.U, t, len(classes), max(len(o) for g, o in classes), 'cut:' + str(e))); status = 'cut'
    return status, det

def main():
    mode = sys.argv[1]
    rows = list(csv.DictReader(open(P + 'instances.csv', encoding='utf-8')))
    pick = {}
    if mode == 'exists': sel = [r for r in rows if r['status'] == 'exists']
    elif mode == 'ids':
        ids = set(sys.argv[2].split(',')); sel = [r for r in rows if r['id'] in ids]
    else: sel = [r for r in rows if r['status'] == 'open']
    if mode == 'open-count':
        n_h = 0
        with open('open_hypothesis.tsv', 'w') as f:
            for r in sel:
                v, k, lam, inv = parse(r['key']); sp = Split(inv, k - lam)
                hyp = hypothesis(sp)
                if hyp:
                    n_h += 1
                    p, t, classes = min(hyp, key=lambda z: max(len(o) for g, o in z[2]))
                    f.write(chr(9).join(map(str, [r['id'], r['key'], int(len(inv) == 1), p, sp.U, sp.V, max(len(o) for g, o in classes)])) + chr(10))
        print('open rows', len(sel), 'with a nontrivial t for some p:', n_h); return
    if mode == 'sample':
        per, seed = int(sys.argv[2]), int(sys.argv[3])
        strata = collections.defaultdict(list)
        for line in open('open_hypothesis.tsv'):
            i, key, cyc, p, U, V, norb = line.rstrip().split('\t')
            b = 'orb<=10' if int(norb) <= 10 else ('orb11-40' if int(norb) <= 40 else 'orb>40')
            strata[('cyclic' if cyc == '1' else 'noncyclic', b)].append(i)
        rnd = random.Random(seed)
        for s in sorted(strata):
            for i in rnd.sample(strata[s], min(per, len(strata[s]))): pick[i] = s
            print('stratum', s, 'size', len(strata[s]))
        sel = [r for r in rows if r['id'] in pick]
    if mode == 'all':
        ids = [line.split('\t')[0] for line in open('open_hypothesis.tsv')][int(sys.argv[2]):int(sys.argv[3])]
        ids = set(ids); sel = [r for r in rows if r['id'] in ids]
    T0 = time.time(); res = collections.Counter()
    for r in sel:
        if time.time() - T0 > 1080: print('TIME CAP: stopped before', r['id']); break
        v, k, lam, inv = parse(r['key'])
        st, det = test_row(v, k, lam, inv)
        res[st + (' ' + str(pick[r['id']]) if pick else '')] += 1
        if not st.startswith('na') or mode == 'ids':
            print(r['id'], r['key'], f'n={k-lam}', st, det, pick.get(r['id'], ''), flush=True)
    print('rows', sum(res.values()), 'seconds', round(time.time() - T0, 1))
    for key in sorted(res): print('  ', key, res[key])
if __name__ == '__main__': main()
