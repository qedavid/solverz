"""Brief 5: are the search round's congruence lattices the same as mine?
For a row, both generators give branch items, each a list of options, each option a list of congruences. Two options
are the same lattice iff a basis of one meets the congruences of the other and the indices in Z^r agree. Items are
matched up to order, and options up to the orientation of the pair (a <-> e - a).
Usage: python lateq.py <out.tsv> <tasks file 'id mode ...'> [limit]"""
import sys, os, random
HERE = os.path.dirname(os.path.abspath(__file__))
SRC = r"F:/WIN_DATA/Documents/Coding/solverz/problems/signed-difference-sets/scratch/ideator/2026-11-15-search"
sys.path.insert(0, HERE); sys.path.append(SRC)
import gen5
from run5 import instances

def basis(r, rels):
    """Exact basis of {b in Z^r : row.b = 0 mod m for all (q, m, row)} and its index."""
    B = [[int(i == j) for j in range(r)] for i in range(r)]; index = 1
    for q, m, row in rels:
        t = [sum(x * y for x, y in zip(b, row)) % m for b in B]
        best = None
        for i, ti in enumerate(t):
            if ti == 0: continue
            pc = 1
            while ti % (pc * q) == 0: pc *= q
            if best is None or pc < best[0]: best = (pc, i)
        if best is None: continue
        pc, i0 = best; m2 = m // pc; inv = pow(t[i0] // pc, -1, m2)
        for i in range(r):
            if i == i0 or t[i] == 0: continue
            c = (t[i] // pc) * inv % m2
            if c: B[i] = [(x - c * y) % (m * 1) if False else x - c * y for x, y in zip(B[i], B[i0])]
        B[i0] = [x * m2 for x in B[i0]]
        index *= m2
        # keep entries small: the lattice contains m Z^r only for this modulus, so no reduction here (exact bigints)
    return B, index

def inside(B, rels):
    return all(sum(x * y for x, y in zip(b, row)) % m == 0 for b in B for q, m, row in rels)

def same(o1, o2, r, cache):
    k1, k2 = id(o1), id(o2)
    if k1 not in cache: cache[k1] = basis(r, o1)
    if k2 not in cache: cache[k2] = basis(r, o2)
    (B1, i1), (B2, i2) = cache[k1], cache[k2]
    return i1 == i2 and inside(B1, o2) and inside(B2, o1)

def compare(row, mode):
    v, k, lam, f = row['v'], row['k'], row['lam'], row['f']
    mine = gen5.build(v, k, lam, f, 'full' if mode == 'full' else 'orbit', maxd=400)
    if mode == 'full':
        import gen4
        theirs = gen4.build(v, k, lam, tuple(f), verbose=False, maxd=400)
    else:
        import gen3
        theirs = gen3.build(v, k, lam, tuple(f), verbose=False, maxd=400)
    if mine in (None, 'DEAD') or theirs in (None, 'dead'): return f"SKIP mine={mine if not isinstance(mine, dict) else 'ok'} theirs={theirs if not isinstance(theirs, dict) else 'ok'}"
    r = mine['r']
    if r != theirs['r'] or mine['w'] != theirs['w']: return f"DIFFER cells r={r}/{theirs['r']}"
    if (mine['s'], mine['size'], mine['n'], mine['box'], mine['Q']) != (theirs['s'], theirs['v'], theirs['n'], theirs['cu'], theirs['qq']):
        return "DIFFER header"
    A, Bt = mine['items'], [list(o) for o in theirs['items']]
    if len(A) != len(Bt): return f"DIFFER items {len(A)}/{len(Bt)}"
    cache = {}; used = set(); nopt = 0
    for it in A:
        hit = None
        for j, jt in enumerate(Bt):
            if j in used or len(jt) != len(it): continue
            if all(same(a, b, r, cache) for a, b in zip(it, jt)) or all(same(a, b, r, cache) for a, b in zip(it, jt[::-1])):
                hit = j; break
        if hit is None: return f"DIFFER an item of mine ({len(it)} options) has no partner"
        used.add(hit); nopt += len(it)
    return f"SAME r={r} items={len(A)} options={nopt} primes={mine['used']}"

if __name__ == "__main__":
    out, tasks = sys.argv[1], sys.argv[2]
    limit = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 9
    inst = instances()
    done = {l.split('\t')[0] for l in open(out, encoding='utf-8')} if os.path.exists(out) else set()
    with open(out, 'a', encoding='utf-8') as fo:
        for l in list(open(tasks, encoding='utf-8'))[:limit]:
            rid, mode = l.split()[:2]
            if rid in done: continue
            try: res = compare(inst[rid], mode)
            except Exception as ex: res = f"ERROR {type(ex).__name__} {ex}"
            fo.write(f"{rid}\t{mode}\t({inst[rid]['v']},{inst[rid]['k']},{inst[rid]['lam']}) {inst[rid]['f']}\t{res}\n"); fo.flush()
