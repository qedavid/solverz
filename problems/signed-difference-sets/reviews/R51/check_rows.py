"""Independent check of the 77 C46 rows: statements vs instances.csv and settle list,
certificate validity, and the type check / total re-derived with own code (multisets, no pruning)."""
import csv, re, math, itertools, sys
from rowparse import parse_all, PROB

MAPAIRS = [(2,1),(2,2),(2,4),(2,8),(2,16),(2,32),(2,64),(2,128),(3,1),(3,3),(3,9),(3,27),(3,81),
           (5,1),(5,5),(5,25),(7,1),(7,7),(7,49),(11,1),(11,11),(13,1),(13,13),(17,1),(19,1)]

def isprime(n):
    return n >= 2 and all(n % d for d in range(2, int(n**0.5) + 1))

def vp(n, p):
    n = abs(n); e = 0
    if n == 0: return 99
    while n % p == 0: n //= p; e += 1
    return e

def maxMarked(c, y):
    return c if (c - y) % 2 == 0 else c - 1

def image_size(ms, ds, A):
    gens = []
    for j in range(len(ms)):
        gens.append(tuple((A[t][j] % ds[t]) for t in range(len(ds))))
    seen = {tuple([0] * len(ds))}; frontier = list(seen)
    while frontier:
        nf = []
        for x in frontier:
            for g in gens:
                y = tuple((x[t] + g[t]) % ds[t] for t in range(len(ds)))
                if y not in seen: seen.add(y); nf.append(y)
        frontier = nf
    return len(seen)

def types_ok(wt, p, q, c, dmax):
    w0, w1, w2, w3, wA, wM = wt
    worst = None; ncos = 0
    for cls in range(q):
        vals = [y for y in range(-c, c + 1) if (y - cls) % q == 0]
        for tup in itertools.combinations_with_replacement(vals, p):
            S = sum(tup); T = sum(y * y for y in tup)
            if p * T - S * S > dmax: continue
            ncos += 1
            row = w0 + w1 * S + w2 * S * S + sum(w3 * y * y + wA * abs(y) - wM * maxMarked(c, y) for y in tup)
            if worst is None or row < worst[0]: worst = (row, tup)
    return worst, ncos

def main():
    rows = parse_all()
    inst = {r["id"]: r for r in csv.DictReader(open(PROB + "/instances.csv", encoding="utf-8"))}
    settle = [l.rstrip("\n").split("\t") for l in open(PROB + "/scratch/p16/settle-i24.tsv", encoding="utf-8") if l.strip()]
    sids = [int(x[0][1:]) for x in settle]
    bad = 0
    def fail(*a):
        nonlocal bad; bad += 1; print("FAIL", *a)
    ids = [r["id"] for r in rows]
    if len(set(ids)) != len(ids): fail("duplicate ids in Lean")
    if sorted(ids) != sorted(sids) or len(set(sids)) != len(sids): fail("settle list != Lean rows", set(ids) ^ set(sids))
    for x in settle:
        nid = int(x[0][1:])
        if x[1] != "none" or x[3] != "SignedDifferenceSets.MaCosetCountRows.N%d.not_hasSDS" % nid: fail("settle entry", x)
    out = []
    for r in rows:
        nid = r["id"]; I = inst.get("N%d" % nid)
        if I is None: fail(nid, "not in instances"); continue
        m = re.match(r"SDS\((\d+),(-?\d+),(-?\d+),\[([\d,]*)\]\)", I["key"])
        v, k, lam = int(m.group(1)), int(m.group(2)), int(m.group(3)); ms = [int(t) for t in m.group(4).split(",")]
        if I["status"] != "open" or not I["source"].startswith("Open@"): fail(nid, "status", I["status"], I["source"])
        if r["stmt_group"] != ms or r["stmt_k"] != k or r["stmt_lam"] != lam: fail(nid, "statement vs key", r["stmt_group"], r["stmt_k"], r["stmt_lam"], I["key"])
        if r["w_id"] != nid or r["w_ms"] != ms or r["w_k"] != k or r["w_lam"] != lam: fail(nid, "w vs key")
        if math.prod(ms) != v: fail(nid, "v")
        if r["n_theorems"] != 1 or r["n_defs"] != 0 or not r["by"]: fail(nid, "file block shape")
        p, rr, i, e, b, ks, A, P, s, wt = (r[x] for x in ("p", "r", "i", "e", "b", "ks", "A", "P", "s", "wt"))
        n = k - lam
        ds = [rr * p] + ks
        ok = (isprime(p) and rr > 0 and i > 0 and ks != [] and all((p**i + 1) % d == 0 for d in ks)
              and (p, rr) in MAPAIRS and rr == p ** vp(rr, p) and v % (rr * p * math.prod(ks)) == 0
              and n % p**e == 0 and 2 * b <= e and s * s == k + lam * (v - 1) and wt[4] >= 0 and wt[5] >= 0)
        if not ok: fail(nid, "Valid scalar part")
        if len(A) != len(ds) or any(len(a) > len(ms) for a in A): fail(nid, "A shape")
        A = [a + [0] * (len(ms) - len(a)) for a in A]  # Lean: headD 0 pads short forms with 0
        if any((A[t][j] * ms[j]) % ds[t] for t in range(len(ds)) for j in range(len(ms))): fail(nid, "map not well defined")
        H = rr * p * math.prod(ks)
        if image_size(ms, ds, A) != H: fail(nid, "map not onto")
        c = v // H
        Q0 = k + lam * (c - 1); Q1 = k + lam * (p * c - 1); dmax = p * Q0 - Q1
        if dmax != (p - 1) * n: fail(nid, "dmax identity")
        total = wt[0] * (rr * math.prod(ks)) + wt[1] * s + wt[2] * Q1 + wt[3] * Q0 + (wt[4] - wt[5]) * k
        worst, ncos = types_ok(wt, p, p**b, c, dmax)
        if worst is None or worst[0] < 0: fail(nid, "types", worst)
        if total >= 0: fail(nid, "total", total)
        bmax = vp(n, p) // 2
        out.append((nid, v, k, lam, ms, p, rr, ks, b, bmax, c, dmax, s, total, worst[0], ncos))
    print("id v k lam ms p r ks b bmax c dmax s total minrow ncosets")
    for o in out: print(*o)
    print("rows", len(rows), "fails", bad)

main()
