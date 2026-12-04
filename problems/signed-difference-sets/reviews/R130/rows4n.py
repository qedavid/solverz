"""Check each theorem of reviews/R121/Cases4n.lean against instances.csv, independently of the docstrings.
Usage: python -I rows4n.py <Cases4n.lean> <instances.csv>"""
import csv, re, sys
from math import prod

def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n**0.5) + 1))

src = open(sys.argv[1], encoding="utf-8").read()
rows = {r["id"]: r for r in csv.DictReader(open(sys.argv[2], encoding="utf-8"))}
blocks = re.findall(r"/-- (N\d+) (SDS\([^)]*\)): p = (\d+), s = (\d+)\. -/\s*theorem (n\d+)_not_sds : "
                    r"¬ ∃ f : (.+?) → ℤ, IsSDS (-?\d+) (-?\d+) f := by(.*?)exact absurd this\.1 \(by norm_num\)", src, re.S)
print(len(blocks), "theorems parsed;", src.count("theorem "), "theorem keywords in file")
bad = 0
for nid, dockey, p, s, tname, grp, k, l, body in blocks:
    p, s, k, l = int(p), int(s), int(k), int(l)
    m = re.search(r"norm_cofactor_through_thirty \(G := (.+?)\) \(p := (\d+)\) \(s := (\d+)\) \(k := (-?\d+)\) \(l := (-?\d+)\)", body)
    gB, pB, sB, kB, lB = m.group(1), int(m.group(2)), int(m.group(3)), int(m.group(4)), int(m.group(5))
    hp = re.search(r"Fact \(Nat\.Prime (\d+)\)", body).group(1)
    r = rows[nid]
    v, kc, lc, fac = re.fullmatch(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)", r["key"]).groups()
    v, kc, lc = int(v), int(kc), int(lc)
    fac = [int(x) for x in fac.split(",")]
    grp_csv = " × ".join(f"ZMod {a}" for a in fac)
    checks = {
        "name=id": tname == nid.lower(),
        "doc key=csv key": dockey == r["key"],
        "csv open": r["status"] == "open",
        "group stmt=csv": grp == grp_csv,
        "group in thm app=stmt": gB == grp,
        "k,l stmt=csv": (k, l) == (kc, lc),
        "k,l app=stmt": (kB, lB) == (k, l),
        "p,s app=doc": (pB, sB) == (p, s) and int(hp) == p,
        "prod fac=v": prod(fac) == v,
        "inv. factors chain": all(fac[i+1] % fac[i] == 0 for i in range(len(fac)-1)),
        "p prime": is_prime(p),
        "p|v": v % p == 0,
        "k-l=p*s": k - l == p * s,
        "p∤s": s % p != 0,
        "1<=s<=30": 1 <= s <= 30,
        "s!=1": s != 1,
    }
    fails = [c for c, ok in checks.items() if not ok]
    bad += bool(fails)
    print(f"{nid:7} {r['key']:26} G={grp:28} k={k:4} l={l:4} p={p:3} s={s:3} n={k-l:4} {'OK' if not fails else 'FAIL ' + ','.join(fails)}")
print("rows failing:", bad)
