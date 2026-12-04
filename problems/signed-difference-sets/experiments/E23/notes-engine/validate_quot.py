# Validation of quot.py's enumerators on known objects (must find them; must reject broken ones).
from quot import *
def fixed(q, n, total):
    orbs = orbits2(q); orbs.sort(key=lambda o: -len(o)); sizes = [len(o) for o in orbs]
    c = (2*total + q)//(2*q); T1 = total - c*q; T2 = (n*(q-1) + T1*T1)//q; mu = (T1*T1 - n)//q
    ys = [v for v in enum_vectors(sizes, T1, T2) if autocorr_ok(q, orbs, v, n, mu)]
    res = []
    for v in ys:
        f = {}
        for o, val in zip(orbs, v):
            for x in o: f[x] = val + c
        res.append(f)
    return res
# (21,5,1) Singer, multiplier 2: {3,6,7,12,14}
r = fixed(21, 4, 5); sets = [sorted(x for x in f if f[x]) for f in r if set(f.values()) <= {0,1}]
print("Z21 n=4 sum=5:", len(r), "integer solutions; 0/1 ones:", sets); assert [3,6,7,12,14] in sets
# (15,7,3): n=4
r = fixed(15, 4, 7); sets = [sorted(x for x in f if f[x]) for f in r if set(f.values()) <= {0,1}]
print("Z15 n=4 sum=7:", len(r), sets); assert len(sets) >= 1
# CW(7,4): W = -[0] + {1,2,4}
r = fixed(7, 4, 2); print("Z7 n=4 sum=2:", r); assert any(f[0] == -1 and f[1] == f[2] == f[4] == 1 and f[3] == 0 for f in r)
# CW(21,16), CW(31,16) exist (sum 4); CW(15,16)?? none with an odd entry... just counts
for q in (21, 31, 15, 35):
    r = fixed(q, 16, 4); odd = [f for f in r if any(v % 2 for v in f.values())]
    print(f"Z{q} n=16 sum=4: {len(r)} fixed integer W, {len(odd)} with an odd entry, {sum(1 for f in r if set(f.values()) <= {0,1,-1})} with entries in 0,+-1")
# (85,21,5): n=16 ; (63,31,15): n=16 ; (273,17,1): n=16
for (q, n, k) in ((85, 16, 21), (63, 16, 31), (273, 16, 17), (73, 64, 9*0+ 64+ 0)):
    if q == 73: continue
    r = fixed(q, n, k); sets = [f for f in r if set(f.values()) <= {0,1}]
    print(f"Z{q} n={n} sum={k}: {len(r)} integer solutions, {len(sets)} difference sets"); assert len(sets) >= 1
# negative control: (21,5,1) with wrong n must give nothing 0/1
r = fixed(21, 16, 5 + 12*0); print("Z21 n=16 sum=5 (no DS):", sum(1 for f in r if set(f.values()) <= {0,1}))
