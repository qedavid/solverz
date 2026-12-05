# Item 4: the converse of thm:pds on Paley SDS (p, p-1, -1); minus set as PDS?
def leg(x, p): return 0 if x % p == 0 else (1 if pow(x, (p - 1) // 2, p) == 1 else -1)
def is_sds(D, v):
    vals = {sum(D[x] * D[(x + g) % v] for x in range(v)) for g in range(1, v)}
    return vals
def pds(E, v):
    if {(-x) % v for x in E} != E or 0 in E: return None
    lam = {sum(((x + g) % v) in E for x in E) for g in E}
    mu = {sum(((x + g) % v) in E for x in E) for g in range(1, v) if g not in E}
    return (len(E), lam, mu)
for p, shift in [(7, 0), (11, 0), (13, 0), (13, 1), (17, 0)]:
    D = [leg(x + shift, p) for x in range(p)]
    E = {x for x in range(p) if D[x] == -1}
    lam = is_sds(D, p).pop()
    print(f"p={p} shift={shift} D(0)={D[0]} lambda={lam} (lam-v+2)%4={(lam - p + 2) % 4} minus set PDS:", pds(E, p))
