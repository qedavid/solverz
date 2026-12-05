"""For O120-O125: verify the (64,22,6) SDS identity, then test whether P = D + 0 (the '+' part) is inverse-closed
and a (64,21,8,6) PDS, and print the multiplicity profile of P P^(-1)."""
import itertools, sys
WT = sys.argv[1]
for i in range(120, 126):
    lines = open(f"{WT}/objects/O{i}.txt").read().split("\n")
    ns = tuple(int(x) for x in lines[0].split()[0].split("x") for x in [x.replace("C", "")])
    D = {}
    for ln in lines[1:]:
        if ln.strip():
            *c, s = ln.split(); D[tuple(int(x) for x in c)] = 1 if s == "+" else -1
    sub = lambda a, b: tuple((x - y) % n for x, y, n in zip(a, b, ns))
    cor = {}
    for a, sa in D.items():
        for b, sb in D.items():
            d = sub(a, b); cor[d] = cor.get(d, 0) + sa * sb
    zero = tuple(0 for _ in ns)
    sds = cor[zero] == 22 and all(cor.get(g, 0) == 6 for g in itertools.product(*[range(n) for n in ns]) if g != zero)
    P = {g for g, s in D.items() if s == 1}; neg = [g for g, s in D.items() if s == -1]
    inv = {sub(zero, g) for g in P}
    cnt = {}
    for a in P:
        for b in P:
            d = sub(a, b); cnt[d] = cnt.get(d, 0) + 1
    prof = {}
    for g in itertools.product(*[range(n) for n in ns]):
        if g == zero: continue
        key = (g in P, g in inv, cnt.get(g, 0)); prof[key] = prof.get(key, 0) + 1
    print(f"O{i} {ns} SDS={sds} minus={neg} |P|={len(P)} P=P^-1:{P == inv} |P&P^-1|={len(P & inv)} profile(inP,inP^-1,mult):count={dict(sorted(prof.items()))}")
