from sds import *
import sys
for o in sys.argv[1:]:
    mods, D = load(o)
    N = [x for x in D if D[x] == -1]
    x0 = N[0]
    T = {add(x, neg(x0, mods), mods): D[x] for x in D}   # translate N[0] to 0
    P = [x for x in T if T[x] == 1]
    z = tuple(0 for _ in mods)
    Ps = set(P); negP = {neg(x, mods) for x in P}
    print(o, "symmetric P'", Ps == negP, "|P' cap -P'|", len(Ps & negP), "pds on/off", is_pds(mods, P))
