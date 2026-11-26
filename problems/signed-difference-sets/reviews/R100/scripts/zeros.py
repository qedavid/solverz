import sys
from sds import load, elems, is_pds, is_sds
for o in sys.argv[1:]:
    mods, D = load(o); G = elems(mods)
    Z = [g for g in G if g not in D]; P = [x for x in D if D[x] == 1]; N = [x for x in D if D[x] == -1]
    print(o, mods, is_sds(mods, D)[0], "|P|", len(P), "|N|", len(N), "|Z|", len(Z))
    for name, S in (("P", P), ("N", N), ("Z", Z), ("supp", list(D))):
        if 1 < len(S) < len(G) - 1:
            on, off = is_pds(mods, S); print("   ", name, "on", sorted(on), "off", sorted(off))
