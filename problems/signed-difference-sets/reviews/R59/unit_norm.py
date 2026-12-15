"""Unit tests of mfi's norm identity and T enumeration on Z7 (T = -1 + Q, Q = {1,2,4})."""
from mfi import *
G = Grp([7]); T = {0: -1, 1: 1, 2: 1, 4: 1}
ac = G.autocorr(T); print('T T^-1 =', ac.tolist())
print('t=3 (d=6, T^(3)=-1+Q^-1, product (T T^-1)^3 = 64): fails =', norm_identity_fails(G, T, 3, 2))
print('t=2 (d=3, product T^3 != 8): fails =', norm_identity_fails(G, T, 2, 2))
print('t=6 (d=2, product T T^-1 = 4): fails =', norm_identity_fails(G, T, 6, 2))
L, c = enum_T(G, 2, 2); print('enum_T Z7 m=2:', len(L), c, [sorted(x.items()) for x in L])
G2 = Grp([13]); L, c = enum_T(G2, 3, 3); print('enum_T Z13 m=3:', len(L), c)
G3 = Grp([11]); L, c = enum_T(G3, 3, 3); print('enum_T Z11 m=3:', len(L), c)
G4 = Grp([31]); L, c = enum_T(G4, 4, 4); print('enum_T Z31 m=4:', len(L), c)
G5 = Grp([5]); L, c = enum_T(G5, 2, 2); print('enum_T Z5 m=2 (M(2)=2.7: trivial only):', len(L), c)
