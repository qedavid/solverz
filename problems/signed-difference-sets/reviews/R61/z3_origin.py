# C43's origin argument (tomography through all hyperplanes of Z_3^r), recomputed independently for the Z_3^5 rows.
# y_f = contraction of D to Z_3 along a hyperplane map f (fibres v/3): integer (y0,y1,y2), sum s, |y0+y1 w+y2 w^2|^2 = n,
# |y_j| <= v/3; after one translation (3 does not divide s) every y_f is centred: y1 + 2 y2 = 0 mod 3.
# Identity at the origin of Z_3^r (fibres c = v/3^r): 3^(r-1) W(0) = sum_f y_f(0) - ((3^(r-1)-1)/2) s, N = (3^r-1)/2 maps f.
import math, sys
rows = {'N14422': (243,45,2), 'N14506': (243,93,14), 'N14583': (243,121,12), 'N14751': (243,158,1), 'N14772': (243,166,39),
        'N14884': (243,190,27), 'N14926': (243,201,20), 'N14989': (243,210,113), 'N15024': (243,214,15),
        'ctl N1227 (81,20,1)': (81,20,1), 'ctl (81,16,3)': (81,16,3), 'ctl Paley N? (27,13,6)': (27,13,6), 'ctl Paley (243,121,60)': (243,121,60)}
for name, (v, k, l) in rows.items():
    n = k - l; s = math.isqrt(n + l * v); assert s * s == n + l * v
    B = v // 3; vec = []
    for y0 in range(-B, B + 1):
        for y1 in range(-B, B + 1):
            y2 = s - y0 - y1
            if abs(y2) > B: continue
            if y0*y0 + y1*y1 + y2*y2 - y0*y1 - y1*y2 - y0*y2 == n and (y1 + 2 * y2) % 3 == 0: vec.append((y0, y1, y2))
    a0 = sorted(set(t[0] for t in vec))
    out = []
    for r in range(2, round(math.log(v, 3)) + 1):
        N = (3**r - 1) // 2; c = v // 3**r; m = (3**(r-1) - 1) // 2
        if len(a0) == 1:
            num = N * a0[0] - m * s; W = num / 3**(r-1)
            out.append('r=%d c=%d W(0)=%d/%d%s' % (r, c, num, 3**(r-1), ' KILL' if num % 3**(r-1) or abs(num // 3**(r-1)) > c else ' ok'))
    print(name, 'n=%d s=%d 3|s:%s centred vectors=%d values at 0=%s ;' % (n, s, s % 3 == 0, len(vec), a0), ' '.join(out))
