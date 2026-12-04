# Item 3: thm:planar as written (no multiplier hypothesis) against the (13,4,1) planar set.
v, Z = 13, {0, 1, 3, 9}
auto = [sum(((x + g) % v) in Z for x in Z) for g in range(v)]
d = len(Z)
print("autocorr", auto, "== (d-1)[g=0]+1:", auto == [d if g == 0 else 1 for g in range(v)])
j = 4; t = pow(2, j, v)
print("t=2^j mod v", t, "order 3:", pow(t, 3, v) == 1 and t != 1,
      "nonzero fixed points:", [x for x in range(1, v) if t * x % v == x], "3 | d:", d % 3 == 0)
print("t fixes Z:", {t * x % v for x in Z} == Z)
print("2 fixes a translate:", any({(2 * x) % v for x in Z} == {(x + c) % v for x in Z} for c in range(v)),
      "2 = 3^f mod 13 for some f:", any(pow(3, f, v) == 2 for f in range(12)))
