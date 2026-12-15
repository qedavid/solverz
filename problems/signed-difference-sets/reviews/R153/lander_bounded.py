"""Second check: reachable (sum, sumsq) pairs for entries in [0,14] on orbit sizes 69^4, 23^2, 3^2, 1 (set DP)."""
sizes = [69] * 4 + [23] * 2 + [3] * 2 + [1]
st = {(0, 0)}
for s in sizes:
    st = {(a + s * x, q + s * x * x) for (a, q) in st for x in range(15) if q + s * x * x <= 29668}
print('target (3070, 29668) reachable with entries in [0,14]:', (3070, 29668) in st)
near = sorted((abs(q - 29668), q) for (a, q) in st if a == 3070)[:3]
print('closest sum-of-squares values with sum 3070:', [q for _, q in near])
