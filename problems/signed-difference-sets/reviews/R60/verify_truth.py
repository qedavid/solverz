"""Check each known set's true lift y~ (ctl_true_vec.txt) against its job line (ctl_true.txt) in Python, and the W form:
W = r*y~ - Y o pi has fibre sums 0, W = -Y (mod r), |W + Y o pi| <= r*ct, autocorrelation r(r-1)n / -rn / 0."""
import itertools, math
bad = 0; cnt = 0
J = [l.rstrip("\n") for l in open("jobs/ctl_true.txt", encoding="utf-8") if l.strip()]
V = [l.rstrip("\n").split("\t") for l in open("jobs/ctl_true_vec.txt", encoding="utf-8") if l.strip()]
assert len(J) == len(V)
for jl, (name, label, vec) in zip(J, V):
    a = jl.split(";")
    assert a[0] == name and a[1] == label
    shape = [int(x) for x in a[2].split(",")]; ct, sq, tg, k = int(a[3]), int(a[4]), int(a[5]), int(a[6])
    orb = [int(x) for x in a[7].split(",")]; fib = [int(x) for x in a[9].split(",")]; sums = [int(x) for x in a[10].split(",")]
    y = [int(x) for x in vec.split(",")]
    E = list(itertools.product(*[range(m) for m in shape])); ix = {x: i for i, x in enumerate(E)}
    N = len(E); r = N // len(sums); n = sq - tg
    ok = all(abs(t) <= ct for t in y) and sum(abs(t) for t in y) <= k and (k - sum(abs(t) for t in y)) % 2 == 0
    ok &= all(y[i] == y[j] for i in range(N) for j in range(N) if orb[i] == orb[j])
    fs = [0] * len(sums)
    for i in range(N): fs[fib[i]] += y[i]
    ok &= fs == sums
    W = [r * y[i] - sums[fib[i]] for i in range(N)]
    wf = [0] * len(sums)
    for i in range(N): wf[fib[i]] += W[i]
    ok &= all(t == 0 for t in wf) and all((W[i] + sums[fib[i]]) % r == 0 and abs(W[i] + sums[fib[i]]) <= r * ct for i in range(N))
    for gi, g in enumerate(E):
        ac = sum(y[ix[x]] * y[ix[tuple((u + w) % m for u, w, m in zip(x, g, shape))]] for x in E)
        aw = sum(W[ix[x]] * W[ix[tuple((u + w) % m for u, w, m in zip(x, g, shape))]] for x in E)
        want_w = r * (r - 1) * n if gi == 0 else (-r * n if fib[gi] == fib[0] else 0)
        ok &= ac == (sq if gi == 0 else tg) and aw == want_w
    cnt += 1
    if not ok:
        bad += 1; print("FAIL", name, label)
print("checked", cnt, "failures", bad)
