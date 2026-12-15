"""Replay eng/rlcheck's DFS order along each known set's true lift (jobs/ctl_true*.txt) and evaluate every pruning test
of the engine at every prefix: a test firing on a true prefix would be an unsound prune. Mirrors src/main.rs."""
import itertools
J = [l.rstrip("\n") for l in open("jobs/ctl_true.txt", encoding="utf-8") if l.strip()]
V = [l.rstrip("\n").split("\t") for l in open("jobs/ctl_true_vec.txt", encoding="utf-8") if l.strip()]
fired = 0
for jl, (name, label, vec) in zip(J, V):
    a = jl.split(";")
    shape = [int(x) for x in a[2].split(",")]; ct, sq, tg, k = int(a[3]), int(a[4]), int(a[5]), int(a[6])
    orb = [int(x) for x in a[7].split(",")]; fib = [int(x) for x in a[9].split(",")]; s0 = [int(x) for x in a[10].split(",")]
    y = [int(x) for x in vec.split(",")]
    E = list(itertools.product(*[range(m) for m in shape])); ix = {x: i for i, x in enumerate(E)}; n = len(E)
    add = [[ix[tuple((u + w) % m for u, w, m in zip(E[x], E[g], shape))] for g in range(n)] for x in range(n)]
    nf = len(s0); tot = sum(s0)
    fo = sorted(range(nf), key=lambda f: (-abs(s0[f] * nf - tot), f))
    seen = set(); order = []
    for f in fo:
        for x in range(n):
            if fib[x] == f and orb[x] not in seen: seen.add(orb[x]); order.append(orb[x])
    asg = [False] * n
    for i, o in enumerate(order):
        for x in range(n):
            if orb[x] == o: asg[x] = True
        A = [x for x in range(n) if asg[x]]
        ab = sum(abs(y[x]) for x in A); sa = sum(y[x] ** 2 for x in A)
        rs = list(s0); sl = [0] * nf
        for x in range(n):
            if asg[x]: rs[fib[x]] -= y[x]
            else: sl[fib[x]] += 1
        bad = ab > k or sa > sq or any(abs(rs[f]) > sl[f] * ct for f in range(nf))
        lb = sum((rs[f] * rs[f] + sl[f] - 1) // sl[f] for f in range(nf) if sl[f] > 0)
        bad |= sa + lb > sq
        su = sq - sa
        for g in range(1, n):
            acc = sum(y[x] * y[add[x][g]] for x in A if asg[add[x][g]])
            d = abs(tg - acc)
            if d > su and (d - su) ** 2 > 4 * sa * su: bad = True
        if bad:
            fired += 1; print("PRUNE FIRES ON TRUTH", name, label, "depth", i); break
print("replayed", len(J), "true lifts; prunes fired", fired)
