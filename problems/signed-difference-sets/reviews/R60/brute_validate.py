"""Validate eng/rlcheck against plain enumeration on small synthetic jobs (both outcomes), own code.
For small H~, a multiplier group M, a prime-index reduction map and ct, enumerate every M-invariant y in [-ct, ct];
jobs = (fibre sums, sq, tg, k) of vectors with constant off-peak autocorrelation (positives) plus perturbed sums and
off-by-one sq/tg/k (mostly negatives). Brute verdict vs engine verdict must agree on every job."""
import itertools, math, random, subprocess, sys
random.seed(7)
CASES = [([4], [2], [1, 3]), ([2, 2], [2, 1], [1]), ([6], [3], [1, 5]), ([3, 3], [3, 1], [1, 2]), ([8], [4], [1, 3]),
         ([2, 4], [2, 2], [1, 3]), ([9], [3], [1, 4, 7]), ([10], [5], [1, 9]), ([12], [6], [1, 5]), ([2, 6], [2, 3], [1]),
         ([3, 5], [1, 5], [1, 4]), ([5], [1], [1]), ([7], [1], [1, 2, 4]), ([4, 2], [4, 1], [1, 3]), ([2, 2, 2], [2, 2, 1], [1])]
jobs, truth = [], []
for shape, hred, M in CASES:
    E = list(itertools.product(*[range(m) for m in shape])); ix = {x: i for i, x in enumerate(E)}; N = len(E)
    He = list(itertools.product(*[range(m) for m in hred])); ih = {x: i for i, x in enumerate(He)}
    fib = [ih[tuple(a % m for a, m in zip(x, hred))] for x in E]
    orb = [-1] * N; no = 0
    for i, x in enumerate(E):
        if orb[i] < 0:
            for t in M: orb[ix[tuple(t * a % m for a, m in zip(x, shape))]] = no
            no += 1
    for ct in (1, 2, 3):
        if (2 * ct + 1) ** no > 300000: continue
        sols = []
        for vals in itertools.product(range(-ct, ct + 1), repeat=no):
            y = [vals[orb[i]] for i in range(N)]
            ac = [sum(y[ix[x]] * y[ix[tuple((a + b) % m for a, b, m in zip(x, g, shape))]] for x in E) for g in E]
            if len(set(ac[1:])) == 1:
                fs = [0] * len(He)
                for i in range(N): fs[fib[i]] += y[i]
                sols.append((tuple(fs), ac[0], ac[1], sum(abs(t) for t in y)))
        keys = list({(s[0], s[1], s[2]) for s in sols})
        random.shuffle(keys)
        for fs, sq, tg in keys[:12]:
            for dfs, dsq, dtg in ((None, 0, 0), ("p", 0, 0), (None, 1, 0), (None, 0, 1), (None, 0, -1)):
                fs2 = list(fs)
                if dfs:
                    i, j = random.sample(range(len(fs2)), 2) if len(fs2) > 1 else (0, 0)
                    fs2[i] += 1; fs2[j] -= 1
                for k in sorted({random.randint(0, N * ct), N * ct, N * ct - 1}):
                    exist = any(s[0] == tuple(fs2) and s[1] == sq + dsq and s[2] == tg + dtg and s[3] <= k and (k - s[3]) % 2 == 0 for s in sols)
                    lab = f"{shape}|{hred}|M={M}|ct={ct}|k={k}"
                    jobs.append(";".join(["V", lab, ",".join(map(str, shape)), str(ct), str(sq + dsq), str(tg + dtg), str(k),
                                          ",".join(map(str, orb)), "1", ",".join(map(str, fib)), ",".join(map(str, fs2))]))
                    truth.append(exist)
open("jobs/validate.txt", "w", encoding="utf-8").write("\n".join(jobs) + "\n")
open("out/validate.out", "w").close()
subprocess.run(["./eng/target/release/rlcheck.exe", "jobs/validate.txt", "100000000", "out/validate.out"], check=True)
res = [l.split("\t")[2] for l in open("out/validate.out", encoding="utf-8") if l.strip()]
assert len(res) == len(truth)
pos = sum(truth); agree = sum((r == "FOUND") == t for r, t in zip(res, truth)); cut = res.count("CUT")
print("jobs", len(truth), "brute positives", pos, "agree", agree, "cut", cut)
for jl, r, t in zip(jobs, res, truth):
    if (r == "FOUND") != t: print("DISAGREE", r, t, jl.split(";")[1])
