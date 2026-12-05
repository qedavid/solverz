"""H92 control on known sets (worktree objects/O*.txt, own loader): for every set and every coordinate quotient H meeting
the rigidity lemma's hypotheses: (a) the image is b*H + eps*q*delta_h; (b) after C9's translate (sum D(x) x = 0) the
image is M-invariant and h is M-fixed; (c) for every prime-index lift H~ (r <= 5, |H~| <= 120) the true lift appears
as a solution: gen.py builds the jobs, and the job with the true (s', eps, h) is written to jobs/ctl_true.txt with
the true vector recorded, for eng/rlcheck to FIND."""
import glob, math, os, itertools, sys
import mine, gen

def load(path):
    L = open(path, encoding="utf-8").read().split("\n")
    hdr = L[0].split()
    fac = [int(x) for x in hdr[0].replace("C", "").split("x")]
    v, k, lam = (int(x) for x in hdr[1].strip("()").split(","))
    D = {}
    for ln in L[1:]:
        ln = ln.strip()
        if not ln: continue
        *c, sg = ln.split()
        D[tuple(int(x) for x in c)] = 1 if sg == "+" else -1
    return fac, v, k, lam, D

def is_sds(fac, k, lam, D):
    if len(D) != k: return False
    els = list(D)
    for g in itertools.product(*[range(a) for a in fac]):
        if not any(g): continue
        s = 0
        for x, d in D.items():
            y = tuple((a + b) % m for a, b, m in zip(x, g, fac))
            s += d * D.get(y, 0)
        if s != lam: return False
    return True

def to_coords(fac):
    """map an element of prod Z_fac to gen.coords(fac) coordinates (CRT per factor)"""
    C = gen.coords(fac)
    plan = []
    for i, a in enumerate(fac):
        for p, e in sorted(mine.factor(a).items()):
            plan.append((i, p, e))
    plan.sort(key=lambda t: (t[1], -t[2]))
    assert [(p, e) for _, p, e in plan] == C
    return C, lambda x: tuple(x[i] % (p ** e) for i, p, e in plan)

def main():
    stats = dict(sets=0, bad=0, rigid_pairs=0, rigid_fail=0, inv_fail=0, lift_jobs=0)
    out = open("jobs/ctl_true.txt", "w", encoding="utf-8")
    truth = open("jobs/ctl_true_vec.txt", "w", encoding="utf-8")
    for p in sorted(glob.glob(mine.WT + "/objects/O*.txt")):
        name = os.path.basename(p)[:-4]
        fac, v, k, lam, D = load(p)
        n = k - lam
        if v > 1000 or not is_sds(fac, k, lam, D):
            stats["bad"] += 1; print("skip/bad", name, fac, v, k, lam); continue
        stats["sets"] += 1
        s = sum(D.values())
        C, tc = to_coords(fac)
        Dc = {tc(x): d for x, d in D.items()}
        M = gen.mult_group(fac, n)
        if M is not None:   # C9 translate: sum D(x) x = 0 (needs gcd(s, v) = 1)
            assert math.gcd(s, v) == 1
            mods = [pp ** e for pp, e in C]
            cm = [sum(d * x[i] for x, d in Dc.items()) % mods[i] for i in range(len(C))]
            sinv = [pow(s, -1, m) for m in mods]
            a = [(-cm[i] * sinv[i]) % mods[i] for i in range(len(C))]
            Dc = {tuple((x[i] + a[i]) % mods[i] for i in range(len(C))): d for x, d in Dc.items()}
            for t in M:
                if {tuple(t * x[i] % mods[i] for i in range(len(C))): d for x, d in Dc.items()} != Dc:
                    stats["inv_fail"] += 1; print("NOT M-FIXED", name, t); break
        for nu in itertools.product(*[range(e + 1) for (_, e) in C]):
            idh, mh = gen.build(C, nu)
            q = gen.rigid_ok(mh, n)
            if q is None: continue
            N = math.prod(mh); c = v // N
            Y = {}
            for x, d in Dc.items():
                h = tuple(x[i] % (C[i][0] ** nu[i]) for i in idh)
                Y[h] = Y.get(h, 0) + d
            Eh = gen.elems(mh)
            vals = [Y.get(h, 0) for h in Eh]
            stats["rigid_pairs"] += 1
            ok = None
            for eps in (1, -1):
                for j, h in enumerate(Eh):
                    b = vals[(j + 1) % len(Eh)] if len(Eh) > 1 else None
                    if b is not None and all(vals[i] == b + (eps * q if i == j else 0) for i in range(len(Eh))):
                        ok = (eps, b, h)
            if ok is None:
                stats["rigid_fail"] += 1; print("RIGID FAIL", name, fac, (v, k, lam), mh, vals); continue
            eps, b, h0 = ok
            Dq = Dc
            if M is None:   # no multiplier: translate so that the special coset is h = 0
                mods = [pp ** e for pp, e in C]
                av = [0] * len(C)
                for j2, i2 in enumerate(idh):
                    av[i2] = (-h0[j2]) % mods[i2]
                Dq = {tuple((x[i] + av[i]) % mods[i] for i in range(len(C))): d for x, d in Dc.items()}
                h0 = tuple(0 for _ in mh)
            reps = []
            Yq = {}
            for x, d in Dq.items():
                h = tuple(x[i] % (C[i][0] ** nu[i]) for i in idh)
                Yq[h] = Yq.get(h, 0) + d
            valsq = [Yq.get(h, 0) for h in Eh]
            for e2 in (1, -1):
                for j, h in enumerate(Eh):
                    for b2 in set(valsq):
                        if all(valsq[i] == b2 + (e2 * q if i == j else 0) for i in range(len(Eh))):
                            reps.append((e2, b2, h))
            if M is not None and any(tuple(t * a % m for a, m in zip(h0, mh)) != h0 for t in M):
                stats["inv_fail"] += 1; print("h0 not M-fixed", name, mh, h0)
            # lifts
            for i, (pp, e) in enumerate(C):
                if nu[i] >= e or pp > 5: continue
                mu = list(nu); mu[i] += 1; mu = tuple(mu)
                J = gen.jobs_pair(name, (v, k, lam, fac), C, mu, nu, pp, M)
                if not isinstance(J, dict) or math.prod(J["Ht"]) > 120: continue
                idt, mt = gen.build(C, mu)
                Yt = {}
                for x, d in Dq.items():
                    ht = tuple(x[ii] % (C[ii][0] ** mu[ii]) for ii in idt)
                    Yt[ht] = Yt.get(ht, 0) + d
                tv = [Yt.get(x, 0) for x in gen.elems(mt)]
                wants = [f"s'={s}|eps={e2}|b={b2}|h0={h2}" for e2, b2, h2 in reps]
                hit = [jl for jl in J["jobs"] if any(w in jl.split(";")[1] for w in wants)]
                want = wants
                if len(hit) < 1:
                    print("TRUE OPTION MISSING", name, mh, mt, want, len(hit)); stats["inv_fail"] += 1; continue
                if len(hit) > 1: print("two readings", name, mh, mt, len(hit))
                a = hit[0].split(";"); a[1] = f"P={''.join(map(str, mu))}/{''.join(map(str, nu))}|" + a[1]
                out.write(";".join(a) + "\n"); truth.write(name + "\t" + a[1] + "\t" + ",".join(map(str, tv)) + "\n")
                stats["lift_jobs"] += 1
    print(stats)

if __name__ == "__main__":
    main()
