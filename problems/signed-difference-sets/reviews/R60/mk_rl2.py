"""RL2 jobs (own code): H~ with two rigid quotients H1, H2 (both contractions fixed), shared s', all (eps_i, b_i, h_i)."""
import itertools, math, sys
import mine, gen

def jobs_rl2(rid, mu, nu1, nu2, T, params=None):
    v, k, lam, fac = params if params else mine.parse_key(T[rid]["key"]); n = k - lam
    s0 = mine.isqrt_exact(k + lam * (v - 1))
    C = gen.coords(fac); M = gen.mult_group(fac, n); Ms = M if M is not None else [1]
    idt, mt = gen.build(C, mu); Et = gen.elems(mt); it = {x: i for i, x in enumerate(Et)}
    pos = {ci: j for j, ci in enumerate(idt)}
    ct = v // math.prod(mt)
    orb = [-1] * len(Et); no = 0
    for i, x in enumerate(Et):
        if orb[i] < 0:
            for t in Ms: orb[it[tuple(t * a % m for a, m in zip(x, mt))]] = no
            no += 1
    quot = []
    for nu in (nu1, nu2):
        assert all(a <= b for a, b in zip(nu, mu))
        idh, mh = gen.build(C, nu); q = gen.rigid_ok(mh, n); assert q
        Eh = gen.elems(mh); ih = {x: i for i, x in enumerate(Eh)}
        fib = [ih[tuple(x[pos[ci]] % (C[ci][0] ** nu[ci]) for ci in idh)] for x in Et]
        N = math.prod(mh); c = v // N
        fixed = [h for h in Eh if all(tuple(t * a % m for a, m in zip(h, mh)) == h for t in Ms)] if M is not None else [Eh[0]]
        quot.append((mh, q, N, c, Eh, ih, fib, fixed))
    jobs = []
    for sp in (s0, -s0):
        per = []
        for (mh, q, N, c, Eh, ih, fib, fixed) in quot:
            lst = []
            for eps in (1, -1):
                if (sp - eps * q) % N: continue
                b = (sp - eps * q) // N
                if abs(b) > c or abs(b + eps * q) > c: continue
                for h0 in fixed:
                    sums = [b] * len(Eh); sums[ih[h0]] += eps * q
                    lst.append((f"eps={eps},b={b},h0={h0}", fib, sums))
            per.append(lst)
        for (l1, f1, s1), (l2, f2, s2) in itertools.product(*per):
            label = f"RL2|Ht={mt}|H1={quot[0][0]}|H2={quot[1][0]}|s'={sp}|{l1}|{l2}"
            jobs.append(";".join([rid, label, ",".join(map(str, mt)), str(ct), str(n + lam * ct), str(lam * ct), str(k),
                                  ",".join(map(str, orb)), "2", ",".join(map(str, f1)), ",".join(map(str, s1)),
                                  ",".join(map(str, f2)), ",".join(map(str, s2))]))
    return jobs

if __name__ == "__main__":
    T = mine.table()
    # N10825: G = Z210, coords (2,1),(3,1),(5,1),(7,1); H~ = Z2xZ5xZ7, H1 = Z2xZ7, H2 = Z2xZ5
    J = jobs_rl2("N10825", (1, 0, 1, 1), (1, 0, 0, 1), (1, 0, 1, 0), T)
    open("jobs/rl2.txt", "w", encoding="utf-8").write("\n".join(J) + "\n")
    print(len(J)); print("\n".join(j.split(";")[1] for j in J))
