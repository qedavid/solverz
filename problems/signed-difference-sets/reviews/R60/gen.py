"""H92: independent job generator for eng/rlcheck (rigid image on H, lift to H~ of prime index). Own code throughout.
Coordinates: primary decomposition of G (one coordinate per prime-power part of each invariant factor)."""
import itertools, math, sys
import mine

def coords(fac):
    out = []
    for a in fac:
        for p, e in sorted(mine.factor(a).items()):
            out.append((p, e))
    return sorted(out, key=lambda t: (t[0], -t[1]))

def mult_group(fac, n):
    v = math.prod(fac)
    if math.gcd(v, n) != 1:
        return None
    e = mine.lcm_list(fac)
    S = None
    for p in mine.factor(n):
        c = mine.cyc(p, e)
        S = c if S is None else S & c
    assert 1 % e in S
    return sorted(S)

def rigid_ok(Hmods, n):
    """Hmods: list of prime-power moduli of H. Returns q or None if the rigidity lemma's hypotheses fail."""
    N = math.prod(Hmods)
    q = mine.isqrt_exact(n)
    if N == 1 or q is None or q < 2 or math.gcd(N, n) != 1:
        return None
    e = mine.lcm_list(Hmods)
    if not all(mine.selfconj(p, e) for p in mine.factor(n)):
        return None
    return q

def elems(mods):
    return list(itertools.product(*[range(m) for m in mods]))

def options(s0, q, N, c):
    out = []
    for sp in (s0, -s0):
        for eps in (1, -1):
            if (sp - eps * q) % N == 0:
                b = (sp - eps * q) // N
                if abs(b) <= c and abs(b + eps * q) <= c:
                    out.append((sp, eps, b))
    return out

def pairs(fac):
    """all (mu, nu) exponent vectors over the coordinates with nu <= mu <= lambda, mu - nu a unit vector"""
    C = coords(fac)
    for nu in itertools.product(*[range(e + 1) for (_, e) in C]):
        for i, (p, e) in enumerate(C):
            if nu[i] < e:
                mu = list(nu); mu[i] += 1
                yield C, tuple(mu), tuple(nu), p

def build(C, expo):
    idx = [i for i, x in enumerate(expo) if x > 0]
    return idx, [C[i][0] ** expo[i] for i in idx]

def jobs_pair(rid, row, C, mu, nu, r, M):
    v, k, lam, fac = row
    n = k - lam
    s0 = mine.isqrt_exact(k + lam * (v - 1))
    idt, mt = build(C, mu)
    idh, mh = build(C, nu)
    q = rigid_ok(mh, n)
    if q is None or s0 is None:
        return None
    N = math.prod(mh); c = v // N; ct = v // math.prod(mt)
    if q > 2 * c:
        return "C5"
    Et = elems(mt); Eh = elems(mh)
    it = {x: i for i, x in enumerate(Et)}; ih = {x: i for i, x in enumerate(Eh)}
    pos = {ci: j for j, ci in enumerate(idt)}
    def proj(x):  # H~ element -> H element
        return tuple(x[pos[ci]] % (C[ci][0] ** nu[ci]) for ci in idh)
    fib = [ih[proj(x)] for x in Et]
    Ms = M if M is not None else [1]
    orb = [-1] * len(Et); no = 0
    for i, x in enumerate(Et):
        if orb[i] < 0:
            for t in Ms:
                orb[it[tuple(t * a % m for a, m in zip(x, mt))]] = no
            no += 1
    fixed = [h for h in Eh if all(tuple(t * a % m for a, m in zip(h, mh)) == h for t in Ms)] if M is not None else [Eh[0]]
    jobs = []
    for sp, eps, b in options(s0, q, N, c):
        for h0 in fixed:
            sums = [b] * len(Eh); sums[ih[h0]] += eps * q
            label = f"H={mh}|Ht={mt}|r={r}|s'={sp}|eps={eps}|b={b}|h0={h0}"
            jobs.append(";".join([rid, label, ",".join(map(str, mt)), str(ct), str(n + lam * ct), str(lam * ct), str(k),
                                  ",".join(map(str, orb)), "1", ",".join(map(str, fib)), ",".join(map(str, sums))]))
    return dict(H=mh, Ht=mt, r=r, q=q, c=c, ct=ct, norb=no, nfixed=len(fixed), jobs=jobs)

def row_of(rid, T):
    return mine.parse_key(T[rid]["key"])

if __name__ == "__main__":
    T = mine.table()
    mode = sys.argv[1]
    if mode == "list":   # list all eligible pairs for the given rows
        for rid in sys.argv[2].split(","):
            row = row_of(rid, T); v, k, lam, fac = row
            M = mult_group(fac, k - lam)
            for C, mu, nu, p in pairs(fac):
                if p > 5: continue
                J = jobs_pair(rid, row, C, mu, nu, p, M)
                if J is None or J == "C5": 
                    if J == "C5": print(rid, "C5-kill", mu, nu)
                    continue
                print(rid, "H", J["H"], "Ht", J["Ht"], "r", p, "q", J["q"], "c", J["c"], "ct", J["ct"], "orbits", J["norb"], "fixed", J["nfixed"], "jobs", len(J["jobs"]))

def write_jobs(rids, out, maxord=120, maxr=5, only=None):
    """every eligible pair (prime index r <= maxr, |H~| <= maxord); label carries pair key P=<mu>/<nu>"""
    T = mine.table()
    seen = set(); cnt = 0
    with open(out, "w", encoding="utf-8") as f:
        for rid in rids:
            row = row_of(rid, T); v, k, lam, fac = row
            M = mult_group(fac, k - lam)
            got = []
            for C, mu, nu, p in pairs(fac):
                if p > maxr: continue
                J = jobs_pair(rid, row, C, mu, nu, p, M)
                if not isinstance(J, dict) or math.prod(J["Ht"]) > maxord: continue
                if only and (tuple(J["H"]), tuple(J["Ht"])) not in only.get(rid, set()): continue
                got.append((math.prod(J["Ht"]), J["norb"], mu, nu, J))
            got.sort(key=lambda t: (t[0], t[1]))
            for _, _, mu, nu, J in got:
                key = (rid, tuple(J["jobs"]))
                if key in seen: continue
                seen.add(key)
                for jl in J["jobs"]:
                    a = jl.split(";")
                    a[1] = f"P={''.join(map(str, mu))}/{''.join(map(str, nu))}|" + a[1]
                    f.write(";".join(a) + "\n"); cnt += 1
    return cnt
