"""Independent D-sds row engine over instances.csv (all statuses). Kill = some quotient where every candidate
T' row (own enumeration: negative lambda' allowed, exact box) is `none` in the table (missing = alive)."""
import math
from ucom import *

rows = table()
ST = {r["key"]: (r["status"], r["id"]) for r in rows}


def dsds_cands(h, n1, mp, c, s, nlc):
    out = []
    for k1 in range(0, h + 1):
        lam1 = k1 - n1
        r = isqrt_exact(k1 + lam1 * (h - 1))
        if r is None:
            continue
        for s1 in {r, -r}:
            num = s - mp * s1
            if num % h:
                continue
            b = num // h
            if h * b * b + 2 * b * mp * s1 + mp * mp * k1 != nlc:
                continue
            if (k1 + s1) % 2:
                continue
            pos, neg = (k1 + s1) // 2, (k1 - s1) // 2
            if (pos == 0 or abs(b + mp) <= c) and (neg == 0 or abs(b - mp) <= c) and (k1 == h or abs(b) <= c):
                out.append((k1, lam1))
    return sorted(set(out))


def run(r):
    v, k, lam, ms = r["v"], r["k"], r["lam"], r["ms"]
    n = k - lam
    s = isqrt_exact(k + lam * (v - 1))
    if n <= 1 or s is None:
        return None
    fn = factor(n)
    res = []
    for ds, inv in coord_quotients(ms):
        h = math.prod(inv); e = inv[-1]; c = v // h
        if h < 2:
            continue
        mp = 1; odd = False
        for q, a in fn.items():
            if h % q and selfconj(q, e):
                if a % 2:
                    odd = True
                mp *= q ** (a // 2)
        if odd:
            return ("C5odd",)
        if mp < 2 or (2 * c) // mp > 2:
            continue
        n1 = n // (mp * mp)
        if n1 == 1:
            continue
        cands = dsds_cands(h, n1, mp, c, s, n + lam * c)
        sts = [(k1, l1) + ST.get(f"SDS({h},{k1},{l1},[{','.join(map(str, inv))}])", ("missing", "")) for k1, l1 in cands]
        res.append((inv, c, mp, n1, all(x[2] == "none" for x in sts), sts))
    return ("D", res) if res else None


if __name__ == "__main__":
    from collections import Counter
    scope, kill = Counter(), Counter()
    out = open("d_rows.tsv", "w")
    for r in rows:
        x = run(r)
        if not x or x[0] != "D":
            continue
        scope[r["status"]] += 1
        k = any(y[4] for y in x[1])
        if k:
            kill[r["status"]] += 1
        if r["status"] != "none":
            out.write(f"{r['id']}\t{r['status']}\t{'KILL' if k else 'alive'}\t{r['key']}\t{x[1]}\n")
    print("scope", dict(scope), "kill", dict(kill))
