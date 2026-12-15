"""Rows killed by Rule E (R87), written as Lean: `lean/SignedDifferenceSets/RuleERows/Part*.lean`.

`ruleerows.py [--all]`: scans `instances.csv` for rows where `RuleECert.Ok` holds (G onto Z4 x Z8 x V, V the odd
part, 2 and the prime of m self-conjugate on V, k - lam = 4 m^2, no (b, eps) in the box), prints the tally by
status, and writes the open (non-`none`, non-`exists`) kills as Lean part files (with --all also prints every kill).
Writes `scratch/w19/r87/rulee_rows.tsv`. Standard library only.
"""
import csv
import math
import sys
from pathlib import Path

from marows import KEY, conj_exp, crt, is_prime_td, lst, map_ok, surj_cert, vp

ROOT = Path(__file__).resolve().parent.parent
OUTDIR = ROOT / "lean" / "SignedDifferenceSets" / "RuleERows"
TSV = ROOT / "scratch" / "w19" / "r87" / "rulee_rows.tsv"
PER_PART = 13
NL = "\n"


def prime_power(m):
    """(p, e) with m = p^e, p prime, or None."""
    for p in range(2, m + 1):
        if m % p == 0:
            e = vp(m, p)
            return (p, e) if p ** e == m and is_prime_td(p) else None
    return None


def box_check(N, C, m, s2):
    """`RuleE.boxCheck`."""
    for j in range(2 * max(C, 0) + 1):
        b = j - C
        for eps in (1, -1):
            if 2 * abs(b) <= C and 2 * abs(b + eps * m) <= C and N * b + eps * m in (s2, -s2):
                return False
    return True


def cert(ms, k, lam):
    """(i, p, e, j, s, ks, A, P) with `RuleECert.Ok`, or None."""
    v, n = math.prod(ms), k - lam
    if n <= 0 or n % 4:
        return None
    m = math.isqrt(n // 4)
    if 4 * m * m != n or m < 1:
        return None
    pe = prime_power(m)
    if pe is None:
        return None
    p, e = pe
    t = k + lam * (v - 1)
    if t < 0 or math.isqrt(t) ** 2 != t:
        return None
    s = math.isqrt(t)
    if s % 2:
        return None
    odd = [x // 2 ** vp(x, 2) for x in ms]
    src = [t_ for t_, o in enumerate(odd) if o > 1]
    ks = [odd[t_] for t_ in src]
    if not ks:
        return None
    lv = math.lcm(*ks)
    i, j = conj_exp(2, lv), conj_exp(p, lv)
    if i is None or j is None or math.gcd(4 * math.prod(ks), m) != 1:
        return None
    for t8 in range(len(ms)):
        for t4 in range(len(ms)):
            if t4 == t8 or vp(ms[t8], 2) < 3 or vp(ms[t4], 2) < 2:
                continue
            ds = [4, 8] + ks
            srcs = [t4, t8] + src
            A = [[0] * t_ + [1] for t_ in srcs]
            P = []
            for q, (t_, d) in enumerate(zip(srcs, ds)):
                other = math.lcm(*[d2 for t2, d2 in zip(srcs, ds) if t2 == t_ and d2 != d] or [1])
                P.append([0] * t_ + [crt(1, d, 0, other)])
            if not (map_ok(ms, ds, A) and surj_cert(ms, ds, A, P)):
                continue
            if v % (32 * math.prod(ks)):
                continue
            c = v // (32 * math.prod(ks))
            if box_check(4 * math.prod(ks), 8 * c, m, s // 2):
                return i, p, e, j, s, ks, A, P
            return None
    return None


def block(nid, key, ms, k, lam, ce):
    i, p, e, j, s, ks, A, P = ce
    low = nid.lower()
    lam_l = f"({lam})" if lam < 0 else str(lam)
    v = math.prod(ms)
    c = v // (32 * math.prod(ks))
    return f"""/-- {nid} {key}: `V = Grp {lst(ks)}`, `m = {p ** e}`, `s/2 = {s // 2}`, box `{4 * c}`. -/
def {low}Row : Row := ⟨{nid[1:]}, {lst(ms)}, {k}, {lam_l}⟩

/-- {nid}'s certificate. -/
def {low}Cert : RuleECert :=
  ⟨{i}, {p}, {e}, {j}, {s}, {lst(ks)}, {lst([lst(a) for a in A])},
    {lst([lst(q) for q in P])}⟩

theorem {low}_ok : {low}Cert.Ok {low}Row := by decide +kernel

/-- {nid} has no SDS (Rule E). -/
theorem {low}_not_hasSDS (inst : Fintype (Grp {lst(ms)})) :
    ¬ @HasSDS (Grp {lst(ms)}) _ inst {k} {lam_l} :=
  RuleECert.not_hasSDS (w := {low}Row) (r := {low}Cert) {low}_ok inst
"""


def main():
    rows = list(csv.DictReader(open(ROOT / "instances.csv", newline="", encoding="utf-8")))
    tally, kills = {}, []
    for r in rows:
        mt = KEY.fullmatch(r["key"])
        if not mt:
            continue
        v, k, lam, msx = mt.groups()
        ms, k, lam = [int(x) for x in msx.split(",")], int(k), int(lam)
        ce = cert(ms, k, lam)
        if ce is None:
            continue
        tally[r["status"]] = tally.get(r["status"], 0) + 1
        kills.append((r["id"], r["key"], r["status"], ms, k, lam, ce))
    print("kills by status:", tally)
    if "--all" in sys.argv:
        for x in kills:
            print(x[0], x[1], x[2])
    opens = [x for x in kills if x[2] not in ("none", "exists")]
    opens.sort(key=lambda x: int(x[0][1:]))
    OUTDIR.mkdir(parents=True, exist_ok=True)
    TSV.parent.mkdir(parents=True, exist_ok=True)
    tsv = []
    for q in range(0, len(opens), PER_PART):
        part = f"Part{q // PER_PART + 1:02d}"
        chunk = opens[q:q + PER_PART]
        ids = " ".join(x[0] for x in chunk[:7]) + NL + " ".join(x[0] for x in chunk[7:])
        body = NL.join(block(nid, key, ms, k, lam, ce) for nid, key, _, ms, k, lam, ce in chunk)
        text = f"""module

public import SignedDifferenceSets.RuleE

/-!
# Rule E rows, {part}

{ids}.

Each by `RuleECert.Ok` with `decide +kernel` (the map onto `ZMod 4 × ZMod 8 × V`, the
self-conjugacy exponents, `k − λ = 4m²` and the box test); generated by `solver/ruleerows.py`.
-/

@[expose] public section

namespace SignedDifferenceSets.RuleERows

{body}
end SignedDifferenceSets.RuleERows
"""
        (OUTDIR / f"{part}.lean").write_text(text, encoding="utf-8")
        for nid, key, st, ms, k, lam, ce in chunk:
            tsv.append(f"{nid}\t{key}\t{st}\t{part}\tSignedDifferenceSets.RuleERows.{nid.lower()}_not_hasSDS")
    TSV.write_text(NL.join(tsv) + NL, encoding="utf-8")
    print(len(opens), "open rows written")


if __name__ == "__main__":
    main()
