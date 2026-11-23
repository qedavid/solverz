"""Rows for ArasuMa.lean (A1 of R86): writes lean/SignedDifferenceSets/ArasuMaRows/Part<NN>.lean.

Usage: python a1rows.py <part> <id>:<v>:<k>:<lam>:<p>[:count | :split:<d>:<per>:<N+>:<N->] ...
(`count`: `not_hasSDS_of_a1CountRow`, p >= 10 and lam < 2 n - 2 w; `split`: the two X0 searches
split at depth d into slices of `per` nodes, N+/N- nodes (from `#eval (x0Nodes ..).length`);
otherwise one `decide +kernel` for the whole `A1Row`.)
For each row (cyclic, v = p w): n = k - lam = p^e = s^2, t = CRT(primitive root mod p, 1 mod w),
t' = t^-1 mod v, K = CRT(1 mod p, 0 mod w) (p K = 0 = w (1 - K)), b0 with (t - 1) b0 = w."""
import math, sys, pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent / "lean" / "SignedDifferenceSets"
NL = "\n"


def crt(a, p, b, w):
    """x mod p*w with x = a mod p, x = b mod w."""
    return next(x for x in range(p * w) if x % p == a % p and x % w == b % w)


def is_prim(g, p):
    return len({pow(g, i, p) for i in range(p - 1)}) == p - 1


def params(v, k, lam, p):
    w = v // p
    assert v == p * w and math.gcd(p, w) == 1
    n = k - lam
    e = round(math.log(n, p))
    assert p ** e == n, (n, p)
    s = math.isqrt(n)
    g = next(g for g in range(2, p) if is_prim(g, p))
    t = crt(g, p, 1, w)
    tp = pow(t, -1, v)
    K = crt(1, p, 0, w)
    b0 = next(b for b in range(v) if (t - 1) * b % v == w % v)
    return dict(n=n, p=p, w=w, e=e, t=t, tp=tp, K=K, b0=b0, s=s)


def doc(rid, v, k, lam, p, q, extra):
    return (f"/-- {rid}: no SDS ({v}, {k}, {lam}) in `ZMod {v}` (Arasu–Ma at p = {p}, "
            f"w = {q['w']}, n = {q['n']};{NL}t = {q['t']}{extra}). -/{NL}")


def row(rid, v, k, lam, p, mode=""):
    v, k, lam, p = map(int, (v, k, lam, p))
    q = params(v, k, lam, p)
    name = rid.lower() + "_not_hasSDS"
    if mode == "count":
        assert p >= 10 and lam < 2 * q["n"] - 2 * q["w"]
        return (doc(rid, v, k, lam, p, q, "; count: λ < 2 n − 2 w") +
                f"theorem {name} : ¬ HasSDS (ZMod {v}) {k} {lam} :={NL}"
                f"  not_hasSDS_of_a1CountRow (n := {q['n']}) (p := {p}) (w := {q['w']}) "
                f"(e := {q['e']}) (t := {q['t']}){NL}"
                f"    (t' := {q['tp']}) (K := {q['K']}) (b0 := {q['b0']}) (by decide +kernel){NL}")
    assert q["s"] ** 2 == q["n"]
    return (doc(rid, v, k, lam, p, q, "") +
            f"theorem {name} : ¬ HasSDS (ZMod {v}) {k} {lam} :={NL}"
            f"  not_hasSDS_of_a1Row (n := {q['n']}) (p := {p}) (w := {q['w']}) (e := {q['e']}) "
            f"(t := {q['t']}){NL}"
            f"    (t' := {q['tp']}) (K := {q['K']}) (b0 := {q['b0']}) (s := {q['s']}) "
            f"(by decide +kernel){NL}")


def split_row(rid, v, k, lam, p, d, per, npos, nneg):
    v, k, lam, p, d, per, npos, nneg = map(int, (v, k, lam, p, d, per, npos, nneg))
    q = params(v, k, lam, p)
    w, n, s, r = q["w"], q["n"], q["s"], rid.lower()
    assert s * s == n
    out = [f"/-- {rid}: the arithmetic and finite checks. -/{NL}"
           f"theorem {r}_base : A1Base {v} {k} {lam} {n} {p} {w} {q['e']} {q['t']} {q['tp']} "
           f"{q['K']} {q['b0']} := by{NL}  decide +kernel{NL}"]
    for tag, sv, N in (("pos", f"{s}", npos), ("neg", f"(-{s})", nneg)):
        cuts = list(range(per, N, per)) + [N]
        out.append(f"/-- {rid}: the cycle labels and {N} nodes at depth {d} (sum {sv}). -/{NL}"
                   f"theorem {r}_top_{tag} : x0Top {w} {n} {p} {sv} {d} {N} = true := by{NL}"
                   f"  decide +kernel{NL}")
        a = 0
        for i, b in enumerate(cuts):
            out.append(f"/-- {rid}: nodes {a} to {b - 1} (sum {sv}). -/{NL}"
                       f"theorem {r}_{tag}_s{i} : x0Slice {w} {n} {p} {sv} {d} {a} {b} = true := by"
                       f"{NL}  decide +kernel{NL}")
            a = b
        chain = "".join(f"      (SlicesPass.cons {r}_{tag}_s{i} <|{NL}" for i in range(len(cuts)))
        cl = ("," + NL + "      ").join(", ".join(map(str, cuts[i:i + 15]))
                                          for i in range(0, len(cuts), 15))
        out.append(f"/-- {rid}: no `X₀` with sum {sv}. -/{NL}"
                   f"theorem {r}_search_{tag} : x0Search {w} {n} {p} {sv} = true :={NL}"
                   f"  x0Search_of_slices {r}_top_{tag} [{cl}]{NL}{chain}"
                   f"      SlicesPass.single{')' * len(cuts)} le_rfl{NL}")
    out.append(doc(rid, v, k, lam, p, q, "; split search") +
               f"theorem {r}_not_hasSDS : ¬ HasSDS (ZMod {v}) {k} {lam} :={NL}"
               f"  not_hasSDS_of_a1Row (a1Row_of {r}_base (by norm_num) {r}_search_pos "
               f"{r}_search_neg){NL}")
    return NL.join(out)


def main():
    part = int(sys.argv[1])
    rows = [a.split(":") for a in sys.argv[2:]]
    ids = ", ".join(r[0] for r in rows)
    split = any(len(r) > 5 and r[5] == "split" for r in rows)
    body = NL.join(split_row(*r[:5], *r[6:]) if len(r) > 5 and r[5] == "split" else row(*r)
                   for r in rows)
    imp = "ArasuMaSplit" if split else "ArasuMa"
    text = f"""module

public import SignedDifferenceSets.{imp}

/-!
# Rows killed by Arasu–Ma in SDS form (R86, A1), part {part:02d}

{ids}.

S1–S5 (`ArasuMa.lean`) leave an `X₀` on `ZMod w` with values `0, ±1, ±2`, fixed by `p` after a
translate; the search finds none (or, for `p ≥ 10`, the count `λ ≥ 2 n − 2 w` fails).
Generated by `solver/a1rows.py`.
-/

@[expose] public section

namespace SignedDifferenceSets.ArasuMaRows

open ArasuMa CosetSearch

set_option maxRecDepth 100000

{body}
end SignedDifferenceSets.ArasuMaRows
"""
    out = ROOT / "ArasuMaRows" / f"Part{part:02d}.lean"
    out.parent.mkdir(exist_ok=True)
    out.write_text(text, encoding="utf-8")
    print(out)


if __name__ == "__main__":
    main()
