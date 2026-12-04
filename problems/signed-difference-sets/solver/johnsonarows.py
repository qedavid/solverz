"""Lean files for the four cases Theorem A settles (E35: N31416, N9542, N33768, N33766).

`johnsonarows.py <id> <part>`: writes lean/SignedDifferenceSets/JohnsonARows/Part<NN>.lean (never
over an existing file): the orbit search of x -> t x for sign sum s split into slices
(`OrbitSearchSplit`, as `solver/orbitsplit.py`), `<id>_orbitExhaust`, and the row theorem through
`JohnsonA.not_hasSDS_of_dvd_W` with the divisibility of Theorem A at the row's primes
(`JohnsonA.pow_dvd_W_row`). Standard library only; Lean rechecks everything.
"""
import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "solver"))
from orbitsplit import NODE_EQ, SETUP, Search, cost, lean_int, lean_list, split, wrap  # noqa: E402

OUT = Path(__file__).resolve().parents[1] / "lean" / "SignedDifferenceSets" / "JohnsonARows"

# id: shape, k, λ, t, s, primes (q, E, w, v', b, e', f, n'), n₁ as a Lean term, m, the key, a note.
ROWS = {
    "N31416": ([341], 21, 1, 5, 19, [(5, 1, 0, 341, 0, 341, 1, 4)], 5, 4,
               "SDS(341,21,1,[341])", "q = 5 ∤ v, t = 5: 5 ∣ W, 5 > β = 3"),
    "N33768": ([2, 4, 44], 40, 4, 3, 38, [(3, 2, 0, 352, 0, 44, 1, 4)], 9, 4,
               "SDS(352,40,4,[2,4,44])", "q = 3 ∤ v, t = 3: 9 ∣ W, 9 > β = 6"),
    "N33766": ([2, 2, 2, 44], 40, 4, 3, 38, [(3, 2, 0, 352, 0, 44, 1, 4)], 9, 4,
               "SDS(352,40,4,[2,2,2,44])", "q = 3 ∤ v, t = 3: 9 ∣ W, 9 > β = 6"),
    "N9542": ([3, 66], 150, 50, 5, 100,
              [(2, 2, 1, 99, 0, 33, 5, 25), (5, 2, 0, 198, 0, 66, 1, 4)], 50, 2,
              "SDS(198,150,50,[3,66])",
              "t = 5; q = 2 ∣ v with −1 ≡ 2^5 (mod 33): 2^(2−1) ∣ W; q = 5 ∤ v, t = 5: 25 ∣ W; "
              "50 > β = 48"),
}


def prime_term(ms, q, E, w, vp, b, ep, f, n_, t):
    """The divisibility at one prime; groups joined by NBSP so `wrap` never splits them."""
    good = ("Or.inl (by decide +kernel)" if t % ep == pow(q, f) % ep
            else "Or.inr (by decide +kernel)")
    dk = "(by decide +kernel)"
    groups = [f"pow_dvd_W_row", f"(ms := {lean_list(ms)})", "ha", f"(q := {q})", f"(E := {E})",
              f"(w := {w})", f"(v' := {vp})", f"(b := {b})", f"(e' := {ep})", f"(f := {f})",
              f"(t := {t})", "(by norm_num)", f"(n' := {n_})"] + [dk] * 7 + [f"({good})", "g"]
    return " ".join(g.replace(" ", NBSP) for g in groups)


def unbreak(text):
    return text.replace(NBSP, " ")


NBSP = "§"


def main(nid, part):
    ms, k, lam, t, s, primes, n1, m, key, note = ROWS[nid]
    v = math.prod(ms)
    name = nid.lower()
    S = Search(ms, k, lam, t, s)
    st = [0, 0, 0]
    assert S.run(S.root(), st), "a sign choice survives"
    d, cuts, costs = split(S)
    data = f"{lean_list(ms)} {k} {lean_int(lam)} {t} {s} {d}"
    slices = []
    for i, (a, b) in enumerate(zip(cuts, cuts[1:])):
        slices.append(f"theorem {name}_slice{i} : orbitSlice {data} {a} {b} = true := by\n"
                      f"  decide +kernel\n")
    chain = "".join(f"      .cons {name}_slice{i} <|\n" for i in range(len(cuts) - 1))
    exhaust = (f"/-- {nid}: {S.r} orbits of x ↦ {t}x, {st[0]} nodes; split at depth {d} into "
               f"{len(cuts) - 1} slices. -/\n"
               f"theorem {name}_orbitExhaust : orbitExhaust {lean_list(ms)} {k} {lean_int(lam)} "
               f"{t} {s} = true :=\n"
               f"  orbitExhaust_of_slices (ms := {lean_list(ms)}) (k := {k}) (lam := {lean_int(lam)})"
               f" (t := {t}) (s := {s}) (d := {d})\n"
               f"{wrap(lean_list(cuts[1:]), '    ', '      ')}\n"
               f"    (by decide +kernel) <|\n{chain}      .single\n")
    pts = [prime_term(ms, *p, t) for p in primes]
    if len(pts) == 1:
        q, E, w = primes[0][:3]
        n1_term = f"(({q} : ℕ) : ℤ) ^ ({E} - {w})"
        div = "fun a ha g =>\n" + unbreak(wrap(pts[0], "      ", "        "))
    else:
        (q1, E1, w1), (q2, E2, w2) = primes[0][:3], primes[1][:3]
        n1_term = f"(({q1} : ℕ) : ℤ) ^ ({E1} - {w1}) * (({q2} : ℕ) : ℤ) ^ ({E2} - {w2})"
        div = ("fun a ha g => IsCoprime.mul_dvd\n"
               "      (Int.isCoprime_iff_gcd_eq_one.2 (by decide +kernel))\n"
               + unbreak(wrap(f"({pts[0]})", "      ", "        ")) + "\n"
               + unbreak(wrap(f"({pts[1]})", "      ", "        ")))
    grp = " × ".join(f"ZMod {x}" for x in ms)
    doc = (f"/-- {nid}, {key}: no SDS. Theorem A ({note}) fixes a translate under x ↦ {t}x, "
           f"and the orbit exhaust finds none. -/")
    closing = (wrap(doc, "", "") + "\n"
               f"theorem {name}_not_hasSDS : ¬ HasSDS ({grp}) {k} {lean_int(lam)} :=\n"
               f"  not_hasSDS_of_dvd_W (ms := {lean_list(ms)}) (t := {t}) (s := {s})\n"
               f"    (n₁ := {n1_term}) (m := {m}) _\n"
               f"    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n"
               f"    (by decide +kernel)\n"
               f"    ({div})\n"
               f"    {name}_orbitExhaust\n")
    text = f"""module

public import SignedDifferenceSets.JohnsonA

/-!
# Theorem A, case {nid} ({key})

{wrap(f"Theorem A ({note}) makes x ↦ {t}x fix a translate of any SDS; the orbit search over its {S.r} orbits, split into {len(cuts) - 1} slices of the frontier at depth {d}, finds none. Generated by `johnsonarows.py`.", "", "")}
-/

@[expose] public section

namespace SignedDifferenceSets.JohnsonARows

open JohnsonA

set_option maxRecDepth 100000
-- One declaration at a time: the slices' kernel checks would otherwise run in parallel and their
-- memory add up.
set_option Elab.async false

{chr(10).join(slices)}
{exhaust}
{closing}
end SignedDifferenceSets.JohnsonARows
"""
    OUT.mkdir(exist_ok=True)
    path = OUT / f"Part{part:02d}.lean"
    if path.exists():
        sys.exit(f"{path} exists")
    path.write_text(text, encoding="utf-8", newline="\n")
    print(f"{path.name}: {nid} r={S.r} nodes={st[0]} cost={cost(st):.0f} depth={d} "
          f"slices={len(cuts) - 1}")


if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]))
