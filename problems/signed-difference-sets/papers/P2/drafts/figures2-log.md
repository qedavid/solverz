# Figures log 2 (four figures that carry mathematics)

2026-11-30, one agent; no commits.

## Figures

| Figure | File | Where | Data |
|---|---|---|---|
| `fig:ma-noncyclic` | `figures/ma-noncyclic.tex` | §4, after `rem:ma-noncyclic`; ref in `ex:ma-noncyclic` | `sds981` (Tests/Statement.lean) and the four terms of `sds981_eq_subgroup_sum` (Tests/MaNonCyclic.lean), read at the baseline tag |
| `fig:slice` | `figures/slice.tex` | §5, before `thm:slice`; ref in the slice definition | none: schematic |
| `fig:halving` | `figures/halving.tex` | §4, before `ex:halving`; ref after "The sources split…" | `objects/O79.txt` (N448, (54,38,2)) and the halves `Z`, `T` from Doubling/N448.lean's masks |
| `fig:sieve` | `figures/sieve.tex` | not `\input` (for §9 or the introduction) | `build/sieve.tex` (sieve.py) → `build/fig-sieve.dat` |

- figures.py checks: `sds981` is a (9,8,−1) SDS, every coset of each of the 4 subgroups of order 3 has two values ≢ mod 3, and
  D equals the Lean signed sum of the four shifted subgroups; O79 is a (54,38,2) SDS, read on Z₂ × Z₃³ by c ↦ (c mod 2, c mod 3)
  (Lean's `N448.iso`) it equals Z + T / Z − T on the two layers, Z is (27,10,1), T is (27,9,0), supports disjoint; the sieve flow
  22,459 → … → 3,373 − 43 = 3,330 matches `\sieveLeft*` and `openAfterHeWu`/`stillOpen`. `is_sds` rejects Lean's broken
  copy of `sds981`. Caption parameters of fig:halving are macros (`\figHalfParams` etc.).
- Panel (a) of fig:ma-noncyclic marks the cosets of ⟨(1,1)⟩ (diagonals; rows and columns would be trivial to see). Matrix
  orientation (row x₁, column x₂) follows the example's text, not fig:lines' Cartesian layout.
- The slice lemma: the slices are the cosets {j} × V of V (indexed by Z_p), not cosets of the subgroup of order p. No real
  example: every `exists` case in instances.csv with p ∥ n and p | v (44) is a Paley (p, p−1, −1) on Z_p, so V is trivial and
  the lemma is an identity; exhaustive searches (scratch/figs2) found no SDS with p ∥ n, p ∥ v, |V| > 1 for v = 6, 10, 12,
  14, 15, nor any integer function with flat autocorrelation and p ∥ n on Z₃×Z₂, Z₂×Z₃ (values |a| ≤ 4) or Z₂×Z₅ (−1…2).
  So the figure is labelled schematic and shows no values.
- Halving: the smallest real split (the (6,4,0) of fig:contraction, Z = [0], T = −[1]) is trivial; N448's (54,38,2) has λ ≠ 0,
  is Lean-checked and fits as K = Z₃³ drawn as three 3×3 grids. The caption cites Theorem `thm:doubling` (§8, added
  concurrently by another agent); the text after thm:halving now says "for a set with λ ≠ 0".

## Build

- latexmkrc: figures.py moved after sieve.py (it reads build/sieve.tex). main.tex: TikZ libraries `patterns`,
  `decorations.pathreplacing` (since committed with the researcher's ccd3c741/ae5fab17 title commits).
- `latexmk -outdir=build/figures2`: exit 0, no undefined references; no box warnings from the new figures (the remaining
  overfull boxes are in the existence tables and appendix, other agents' work). One intermediate build failed on
  constructions.tex:236 (another agent's `\bar`), fixed by them.
- sieve.tex compiles in the scratch wrapper `scratch/figs2/wrap/figwrap.tex` (run from papers/P2). Counts inside the bars
  are drawn after the axis at named coordinates: stacked bars are drawn at the end of the axis and covered nodes placed
  inside it (`clip mode=individual` did not help, `pgfonlayer` inside the axis breaks).
- PNGs: build/figures2/png/fig-ma-noncyclic-12.png, fig-halving-13.png, fig-slice-19.png, fig-sieve-scratch.png.
