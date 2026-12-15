# E34 The 47 float-enumerated E cases: their channel and contraction lists in exact arithmetic

**Tests.** Whether the candidate lists behind 47 `none` decisions, enumerated in floating point, are complete: the
contraction list and every channel list (one per order u of the Galois classes of characters of U) recomputed by an
exact enumeration and compared with the sizes the deciding run recorded · **Uses.** C10 (Lean), Tan 2018 Thm 3.4
(validated, not in Lean): the lists' definition, as in join.py · **Scope.** the 47 cases of `papers/P2/data/open/e-audit.tsv`
downgraded E → N for floating-point lists (2026-12-01 decision): 35 structure cases (S1–S3, decided by R58's own join on
the structure engine's lists) and 12 join cases (join.py alone; R53's exact engine undecided). Not here: the 13
structure cases R58's own join did not finish (their join, not their lists, is the gap) · **Decides.** Per case: if
every list the decision used has the same size exactly, the decision rests on exact lists (the float list is a subset
of the exact one, each of its entries having passed an exact check, so equal size means equal lists) and the case
returns to E; a smaller float list would be a missed candidate (a finding); a list not finished stays N. Computed, not
in Lean.
**Command.** From this folder: `rustc -O xenum.rs` (→ `xenum.exe`); `python refs.py <main-folder scratch>` (→
`cases.tsv`: the recorded sizes); `python run.py keys validate_keys.tsv 60` and `python run.py validate`; `python
run.py cases <cap s>`; `python run.py compare` · **Commit.** this folder · **Date.** 2026-12-01 (night).
**Inputs.** `e-audit.tsv`; the deciding runs' records in the main folder's git-ignored scratch (structure round
`ideator/2026-11-15-structure/eng/*.jsonl`, the join `library/coverage/join/out/*.jsonl`), read by `refs.py`;
`engine/join.py` (an unchanged copy of the join's join.py, identical to the structure engine's), `engine/spec4.py`
(unchanged copy of the structure engine's spectral builder), `engine/xeng.py` (unchanged copy of `reviews/R54/xeng.py`).
**Validated.** 20 rows where R53's exact, independent engine (`ind12`, `reviews/R53/ind/ind.rs`) completed every list
(16 `none` rows with an order u ≥ 3, 4 rows with a set; seeded sample of its outputs, theorem-free runs excluded):
contraction count and every list size equal on **20 of 20** (`validate_keys.tsv`, `validate.out`), including an empty
list (N27777, u = 3) and the spectral builder's lists (N26265 u = 3, N34061 u = 8).
**Machine, Runtime.** Ryzen 7 3700X, Python 3.11 + Rust, one process, below-normal priority, 1 GB RAM cap per case
(peak about 0.56 GB), a case starts with its cap + 6 GB (from 13:31: + 4 GB) available · pass 1 60 s per case
(05:50–07:42, interrupted 06:35–07:28), pass 2 300 s per case on 17 (13:30–14:47).
**Checked.** No Review.

**Outcome.** (`compare.tsv`, `compare.out`; pass 1 at 60 s per case, pass 2 at 300 s on the 17 cases pass 1 left)
**35 of 47 EQUAL, 0 DIFFER, 12 undecided.** On 35 cases every list the decision used has exactly its recorded size
(the contraction count too): join 11 of 12 (N16297, N27530, N29670, N31656, N49463, N52090, N52420, N54352, N54397,
N60399, N69738), structure 24 of 35 (N24870, N24895, N24896, N24955, N24956, N25000, N25001, N30801, N35235, N52050,
N54532, N60736, N60751, N60845, N69017, N69219, N69365, N69383, N69553, N69554, N69578, N69579, N69688, N69689). No list
differed: the floating-point enumeration dropped nothing on any list finished here. On N31656 (u = 3), N52090 and
N52420 (u = 8, a list the join had cut) the exact list is complete and empty: no SDS from the lists alone (given C10
and Thm 3.4). Undecided (time cap, no disagreement): contraction not finished on N43586, N43598, N58764, N58878,
N61688, N69161, N69339 (records 328–690 contractions); a list not finished on N31358 (u = 2), N43587, N43599 (u = 3),
N49366, N49464 (u = 6, 12). `searches.py` (via `search_trace.py`) now traces the 35 as exhaustive: they are E again.
**Data.** `cases.tsv`, `out/cases.jsonl`, `compare.tsv`, `compare.out`; validation `validate_keys.tsv`,
`out/validate_keys.jsonl`, `out/val2.jsonl`, `validate.out`.

## Method

The lists are join.py's (`engine/join.py`): the contraction (every M-fixed c on V with |c| ≤ |U|, Σ|c| ≤ k, sum s > 0,
c c⁽⁻¹⁾ = n + λ|U|V) and, per order u, every orbit-constant X ∈ ℤ[ζ_u][V] in Tan's normal form (forms A, B, C) with
values that can be fibre values, Σ support ≤ k and X X⁽⁻¹⁾ = n, closed under V-translation ('all'). `xlists.py` keeps
join.py's Row, admissible t, orbit setups, value bound, fibre-value test, form-B filter and translate closure (integer
code), and replaces each floating-point step:

| join.py (float) | E34 (exact) |
|---|---|
| value sets beyond raw patterns: Fincke–Pohst in floats, slack 1e-6 | Fincke–Pohst in exact rationals (`exact_short_vectors`); a non-prime-power u's bounds max\|σ(r)\| ≤ \|U\| and ⌈max\|σ(r)\|⌉ decided in certified fixed point with an exact equality fallback (`abs2_vs`) |
| orbit search `enumk.exe`: \|ψ(S)\| tests in f64, slack 1e-6 inside the tree, 1e-3 at the leaves | `xenum.rs`: the same search with every \|ψ(S)\| test in integers: inputs within 1 unit of 2⁻²⁰, each character sum with a proven error bound, a branch cut only when the bounds exclude the target for some character (all characters at every node for the contraction; the trivial one inside the tree and all at the leaves for the channels, as enumk) |
| leaf check: FFT, 1e-6 filter, then rounding | X X⁽⁻¹⁾ = n (c c⁽⁻¹⁾ = n + λ\|U\|V) in exact integers in ℤ[ζ_u][V] |
| the structure engine's spectral builder (spec4 + `latmin3.exe`: float LLL / Fincke–Pohst) | the same builder (`xspec.py`) with R54's exact lattice engine (`xeng.py`), the exact fibre-support test and the exact leaf check; used for an order when xenum's share of the time (35 %) runs out |

So no floating-point value decides whether a candidate is kept or dropped (floats in xeng only choose LLL steps).

## Limits

- Thm 3.4 and C10 are the lists' definition here as in the decisions; nothing is checked without them.
- Only the lists are recomputed; the joins on them are the decisions' own (R58's own join for the 35, join.py's join
  for the 12, both integer code, reviewed in R58 and R53).
- Equal size implies equal lists only because every entry of the float list passed an exact check of the same
  definition; contents were not compared entry by entry.
