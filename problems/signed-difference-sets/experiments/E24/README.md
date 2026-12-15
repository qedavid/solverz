# E24 The (243, 177, 96) twins: no index-3 building set on Z₉² or Z₃² × Z₉ (integer program, HiGHS)

**Tests.** Whether N14830 (Z₃² × Z₂₇), N14831 (Z₃ × Z₉²) and N14833 (Z₉ × Z₂₇), the open (243, 177, 96) cases, have a set built from an index-3 building set (D = A₀ + gA₁ + g²A₂ cross-constant over a subgroup N of order 81) · **Uses.** C1, C2, C3; fact F7 of the twins notes (proved on paper, not reviewed alone: the piece sums are (54, 54, 45), and N ≅ Z₃ × Z₂₇ or Z₈₁ is impossible, since it would give a set on Z₃ × Z₈₁, `none` by C21) · **Scope.** N = Z₉² (index-3 subgroup of N14831, N14833) and N = Z₃² × Z₉ (of N14830, N14831) · **Decides.** No building set on either N ⇒ none of the three cases has a building-set (flat-transfer) construction. It does not decide existence. **Non-exhaustive:** the verdicts are HiGHS's in floating point, not certified.
**Command.** From this folder (the code reads and writes `logs/`): `python decomp.py 9,9 54,54,45 10 c99_177`; `python decomp.py 3,3,9 54,54,45 2 c339_177`, then the refinement `python decomp.py 3,3,9 54,54,45 2 c339_177 3600` (60 s and 300 s refinements are built in); the three pieces left: `python unk3.py <mask> <sigma> <seed> <time limit>` (masks 4522/45, 9085/54, 25453/54; seeds 1, 2). Validation runs: the same with sums `36,36,27` · **Commit.** code copied unchanged from this worktree's git-ignored `scratch/twins/` (2026-11-30), first committed here · **Date.** 2026-11-30 (runs); recorded 2026-12-01, with re-runs in `rerun/`.
**Inputs.** None.
**Validated.** On the (243, 121, 40) sums (36, 36, 27) the same pipeline re-finds a building set on Z₉² (56 partitions; the kind found earlier by the global MILP for N14600, N14602) and finds one on Z₃² × Z₉ (2,400 partitions) that gives N14599's set, which Lean checks (`Answer.N14599.hasSDS`, Z110).
**Machine, Runtime.** Ryzen 7 3700X, Python 3.11.9, SciPy 1.17.1 (HiGHS through `scipy.optimize.milp`) · Z₉²: 11 min; Z₃² × Z₉: 65 min plus 4 min of refinement; the three pieces 0.1–3 s each.
**Checked.** No Review of its own. R115 reviewed the four (243, 121, 40) sets this pipeline produced, not the k = 177 verdicts.

**Outcome.** No index-3 building set for (243, 177, 96) on Z₉² (521 piece programs, 9 unknown, and no partition even with the unknown pieces counted as feasible) or on Z₃² × Z₉ (4,616 piece programs; 895 unknown at 2 s, 54 at 60 s, 3 at 300 s; those 3 infeasible with random objectives). So N14830, N14831 and N14833 have no building-set construction, up to HiGHS's verdicts. P2 prints this as a search, not a proof (§11 problem 1).
**Data.** `logs/decomp_*.out` (the original runs; `_121` are the validation runs), `rerun/` (the 2026-12-01 re-runs: `unk3.out`, `logs/decomp_c99_177.out`).
Re-run 2026-12-01 (fresh, no piece cache): Z₉² again 521 piece programs, feasible orbits 15 / 5, 6 unknown (9 originally; time-limit noise), 0 partitions; the three Z₃² × Z₉ pieces infeasible (HiGHS status 2) with seeds 1 and 2, 0.1–3.3 s. The 65-min Z₃² × Z₉ run was not repeated.

Recorded after the run: the search was exploration in `scratch/twins/` (the twins round of 2026-11-30, `notes.md` there); its (243, 121, 40) results became Z110.

## Question

For (243, 121, 40) the open groups of order 243 got sets from index-3 building sets (Z110, `ex:twins`). Does the same construction give a (243, 177, 96) set on the three open groups Z₃² × Z₂₇, Z₃ × Z₉² and Z₉ × Z₂₇?

## Method

On a group of order 243 with n = 81 every nontrivial character value of an SDS is ±9ζ (twins notes, F1). A building set over N (|N| = 81, index 3) is three pieces A₀, A₁, A₂ on N with values in {0, ±1} and sums (54, 54, 45), each nontrivial character class of N's dual owned by exactly one piece (|χ(A_t)| = 9 there, 0 on the other classes). The pieces do not interact, so:
1. `decomp.py` lists the subsets S of nontrivial character classes up to Aut(N) (Z₉²: 16 classes, 350 orbits; Z₃² × Z₉: 22 classes, 3,112 orbits) and, for each orbit and piece sum σ, asks `pmilp.solve_piece` whether a piece owning exactly S with sum σ exists: a MILP whose variables are one (sign, phase) per owned class and the {0, ±1} values, with 81·A(x) = σ + 9·Σ ε_C c_o(j_C − ⟨c_C, x⟩) (Fourier inversion with Ramanujan sums). A weight filter (σ²/81 + Σ φ(o_C) ≤ 81) removes most subsets first. A piece whose MILP hits the time limit or crashes HiGHS (`safepiece.py` runs each in a worker process) is unknown.
2. An exact-cover pass looks for S₀ ⊔ S₁ ⊔ S₂ = all classes with feasible pieces for (54, 54, 45), counting unknown pieces as possibly feasible.
3. Unknown pieces that occur in a candidate partition are re-solved with 60 s and 300 s limits; the last three (they crash HiGHS with the zero objective) with random objectives (`unk3.py`, seeds 1, 2), which leave the feasible set unchanged.

## Result

| N | Piece programs | Feasible piece orbits (σ = 45 / 54) | Unknown | Partitions |
|---|---|---|---|---|
| Z₉² | 521 (10 s) | 15 / 5 | 9 | 0, also with the unknown counted feasible |
| Z₃² × Z₉ | 4,616 (2 s) | 65 / 21 | 895 → 54 (60 s) → 3 (300 s) → 0 (random objectives: infeasible) | 0 |

Every index-3 subgroup of the three groups is Z₉², Z₃² × Z₉ or Z₃ × Z₂₇ (excluded by F7), so none of N14830, N14831, N14833 has a building-set construction.

## Limits

- Floating point: HiGHS's infeasibility verdicts are not certified (no dual certificate checked in exact arithmetic, no Lean). The label in P2 is non-exhaustive.
- Building sets only: a set that is not cross-constant over an index-3 subgroup is not excluded; the cases stay open (P2 §11 problem 1). Johnson's dataset claims some of them as excluded without public evidence.
- The global MILP over all of D (`fmilp.py`, twins notes) and the global building-set MILP on Z₉² for k = 177 (`bmilp.py`, 1,800 s) did not finish; the decomposition is the run that counts.
