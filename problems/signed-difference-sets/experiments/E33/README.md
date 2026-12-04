# E33 The worked case N280 (45, 33, 2) on Z₃ × Z₁₅: its quotient vectors, by brute force

**Tests.** P2 §9.4's counts of the contraction vectors of the worked case on its small quotients (\wkImgThree, \wkImgFive, \wkImgNine), which `worked.contractions` (with C4, `opencases.py`) computes at every build · **Uses.** C3, C4 · **Scope.** the quotients Z₃ (c = 15), Z₅ (c = 9), Z₃² (c = 5) · **Decides.** Whether the printed counts are right. Computed, not in Lean.
**Command.** From the problem folder: `python experiments/E33/check.py` · **Commit.** this folder; `papers/P2/data/open/worked.py` · **Date.** 2026-12-01.
**Inputs.** none (the key).
**Validated.** It is itself the validation of `worked.contractions`: a plain enumeration of every vector of [−c, c]^|H| (Z₃, Z₅), and a meet-in-the-middle over the sum for Z₃² (11⁹ vectors), each tested directly for W W^(−1) = n + λcH.
**Machine, Runtime.** Ryzen 7 3700X, below-normal priority · 14 s.
**Checked.** No Review.

**Outcome.** Z₃: 6 = 6; Z₅: 20 = 20; Z₃²: 144 = 144; equal as sets; all pass C4: the printed 6, 20, 144 stand (`check.out`).
**Data.** `check.out`.

## Limits

- The other numbers of the worked case (cut runs, the floating-point spectral run, the kernel-cost estimate) are read from `data/open/worked-N280.tsv`, which copies search records from scratch (searches labelled N; the cost estimate from scratch/kernel-cost, not recorded).
