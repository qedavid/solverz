# E29 The no-loss count: cases with a set that Ma's lemma on the whole Sylow subgroup would exclude

**Tests.** rem:ma-noncyclic's count \noLossExists: applying Result thm:ma with the whole Sylow p-subgroup S in place of a cyclic Z_{p^j} would exclude every case with p^b > 2v/(|S| |K'|); how many of them have a set · **Uses.** thm:ma (Lean) for the control · **Scope.** all 70,543 cases of `instances.csv` · **Decides.** The count printed in P2 §4 (and that the hypothetical rule is false). Computed, not in Lean.
**Command.** From the problem folder: `python experiments/E29/check.py` · **Commit.** this folder; the paper's code `papers/P2/data/noloss/noloss.py` (82089942, read by `numbers.py`) · **Date.** 2026-12-01.
**Inputs.** `instances.csv` (working tree).
**Validated.** An independent implementation (own factorization, self-conjugacy by the multiplicative order, K' as the largest K/mK with p self-conjugate mod m) agrees with `noloss.analyse` on every one of the 70,543 cases. Control: the cyclic form, Result thm:ma itself (a Lean theorem), computed by the same code, excludes **0** cases with a set; a hand check: N14598 (243,121,40) on Z₃³ × Z₉, p = 3, b = 2, |S| = 243, exp S = 9, K' = 1: 3² = 9 > 2·243/243 = 2 (no-loss form fires), 9 ≤ 2·243/9 = 54 (thm:ma does not).
**Machine, Runtime.** Ryzen 7 3700X, below-normal priority · under a minute.
**Checked.** No Review.

**Outcome.** **445** cases with a set are excluded by the no-loss form (equal to \noLossExists). Of them 430 have a Lean-checked set in `instances.csv`; 15 have a set only on the table's or the literature's word (N2, N19, N53, N74, N360, N669, N1327, N3106, N3242, N3377, N6796, N15234, N16937, N22648, N35872; N74's set E25 recomputed).
**Data.** `check.out`.

## Limits

- The count is over Gordon's table only; "cases that have a set" includes the 15 without a Lean-checked set.
