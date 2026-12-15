# E25 N74: every (27, 17, 8) SDS on Z₃ × Z₉, exhaustively

**Tests.** Whether N74 (27, 17, 8) on Z₃ × Z₉, "Yes / Prime Power Pair" in Gordon's table with no stored set, has a set ([R67](../../reviews/R67.md) "For the user": possibly the same filing error as N63320) · **Uses.** C1, C2 · **Scope.** one row, with two controls · **Decides.** A set found ⇒ Gordon's "Yes" stands and no correction is proposed; none found ⇒ a correction candidate for the user. Computed, not in Lean.
**Command.** From this folder: `python search.py 3,9 sets_3_9.txt`; controls `python search.py 3,3,3 sets_3_3_3.txt`, `python search.py 27` · **Commit.** this folder · **Date.** 2026-12-01 (a first run in `/tmp` during the completeness check of 2026-11-30, not kept, found the same 108).
**Inputs.** None.
**Validated.** Positive control Z₃³ (N73, Lean `Answer.N73.hasSDS`, object O11): 3,042 sets, O11 among them (translated, the minus at 0). Negative control Z₂₇ (N75, `none` by C21 in Lean): 0 sets. Every set found is rechecked by a plain-Python autocorrelation (the `assert` in `search.py`).
**Machine, Runtime.** Ryzen 7 3700X, Python 3.11.9 with NumPy · 13–27 s per group.

**Outcome.** 108 SDS (27, 17, 8) on Z₃ × Z₉ with the minus point at 0 (`sets_3_9.txt`). Gordon's "Yes" for N74 stands: no correction. R67's open point is closed.
**Data.** `run.out`, `sets_3_9.txt`, `sets_3_3_3.txt`.

## Method

s² = k + λ(v − 1) = 225, so s = ±15; up to negation (C2) s = 15 and every SDS has exactly (k − s)/2 = 1 minus point, which a translation (C2) puts at 0. The search tests all C(26, 16) = 5,311,735 choices of the 16 plus points among the 26 other elements: autocorrelation 8 at every g ≠ 0, vectorized in NumPy batches, each hit rechecked in plain Python.

## Limits

Not in Lean; the row keeps Gordon's evidence in `instances.csv`. A found set could become an object with `Answer.N74.hasSDS` if wanted (not done: the row is `exists` already).
