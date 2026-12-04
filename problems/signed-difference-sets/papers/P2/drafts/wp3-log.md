# WP3 records cleanup log (2026-12-01)

Housekeeping only: no new mathematics, no paper text, no Lean, nothing committed. Sources: `completeness-a.md`
(Undecided list and stale-record rows), `completeness-b.md`, `lean-outside-inventory.md` §6, `completeness-decisions.md`.

## 1. Claim statuses

- C105, C106, C107 → `verified`: in the root since 425657c9 (root build `--wfail` passed; axiom re-check of the IndexQ
  family, 261 theorems, clean; `scratch/unbuilt/AxBuilt.out`); reviews R67, R69, R105, R111. Date and evidence line added;
  "untracked, not yet in the root" removed.
- C110 → `verified`: `Tests/MaNonCyclic.lean` in the root since 17f2b965 (root build passed); axioms standard
  (`scratch/ma-noncyclic/progress.md`; R110 F2.1 with `scratch/r-c109-111/Axioms.lean`); R110 SURVIVES (single-subgroup
  form). "Not in the root yet", "Not reviewed yet" removed.
- C104: the stale "untracked, not yet in the root" and "its 62 rows settle once `IndexQRows/` is imported" replaced by the
  root import (425657c9).
- C108: "Not reviewed yet" → "Reviewed: R109"; its credit line's "To be confirmed by the refuter" → "Checked by R109".
- C111: the empty "**Review.** —" line removed; status "proved (computation, review pending)" → "proved (computation;
  R110 SURVIVES, 2026-11-29) … no Lean". Not verified (no Lean).
- `claims/_claims.md`: C105–C107 and C110 `verified`; C111 "proved (computation; R110)".

## 2. Ideas

Statuses set from each idea's claims and from its named rows in `instances.csv` (2026-12-01). `solved` here means the
idea's part is done: its claims verified and none of its target rows open (the problem as a whole is not solved).
- solved (9): I2, I3, I4, I6, I11, I12, I14, I15, I18 (checks: C8's condition, E8's 132 kills, R20's hits, sylow_hits,
  combsc_hits, b4_rows, n1_only: no open row).
- alive (16), each with its open lead: I1 (N280, N282, N341), I5 (5 of A5's kills open: N912, N915, N3487, N13057,
  N30838), I7 (49 PDS targets), I8 (see below), I9, I10, I13 (11 of b2_rows open), I16 (N280, N282, N341 still open:
  completeness-a's "done" was wrong for these three), I17, I19 (N14830, N14831, N14833, N31881, N31995), I20 (c ≥ 2),
  I21 (8 doubling targets), I22 (N45445), I23, I24 (N341, N1824, N6058, N6059, N16721, N20958), I25 (C55 list,
  QuotSplitRows.Part30, N11613).
- None `dead`: no claim is refuted.
- I23: 29 rows on Z_p² (p prime) are open, not the 10 completeness-a lists (p = 11: 5, 13: 5, 17: 2, 19: 17; 23 in
  `scratch/tomo/kills.txt`, 6 in per-row runs).
- I8 left `alive` although it has no open lead: its family is Polhill 2009 (C12, R117), and C12 is `known`, not
  verified, so `solved` would overstate it. For the user.
- `ideas/_ideas.md` updated.

## 3. Objects

O13, O34, O35, O36, O37, O39: Lean column `— (pending)` → `Answer.N131.hasSDS`, `Answer.N1164.hasSDS`,
`Answer.N3486.hasSDS`, `Answer.N11650.hasSDS`, `Answer.N11991.hasSDS`, `Answer.N24177.hasSDS` (from `instances.csv`;
all six modules imported in the root; rows tagged Z12, Z20, Z20, Z20, Z20, Z21).

## 4. README.md

Status line: 19,086 open entries settled (481 sets, 18,605 impossible); 95% of the table settled with the literature
(3,330 open); Solutions Z1–Z110 (`instances.csv`, `solutions.md`, P2 `numbers.tex` at p2-baseline-4). Structure kept.
The root README's Problems table and Done table still say 16,101 / 50 / 16,051 / 91%: on main, not touched here.

## 5. understanding.md

Counts only: 2026-12-01 95.28% settled, 3,330 open, 19,086 rows ours, Z1–Z110; the no-loss Ma count 70 → 445 (P2
`\noLossExists` at p2-baseline-4; 441 at p2-baseline-3, as C110 and completeness-a say; the current build gives 445);
the dated "Open 2026-11-19: 5,566" gets "(2026-12-01: 3,330)". The understanding itself is not rewritten.

## 6. journal.md

Entries added for 2026-11-26 to 2026-12-01 from `git log` (Solutions approved Z51–Z110, claims verified, Reviews
R96–R121, baselines p2-baseline-2/-3/-4, P2 steps, E20/E21, this cleanup), plus R96 under 2026-11-25. Consecutive P2
drafting commits are merged into one line where they form one step.

## 7. state.md

- "Needs the user" rewritten to the open items only: Gordon's stored sets (148 of 279 fail; N7891); Gordon
  communication (P5 and OneZero corrections unsent, his paper's reference, co-authorship); 4ndrxxs' Lean (bump or
  re-proof); the 1,599 untracked Lean files; E20's Gordon 2021 fetch and whether E21 needs a Review; release (Zenodo,
  sharing); the RAM watchdog's home; ideator requests. Removed as resolved: the C104–C106 integration, R75/R76 rows,
  the proposed Solutions of 2026-11-10/11 and C29, CW(195,100), P4's proposals, P5, N63320, R38's rdscomb wording; the
  stray "Needs the user" lines of 2026-11-23 and the 2026-11-26 "Decisions pending (1)–(5)".
- "Running": a new top entry (2026-12-01): only this cleanup. The old Running blocks are marked "Was running …"
  (kept for their pointers). A leftover process is still alive: PID 14996, `python exists_ctl.py`
  (`scratch/w19/q2/`, Q2's negative control, started 2026-11-23 18:08, last output 19:58): noted, not stopped.
- "Solutions gap": the Z47/Z39 mismatch marked reconciled. Focus and next step not changed.

## 8. solutions.md: Z47 and Z39

- Z47: the tags are right, the text was wrong. `ComplementRows` proves 65 rows and `TwoTorsionRows` 5, but each row
  carries one tag, the earlier Solution's: N761, N765, N3366, N28778, N28779, N28782, N28783, N17823 carry Z46, N758
  carries Z90. So Z47 = 61 rows (57 complement positivity + 4 H2). Statement fixed to "61 rows: complement positivity
  (57) and H2 (4)", the note names the 9.
- Z39: the tags are right. `MaDividedRows` holds 23 rows; N4195 came later and is tagged Z63 (approved 2026-11-26). Z39
  = 22 rows; statement fixed to 22.
- No tag changed in `instances.csv`.

## 9. Experiments

E22 is not used: `s9-outline.md` uses "E22" as a label for the cross-table credit-sieve script ("not an experiment"),
and its "E23" is the DS(4606) enumeration, so the new IDs follow it. E12–E19 are plan names in state.md/I16 (E12 reserved
by I16); no file uses E23–E25.
- **E23** DS(4606,1536,512) on Z₂ × Z₇² × Z₄₇ (`experiments/E23/`): R114's `rlib.py`, `validate.py`, `z329.py`,
  `kills.py` and the notes' engine (`notes-engine/`: `full.py`, `chain.py`, `auto.py`, `lnt.py`, `survey.py`,
  `survey2.py`, `quot.py`, `validate_quot.py`, `validate_Q.py`) with their outputs. The enumeration on the complement
  (4606,3070,2046) is on the quotient Z₇ × Z₄₇: no 2-invariant X̄ (0 of 4,240 candidates even without bounds).
  Re-run 2026-12-01: `validate.out`, `z329.out` byte-identical; the chains identical apart from timings.
  Rests on Lemma M(a) (paper, R114) and Python: computed, not in Lean.
- **E24** the (243,177,96) twins' building-set MILP (`experiments/E24/`): the right code is `scratch/twins/decomp.py`
  with `pmilp.py`, `safepiece.py`, `fmilp.py`, `grp.py`, `unk3.py` (not `scratch/r-twins`, which is R115's review of the
  121-sets, nor `scratch/twins-lean`, the Lean records). Original logs copied; re-runs in `rerun/`: Z₉² from scratch gives the same verdict (0 partitions; 6 unknown pieces instead of 9), the three Z₃² × Z₉ pieces infeasible with seeds 1 and 2; the 65-min Z₃² × Z₉ run not repeated.
  Label: non-exhaustive (HiGHS, floating point).
- **E25** N74 (27,17,8) on Z₃ × Z₉ (`experiments/E25/search.py`, new): 108 sets with the minus at 0 (5,311,735
  supports), controls Z₃³ 3,042 (O11 among them) and Z₂₇ 0. Recorded as a short Experiment, not as a note in R67:
  a Review is the refuter's report, and this is our computation used as evidence (it closes R67's point: no correction).
- `experiments/_experiments.md`: rows E23–E25.

## 10. frame.md

The Hagita–Schmidt open-credit point (§8 heading note and "Open credit points") marked closed by R117: (b), (c)(i) ours,
HS cited as cf. Also closed by R117: the NL note "Polhill, J. Combin. Des. 17 (2009) … still unread" (R117 read it; C12
known). FLSS's theorem number and C106's credit stay open.

## 11. completeness-a.md

"Corrections" section appended: N16721, N41357 not among the 52; 1,599 untracked, not 1,290; CycRows serve settled
cases.

## Not resolved

- I8's status (alive vs solved): C12 is `known`, not verified.
- Root README (main) still shows the 2026-11-07 numbers.
- The leftover PID 14996 process.
- `\noLossExists`: 441 at p2-baseline-3 vs 445 at p2-baseline-4 (C110's text says 441).
