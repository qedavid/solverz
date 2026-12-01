# E27 The examples' "only this criterion" and "smallest such case" claims, with the rules E26 left incomplete

**Tests.** The eight P2 examples that claim a case is excluded only by one criterion of Table reach, or is the smallest such case (ex:parity, ex:complement, ex:halving, ex:sylow, ex:cube, ex:ruleP, ex:ruleR, ex:inertia) · **Uses.** [E26](../E26/README.md)'s matrix · **Scope.** each example's case; for a smallest-claim the first 8 cases (by v) that only the criterion excludes in E26's matrix; for ex:inertia every case C56 excludes and the 103 cases settled after E26's table · **Decides.** Per example: exact, or false with the case that should replace it (P2 wording, step B2). Computed, not in Lean.
**Command.** From this folder: `python examples.py validate` (Q2's controls), `python examples.py run` (writes `tasks.tsv`, runs them in a fresh process, then `run.out`) · **Commit.** this folder; the Q2 decider `C91Q2` in `papers/P2/data/reach-scan/newrules.py` (2026-12-01) · **Date.** 2026-12-01.
**Inputs.** `instances.csv` (working tree, 70,543 rows), E26's `matrix/`, the scan's table `9c13ce0e` (git).
**Validated.** `C91Q2` (Rule Q2 over every cyclic subgroup of prime-power order, C9 or C73 multipliers, as C91S) kills 28 of the 28 cases Lean settles with Q2 (`RuleQ2Rows`) and none of the 526 `exists` cases with v ≤ 300 (4 timeouts at 600 s), `validate.out`. The other rules are E26's deciders, validated there.
**Machine, Runtime.** Ryzen 7 3700X, Python 3.11, below-normal priority; validation 4 workers (14 min); runs 4 workers, then (after the coordinator stopped a 20 GB run) 1 worker with a 4 GB cap per case and at least 8 GB kept free.
**Checked.** No Review.

**Outcome.** (`run.out`; per run `examples.tsv`)
- Exact: ex:complement (9,8,1) in Z₃²; ex:halving (72,48,12) in Z₇₂; ex:cube (81,20,1) in Z₃⁴; ex:inertia (all 58 cases C56 excludes have another criterion; it excludes none of the 103 newer cases).
- False: ex:parity, (11,9,4) is also excluded by Rule Q with signs (C91S); the smallest case only the parity bound excludes is (43,37,2) in Z₄₃ (N252). ex:ruleP, (35,15,1) is also excluded by C91S and rule T; N160, N264, N265, N840 are excluded by Q2; N789 excluded by Q2 too (night run); N785, N839, N851 Q2 undecided (over a 6.5 GB cap). ex:ruleR, (69,64,25) is also excluded by C91S.
- ex:sylow: as "smallest case part 1 (odd p) excludes" false, (90,85,4) in Z₃ × Z₃₀ is smaller; as "smallest case only part 1 excludes" (275,126,1) holds for every rule but rule T, whose search hits its 2M-node cap on all six v = 275 cases in Z₅ × Z₅₅; the first case decided by every rule is (297,249,6) in Z₃ × Z₉₉.
**Data.** `validate.tsv`, `validate.out`, `tasks.tsv`, `examples.tsv`, `run.out`.

## Method

A rule's verdict on a case comes from E26's matrix when the scan decided it there (KILL, or no line in a finished part); it is unknown when the case is newer than the scan's table, the rule timed out or hit its node cap, the case is beyond the rule's scanned prefix, or the rule was not scanned (C91Q2). Rules of one criterion count together (C22/C22two, C72/C72two, C91L0/C91S/C91Q2, RuleT/RuleT79, C26half/C26halfOrb). For each case of a claim the unknown rules of the other criteria (and of its own, if unknown) are run, one process per (case, rule), cap 600 s. A case another criterion already excludes needs no run. Rule Q's narrow, relax and bits variants are not run: they cannot exclude a case C91S does not (E26, Limits).

## Limits

- Node caps: rule T stays undecided on the v = 275 cases of ex:sylow (and N2295, N160 in the candidate lists).
- RAM: Q2 on N785, N789, N839, N851, night of 2026-12-01 (`night_q2.tsv`; `../E26/pool.py`, one at a time, 3,600 s and 6.5 GB cap, started only with ≥ 11 GB available): **N789 (65,49,23) killed by Q2** (C73 mode, p = 13, after 501 s, peak 4.4 GB), so it is not an only-rule-P case; N785 (65,36,10), N839 (68,21,4) and N851 (68,55,38) went over the 6.5 GB cap (after 454, 330 and 653 s): Q2 undecided there. ex:ruleP's replacement candidates are N785, N839, N851, only rule P among the decided rules, Q2 open.
- Only the criteria of Table reach with a decider; ex:ruleR's own rules R and W have no decider and are not counted.
