# E28 The nonexistence tests on the cases with a set that E26 did not test

**Tests.** That no test of Table reach excludes a case with a set, on the cases E26 never tested: the four Z110 sets (N14598, N14599, N14600, N14602; `open` when E26 ran) and, as a night item, the `exists` cases beyond the prefixes of E26's stopped rules · **Uses.** E26's deciders (42 with `C91Q2`) · **Scope.** `z110`: 4 cases × 42 rules; `gaps`: RuleT on 503, RuleT79 on 130, C91S on 312, C26halfOrb on 5 `exists` cases, Q2 on the `exists` cases with v > 300 (those up to 300 are in E27's validation) · **Decides.** P2 §9.2's "rules out none of the \tableExists{} cases that have a set": a KILL would be a wrong test (each set is Lean-checked). Computed, not in Lean.
**Command.** From this folder: `python battery.py z110`; `python battery.py gaps` (night) · **Commit.** this folder (uses `../E27/examples.py`'s executor) · **Date.** 2026-12-01.
**Inputs.** `instances.csv` (working tree).
**Validated.** The deciders are E26's (validated there) and E27's Q2 (validated there). The four sets are Lean-checked (`Answer.N14598.hasSDS` etc., Z110), so a fire would be a bug.
**Machine, Runtime.** Ryzen 7 3700X, one worker, below-normal priority, 300 s and 4 GB per (case, rule) · `z110` about 8 min.
**Checked.** No Review.

**Outcome.** `z110`: 168 (case, rule) runs, **0 KILL, 0 undecided** (`z110.out`, `z110.tsv`). So every test of Table reach (and Q2) leaves the four Z110 sets alone; with E26's 646, all 650 `exists` cases are untouched by the tests where they were run. `gaps`: not run (night item, below).
**Data.** `z110.tsv`, `z110.out`.

## Limits

- The stopped rules of E26 were run on `exists` cases only within their prefixes (RuleT v ≤ 110, RuleT79 v ≤ 291, C91S v ≤ 242, C26halfOrb v ≤ 485). "None of the 650" is complete for every other rule; for these four it holds on the cases they reached. `gaps` closes this: about 1,000 runs at one worker, mostly seconds each (RuleT up to its node cap, about 12 s at v = 275); night item.
