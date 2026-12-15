# E28 The nonexistence tests on the cases with a set that E26 did not test

**Tests.** That no test of Table reach excludes a case with a set, on the cases E26 never tested: the four Z110 sets (N14598, N14599, N14600, N14602; `open` when E26 ran) and, as a night item, the `exists` cases beyond the prefixes of E26's stopped rules · **Uses.** E26's deciders (42 with `C91Q2`) · **Scope.** `z110`: 4 cases × 42 rules; `gaps`: RuleT on 503, RuleT79 on 130, C91S on 312, C26halfOrb on 5 `exists` cases, Q2 on the `exists` cases with v > 300 (those up to 300 are in E27's validation) · **Decides.** P2 §9.2's "rules out none of the \tableExists{} cases that have a set": a KILL would be a wrong test (each set is Lean-checked). Computed, not in Lean.
**Command.** From this folder: `python battery.py z110`; `python battery.py gaps` (one worker), or as run at night: `python battery.py gaps-pool <queue dir>` (a task file for `../E26/pool.py`), then `python battery.py gaps-summary` · **Commit.** this folder (uses `../E27/examples.py`'s executor) · **Date.** 2026-12-01.
**Inputs.** `instances.csv` (working tree).
**Validated.** The deciders are E26's (validated there) and E27's Q2 (validated there). The four sets are Lean-checked (`Answer.N14598.hasSDS` etc., Z110), so a fire would be a bug.
**Machine, Runtime.** Ryzen 7 3700X, below-normal priority · `z110`: one worker, 300 s and 4 GB per (case, rule), about 8 min; `gaps`: `../E26/pool.py`, one worker, 60 s and 2–4 GB per run, a run started only with its cap + 6 GB available, 05:15–about 07:20.
**Checked.** No Review.

**Outcome.** `z110`: 168 (case, rule) runs, **0 KILL, 0 undecided** (`z110.out`, `z110.tsv`). So every test of Table reach (and Q2) leaves the four Z110 sets alone; with E26's 646, all 650 `exists` cases are untouched by the tests where they were run. `gaps` (night of 2026-12-01, `gaps.out`, `gaps.tsv`): 1,066 runs (RuleT 499, RuleT79 130, C91S 308, C26halfOrb 5, Q2 124 on the `exists` cases with v > 300), **0 KILL**; 10 undecided: Q2 timed out at 60 s on N24490, N35840, N36846, N62263, N70459, C91S on N35840, N36846, N70459, rule T hit its node cap on N44181, N5644. So no test of Table reach rules out any of the 650 cases with a set, except that these 10 (case, rule) pairs and Q2 on E27's four timeouts (N4642, N9959, N11602, N22837, 600 s) are undecided.
**Data.** `z110.tsv`, `z110.out`.

## Limits

- The stopped rules of E26 were run on `exists` cases only within their prefixes (RuleT v ≤ 110, RuleT79 v ≤ 291, C91S v ≤ 242, C26halfOrb v ≤ 485); `gaps` ran them on the rest. Undecided (no verdict, not a fire): the 10 pairs above and E27's 4 Q2 timeouts.
