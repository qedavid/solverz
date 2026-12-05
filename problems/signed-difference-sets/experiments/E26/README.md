# E26 The reach scan: every nonexistence test of Table reach on every settled case (2026-11-27)

**Tests.** For each criterion of P2's Table reach (its finite test as implemented by the row generators), which settled cases it excludes: its reach over the `none` cases, whether it reproduces the cases Lean settles with it, and that it excludes no case with a set · **Uses.** the criteria's claims (C5–C96; see `reach.tsv`, column claims) · **Scope.** `instances.csv` at `9c13ce0e` (2026-11-26): 66,460 `none` and 646 `exists` rows, 40 rule files · **Decides.** P2's reach counts (Table reach, App. D), the sieve's scan credits (`sieve.py`), and every "only this criterion" / "smallest such case" sentence of §3–§6 (checked in [E27](../E27/README.md)). A KILL is a computation, not a Lean proof. Computed, not in Lean.
**Command.** From `papers/P2/data/reach-scan/`: `python run.py <workers> <cap seconds> [rule ...]` (a rule `X.s<i>of<N>` runs shard i of N), then `python analyze.py` → `reach.tsv`; `python own.py <rule>` checks a rule on its own Lean rows · **Commit.** `e8e2b707` (code and `matrix/`, 2026-11-27); the deciders import `solver/*.py` at that commit (`registry.py`: `rules.py`, a copy of the coverage mirror; `newrules.py`: the newer criteria) · **Date.** 2026-11-27 (run); recorded 2026-12-01 (audit 1b).
**Inputs.** `instances.csv` (as above).
**Validated.** (1) No rule fires on any of the 646 `exists` rows it ran on. (2) Every rule reproduces its own Lean rows (`own.py`; column reproduces_own of `reach.tsv`: all of them, C5 and C13 together 6,071 of 6,071, C26 via the halved row 89 of 95 without and 94 of 95 with the orbit search). (3) For C91Q2, added 2026-12-01 for E27, see E27's validation.
**Machine, Runtime.** Ryzen 7 3700X, Python 3.11, below-normal priority, per-row cap · per rule in `reach.tsv` (1 s to 4,070 core-seconds; the stopped rules 1,907–5,369 s wall).
**Checked.** No Review. The paper's reach and only-it sentences rest on it; E27 re-ran the parts the examples need.

**Outcome.** Reach per criterion in `reach.tsv` (e.g. C8 1,902, C14 12,358, C7 13,098, C91 L0 4,279, C39 9,613, C46 7,238). Raw results per rule and case: `matrix/<rule>.tsv` (id, status, KILL / TIMEOUT / ERR, certificate excerpt), ended by `#done` when complete.
**Data.** `papers/P2/data/reach-scan/matrix/`, `reach.tsv`, `report.md` (the agent's report).

## Method

`run.py` evaluates `registry.FN[rule](v, k, λ, factors, key)` on every `none` and `exists` row in table order (by v), one process per rule or shard, and kills a row's evaluation after the cap (TIMEOUT, the row is skipped). A decider returns a certificate excerpt when its criterion excludes the row. The deciders are the row generators' own certificate functions (the same code that writes the Lean rows), imported, never run as scripts: so a KILL means "the generator would write a Lean certificate the kernel is expected to accept", and on the criteria's own rows the kernel did accept it.

## Limits

- **Stopped early (prefix only, table order by v):** rule T general form (C83, `RuleT`) on v ≤ 110 (64,250 `none` rows above it not run); rule T on Z_p × Z_pr (`RuleT79`) on v ≤ 291; Rule Q with signs (C91 L1/L2, `C91S`) on v ≤ 242 (53,068 above); C26 via the halved row with the orbit search (`C26halfOrb`) on v ≤ 485 (3,933 above). The `exists` rows above a prefix were not tested by that rule either (503 for RuleT, 130 RuleT79, 312 C91S, 5 C26halfOrb); E28 tests them.
- **Not scanned:** Rule Q's narrow, relax, bits and Q2 variants. Narrow, relax and bits cannot exclude a case C91S does not (narrow widths and the (a, t) projection only add reachable DP states; bits keeps the verdict), so only Q2 adds reach; E27 added it as `C91Q2` (`newrules.py`).
- **Undecided rows inside a prefix:** TIMEOUT 5 (C26halfOrb), 12 (C91S), 2 (C93), 8 (RuleT); node-capped (ERR, 2M nodes) 39 (RuleT), 38 (RuleT79).
- **Table drift:** 103 cases settled `none` after `9c13ce0e` (and the four Z110 sets, now `exists`) were never scanned; P2's counts use the scan's table (`sieve.py`'s `SCAN_TABLE`).
- Only the criteria with a finite decider are here (Table reach); the Lean rows of other criteria count for the sieve through `instances.csv`, not through this scan.

## Night item: completing the scan

Cost sample (`sample_cost.py 25`, `cost.out`; 25 random `none` cases per rule above its prefix, one process, 300 s and
2 GB per case):

| Rule | Cases left | Median s | Mean s | Timeouts | Over 2 GB | Peak | Hours at 1 process |
|---|---|---|---|---|---|---|---|
| RuleT | 64,250 | 0.0 | 0.0 | 0 | 0 | 16 MB | < 1 |
| C91S | 53,068 | 0.4 | 23.4 | 1 | 0 | 554 MB | 345 |
| C26halfOrb | 3,933 | 0.0 | 1.1 | 0 | 0 | 16 MB | 1 |
| C91Q2 | 66,563 | 0.1 | 14.7 | 0 | 1 | 1.7 GB (E27: about 5 GB on N785, N789, N839, N851) | 272 |

So: RuleT, RuleT79 and C26halfOrb complete in one short night (about 2 h, under 100 MB). C91S and Q2 in full need about
600 process-hours (a heavy tail: medians under a second): several nights even at 4 processes, and Q2 needs a per-case
RAM cap (4–6 GB, at most 2–3 Q2 processes on 32 GB). The useful restriction: C91S and Q2 only on the 15,140 `none` cases
that exactly one criterion excludes in the matrix (the only-it counts and the examples), with a 60 s cap per case:
about 15,140 × 2 × 5 s ≈ 40 process-hours, one night at 4 processes; cases over the cap are listed, not counted. Add
E28's `gaps` (about 1,000 runs on the `exists` cases) and E27's four Q2 cases.

## Completion run (night of 2026-12-01, still running at the last update)

**What.** The stopped rules and Q2 on the 15,140 `none` cases that exactly one criterion excludes in the matrix
(criteria grouped as in E27: C22/C22two, C72/C72two, C91L0/C91S/C91Q2, RuleT/RuleT79, C26half/C26halfOrb each one
criterion), to find which of them have a second criterion. Per case only the unknown rules of the *other* criteria
run (beyond the rule's prefix, or undecided there; Q2 everywhere), cheap rules first; a run is skipped once another
criterion kills the case. At most 23,703 cheap runs (RuleT 14,226, RuleT79 8,775, C26halfOrb 702), 9,571 C91S, 10,826 Q2.
**Command.** `python complete.py plan <queue dir>` (task files for `pool.py`), `python pool.py <queue dir>`,
`python complete.py summary` → `complete/summary.tsv` (per case), `complete/summary.out` (counts).
`pool.py`: persistent workers at below-normal priority; 60 s per run; RAM cap per rule (cheap 1 GB, C91S 2 GB, Q2 2 GB:
within 60 s Q2 stayed under 0.5 GB on E28's runs), a run over its cap killed (`RAM`/`TIMEOUT`: undecided); a run
starts only with its cap + 6 GB available (+ 4 GB from 13:31); at most 3 workers, at most 2 on Q2. Also used for
E27's and E28's night runs.
**Interim outcome (14:50, `complete/summary.out`).** 25,628 runs; KILLs: RuleT 2,769, C91S 1,759, Q2 20 (none on a
case with a set: E28's `gaps`). **4,548 of the 15,140 cases now have a second criterion**; 10,592 still have one
(6,472 of them with an undecided or not yet run rule). Only-it per criterion, matrix → now (upper bounds while runs
remain): C91 4,314 → 4,229, C20 3,943 → 2,790, C39 2,000 → 1,209, C59 1,189 → 663, C46 885 → 391, C8 499 → 316,
C26half 467 → 98, C69 410 → 384, C48 284 → 189, C7 199 → 153, C23 126 → 98; the full list in `summary.out`.
**Reach.** Unchanged in `reach.tsv` and `data/reach.tsv`: their reach and "Only it" count complete scans only
(`curate_reach.py`, `sieve.py`), and RuleT, RuleT79, C91S, C26halfOrb stay prefix scans (the completion runs them only on
the 15,140, and stops a case at its second criterion). `curate_reach.py`, `overview.py`, `census.py` re-run 2026-12-01:
no change. The completion's counts are the ones the examples and only-it sentences need (criteria of Table reach,
all deciders).

**Completion run, final (2026-12-01 16:29, pool ended).** 30,537 runs (K 5,298, no fire 18,769, skipped 5,296, TIMEOUT 701, ERR 437, RAM 36). Of the 15,140 single-criterion cases, 5,298 now have a second criterion (RuleT 3,138, C91S 1,864, Q2 296); 9,842 still have one, of which 5,178 with an undecided or missing run. Only-it per criterion before -> after: experiments/E26/complete/summary.out. The reach table (data/reach.tsv) still counts complete scans only; the only-it numbers here are upper bounds where runs stayed undecided.

**Closed (2026-12-03, the user's decision 14 of the audit list): stopped.** The completion run's pool ended on 2026-12-01; N839 and N851 under Q2 were not run. P2's table note marks the count as a lower bound.
