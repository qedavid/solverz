# E39 Integer counts on the plain contraction, on every open case

**Tests.** Whether integer counts on the contraction itself exclude a case open in the input: for every quotient H ≠ 1, G
of G (fibres c = v/|H|), is there a multiset of |H| integers in [−c, c], all in the residue class of Corollary
`thm:turyn` modulo M = ∏ p^j (p^(2j) ∣ n, p ∤ |H|, p self-conjugate modulo exp H; M = 1 if there is no such p), with sum
±s, square sum k + λ(c − 1), absolute sum ≤ k of the parity of k, and Σ m̄(x) ≥ k (eq. `eq:marked`)? None on some H:
KILL · **Uses.** C3, C4 (Result `lem:contraction`), C5, C13 (Corollary `thm:turyn` and its product form), C7 (the
marked counts) · **Scope.** the 3,296 cases with status `open` in the input · **Decides.** audit row 2.1 (1) of P2 (I22's
side test of 2026-11-10, then 0 of 3,428): the clause that on the contraction itself such counts exclude none of the
cases not settled here. A KILL refutes the clause (and is a lead: integer counts are a Lean-checked criterion,
`MarkedCountsInt`). Computed, not in Lean.
**Command.** From the problem folder, with `cargo build --release --bin x_counts --target-dir scratch/e39/target` (in
`solver/`): `python experiments/E39/e39.py validate <instances> scratch/e39/target/release/x_counts.exe scratch/e39`, then
the same with `run` · **Commit.** this folder; `solver/src/bin/x_counts.rs` (5fd8ea2e, unchanged) · **Date.** 2026-12-04.
**Inputs.** `instances.csv` at commit bb022e87 (the baseline's Solutions Z116–Z118 recorded; sha256 d7d9df63…de02f2), copied
to `scratch/e39/instances.snapshot.csv`. P2's generator checks that every case not settled at the paper's baseline was run.
**Validated.** (2026-12-04, before the run; `validate.tsv`) x_counts's own first pass: no KILL on the 651 cases with a
set. The known kills: 1,624 cases settled by the count criteria (`MarkedCountsRows` 236, `BoxRows` 1,387, N27692)
relabelled open in a copy of the input; the run was stopped after 969 of them, every one with v < 384 and some with
v = 384 (20:12; the rest exhaust their counts slowly, about 3 cases a minute). Of the 969: 899 KILL, among them N27692
and all 145 `MarkedCountsRows` cases reached; the 70 left open (all `BoxRows`) fail the same counts on H = G (`misses`,
separate code that passes all 651 cases with a set), the one quotient x_counts does not run. So the outcome below
speaks of the proper quotients of G.
**Machine, Runtime.** Ryzen 7 3700X, one process, 8 threads, below-normal priority, cap 3 h per run, < 100 MB; the run
20:12-20:44.
**Checked.** No Review.

**Outcome.** (2026-12-04; `counts.tsv`) x_counts's first pass again kills none of the 651 cases with a set. It then
ran on the open cases in the order of the table and was stopped at 20:44, when all 8 threads had been on cases with
v = 384 for 8 minutes ((384,344,280) and its group variants: the count search enumerates the multisets on a quotient
value by value, without memory, and does not end in useful time when c is large and the values crowd near s/|H|).
**1,999 of the 3,296 open cases ran, all 1,887 with v < 384 and 112 of the 136 with v = 384, and none is excluded** (0 KILL); 1,297
(v ≥ 384) were not reached. Of the 3,065 cases not settled at p2-baseline-5 (`papers/P2/data/census/open.tsv`) this
covers the 1,764 with v < 384 and 93 with v = 384. The clause of audit row 2.1 (1) therefore holds for the cases not
settled here with v < 384; I22's "0 of 3,428" of 2026-11-10 was likely the same kind of partial run (same binary).

## Limits

- Proper quotients only: on H = G the counts with the residue class are Corollary `thm:turyn` with Lemma `prop:box` on
  G itself, already part of the criteria that settle cases.
- Cases with v ≥ 384 were not decided; a search with memory (counts as a knapsack over value, sum and square sum)
  would reach them.
