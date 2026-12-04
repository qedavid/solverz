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
**Validated.** Pending (stated before the run): x_counts kills no case with a set (its own first pass over the 651
`exists` cases), and it kills every case settled by the count criteria (Lean modules `MarkedCountsRows`, `BoxRows`, and
N27692, the integer-count example after Proposition `prop:marked`), relabelled open in a copy of the input.
**Machine, Runtime.** Ryzen 7 3700X, one process, 8 threads, below-normal priority, cap 3 h per run, < 100 MB.
**Checked.** No Review.

**Outcome.** Pending.
