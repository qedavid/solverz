# E35 Johnson's Theorem A: orbit exhaust on the 15 open cases where it gives multipliers beyond ours

**Tests.** Whether the extra multipliers that Johnson's Theorem A ([R120](../../reviews/R120.md), clauses (a)/(b), with the translate step) gives on the 15 open cases of `\theoremACases` (`papers/P2/data/census/lists.tsv`) settle any of them: for each case the fixing group F, then every SDS that is a union of F-orbits (orbit exhaust) · **Uses.** C1, C2; Theorem A (informal, R120 SURVIVES, not in Lean) · **Scope.** N9542, N19291, N26013, N26014, N31416, N31660, N31661, N31670, N31671, N33765, N33766, N33768, N39199, N39200, N39376 · **Decides.** WP2.4: the §6 remark (whether Theorem A's extra multipliers decide open cases) and whether a Lean version of Theorem A pays off. `none` = no SDS, given Theorem A; cut = candidates remain. Computed, not in Lean.
**Command.** From this folder: `python theorem_a.py ../../instances.csv @ids15.txt > open15_groups.txt` (ids comma-separated work too; `exists` for the validation rows), then from the worktree root `cargo build --release -p signed-difference-sets --bin x_group_orbit_exhaust` and `target/release/x_group_orbit_exhaust.exe <groups> <out> 2 <cap>` (resumable). Cross-check: `python to_exh.py <groups> <ids> > exh_in.txt`, R89's `reviews/R89/exh.rs` (`rustc -O`), `exh.exe 2000000000 1000 < exh_in.txt` · **Commit.** this folder; `solver/src/bin/x_group_orbit_exhaust.rs` (new, uses `orbits.rs`'s exhaust unchanged); `reviews/R120/thm.py` · **Date.** 2026-12-01.
**Inputs.** `instances.csv`; `ids15.txt` (= the 15 `theoremA` rows of `lists.tsv`).
**Validated.** `theorem_a.py`: the units t ≠ 1 where (a) M_t > β or (b) k = v and lcm(4, M_t) > β fire (M_t, goodness from R120's `thm.py`); H = ⟨those units⟩; F = H if gcd(|P|, |N|, v) = 1 or H's image mod the 2-part of e is cyclic, else {t ∈ H : t ≡ 1 mod 4}. Its unit sets agree with R120's table (e.g. N31416: 23 units, from 2, 4, 5, 8, 16, 25; N31660: 7, 49); adding clause (c) and R1/R2 (`all`) changes nothing on the 15. The binary checks orbits by hand (⟨2⟩ on Z₇; (Z/8)^* on Z₂ × Z₈: 8 orbits), finds E10's known sets under their C9 groups and kills (79, 40, 2) under the squares, at every start. All 117 `exists` rows with F ≠ 1 (`exists_groups.txt`, `exists_out.txt`): 96 found, 21 cut (cap 10⁸ for the 100 with fewest orbits, 10⁷ for the last 17), **0 none**; 3 of them have gcd(v, n) > 1 (N1216, N3408 found; N26075 cut). Every found set is rechecked by `is_sds`. Independent engine (R89's `exh.rs`: X = G − D model, own orbit BFS, size-descending order, every solution rechecked on G; `exh_out.txt`): controls N1216 16 sets, N3408 24 sets (R89's counts).
**Machine, Runtime.** Ryzen 7 3700X, one process with 2 threads, below-normal priority, under 100 MB · the four `none` rows in ≤ 25 s each; the cut rows 95–825 s each at their cap.
**Checked.** No Review.

**Outcome.** (`open15_out.txt`; |F| and orbits per row in `open15_groups.txt`.)

| case | key | \|F\| | orbits | result |
|---|---|---|---|---|
| N31416 | SDS(341,21,1,[341]) | 150 | 6 | **none** (by hand: orbit sizes 1, 10, 15, 15, 150, 150; \|N\| = 1 forces N = {0}, and no union of the others has size \|P\| = 20) |
| N9542 | SDS(198,150,50,[3,66]) | 10 | 30 | **none** (926,969 nodes; `exh.rs` 0 sets, 1,746,207 nodes) |
| N33768 | SDS(352,40,4,[2,4,44]) | 10 | 60 | **none** (1,203,607 nodes; `exh.rs` 0 sets, 233,517,003 nodes) |
| N33766 | SDS(352,40,4,[2,2,2,44]) | 10 | 72 | **none** (33,120,255 nodes) |
| N26014 | SDS(312,243,162,[2,156]) | 12 | 60 | cut at 5·10⁸ |
| N39200, N26013, N19291, N39199, N39376, N33765 | | 4–6 | 72–96 | cut at 10⁸ |
| N31660, N31661, N31670, N31671 | | 3 | 118–126 | cut at 10⁸ |

So Theorem A's extra multipliers kill 4 of the 15 (given Theorem A); 11 keep candidates. Without them (our own multipliers on G, R120's `ours`): N31416, N33766, N33768 have no multiplier at all (F = 1), and N9542 has 4 units, where R89's RM group ran 40 min without finishing. `exh.rs` on N31416: 0 sets, 1 node; on N33768 0 sets (233,517,003 nodes, 706 s, done); on N33766 it did not finish within 1 h (its size-descending order is slower there): not cross-checked.
**Data.** `open15_groups.txt`, `open15_out.txt`, `exists_groups.txt`, `exists_out.txt`, `exh_in.txt`, `exh_out.txt`.

## Limits

- Theorem A is Johnson's, with an informal proof (v1.1, 2026-11-29); R120 checked it (SURVIVES) but it is not in Lean, so these kills are not verified. A Lean proof needs clause (a) on G (with β) and the translate step for non-cyclic F, plus a kernel check of each orbit search.
- The independent engine confirms N9542, N31416 and N33768; N33766 rests on one engine.
- The cut rows were not run to completion; a larger cap is unlikely to finish the 80–126-orbit rows.
