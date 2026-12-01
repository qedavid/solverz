# E30 No (64, 21, 8, 6) PDS in the six groups of the held (64, 22, 6) sets: R101's search, re-run with controls

**Tests.** Whether a regular (64, 21, 8, 6) partial difference set exists in C₂⁴×C₄, C₂³×C₈, C₂²×C₁₆, C₂×C₄×C₈, C₄³ or C₄×C₁₆, the groups of N670, N671, N673, N674, N676, N677 (O120–O125) · **Uses.** He–Wu 2026 Thm 5.3's hypothesis (a PDS with λ − μ = 2 gives an SDS); rationality: the eigenvalues 5, −3 are integers, so a PDS is a union of rational classes {tg} · **Scope.** the six groups · **Decides.** P2 §8's "an exhaustive computer search finds no (64,21,8,6) PDS in these groups; not checked in Lean": He–Wu's construction cannot give these six cases, so our sets are not a database lag of it. Computed, not in Lean.
**Command.** From this folder: `python run_all.py 1` (one job at a time, below-normal priority) runs: `pds_dfs.py <group>` (R101's exact branch and bound over class unions, character sums as Ramanujan sums), `bf.py <group> 21 8 6` (own: lists every class union of size 21 and counts differences directly, no characters), `pds_e4c4_split.py k r s` (R101's structural program for C₂⁴×C₄) and `subgroups8.py` (its control); outputs `out/<job>.out` · **Commit.** this folder; `pds_dfs.py`, `pds_e4c4_split.py`, `subgroups8.py`, `pds_milp.py` copied unchanged from `reviews/R101/` · **Date.** 2026-11-26 (R101's runs); re-run 2026-12-01.
**Inputs.** none.
**Validated.** Positive control C₈×C₈: `pds_dfs.py` 256 PDS and the independent `bf.py` 256 (= Malandro–Smith 2018, Table 2, n = 3); negative control C₆₄: 0 (no nontrivial PDS in cyclic groups). `pds_e4c4_split.py` on C₂⁴×C₄ at (64,7,6,0): 275 and at (64,14,6,2): 7,680, equal to `subgroups8.py`'s brute-force counts of order-8 subgroups and of pairs meeting trivially.
**Machine, Runtime.** Ryzen 7 3700X, one process, below-normal priority, under 30 MB · seconds per group; C₄³ `pds_dfs` 14 min (2026-12-01 05:10–05:24), `bf` on C₂×C₄×C₈ 33 min (2026-12-01 05:27–06:00).
**Checked.** [R101](../../reviews/R101.md) (the original runs; MILP agreeing).

**Outcome.** (`out/`) PDS count **0** in C₄×C₁₆ (`pds_dfs` 115 nodes; `bf` 3,091 unions), C₂²×C₁₆ (209 nodes; `bf` 12,363 unions), C₂×C₄×C₈ (114,387 nodes), C₂³×C₈ (210,671 nodes), C₂⁴×C₄ (`pds_e4c4_split`: 448 admissible B_E, 0 solutions): node and B_E counts equal to R101's. C₄³ (`out/dfs_4_4_4.out`, 2026-12-01): **0**, 56,202,132 nodes, equal to R101's. `bf` on C₂×C₄×C₈ (`out/bf_2_4_8.out`, 2026-12-01): 27 classes, 2,452,011 unions of size 21, **0** PDS, so C₂×C₄×C₈ is decided by two programs. Every job of `run_all.py` is now done.
**Data.** `out/*.out`.

## Limits

- Not in Lean. The reduction to class unions needs integral eigenvalues (here 5, −3), standard.
- C₂⁴×C₄ rests on the structural program alone (the generic DFS is too slow there) plus R101's MILP (HiGHS, floating point).
