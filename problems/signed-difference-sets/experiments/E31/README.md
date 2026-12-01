# E31 The transfer theorem's reach over the stored sets (2026-11-28)

**Tests.** Which table cases the transfer theorem (`Transfer.hasSDS_of_quotientEquiv`, `Transfer.hasSDS_of_flat`, Lean) reaches from the stored sets: for every stored object and subgroup N over which it is cross-constant, the groups H that host the extension or flat transfer · **Uses.** the transfer theorem (Lean, Transfer/Basic.lean); Littlewood–Richardson for "H has a subgroup N with quotient Q" · **Scope.** the 525 stored objects (`scan.py` up to v = 460 with all subgroups, `scan2.py` the big 2-groups at index ≤ 16, `scan_only.py` O107, O519–O523) · **Decides.** P2 §8's transfer counts (`existence.py`'s TRANSFER_REACH = 330, TRANSFER_EXPLAINS = 116) and "no open case is reached". Computed, not in Lean (the theorem is; the reach is not).
**Command.** Copied from the worktree's scratch/transfer (2026-11-28): `python scan.py 460`, `python scan2.py`, `python scan_only.py`, `python predict.py scan_460.json` (and the others) → `pred_*.json`; the counts: from the problem folder `python experiments/E31/f17_counts.py` (R111's recount, path changed to this folder) · **Commit.** this folder (code and outputs copied unchanged; `f17_counts.py`, `f17_indep.py` from scratch/r-a1) · **Date.** 2026-11-28 (scans); recount 2026-12-01.
**Inputs.** `objects/` (the stored sets), `instances.csv`.
**Validated.** `lr.py`'s subgroup test against brute force on every group of order 27, 32 and 64 (scratch notes); every stored object rechecked as an SDS before the scan; predictions hit no `none` case (a false prediction would contradict a Lean `none`). R111 re-derived the hits independently (`f17_indep.py`, own subgroup enumeration and cross-constancy test; `f17_indep_64.out`).
**Machine, Runtime.** Ryzen 7 3700X · scans minutes to an hour (scratch/transfer/progress.md); recount seconds.
**Checked.** [R111](../../reviews/R111.md) (FLAWED in wording only; it set the counts 330 and 116).

**Outcome.** (`f17_counts.out`) 410 cases reached, all `exists`, none `open` or `none`; 330 reached from a set stored for another group (80 only from their own set); of the 142 sets of the class "transfer through a quotient", 116 are reached from another group (97 of the 109 of index 2).
**Data.** `scan_*.json`, `scan2_16.json`, `scan_only_500.json`, `pred_*.json`, `f17_counts.out`, `f17_indep_64.out`.

## Limits

- The scans skip objects with too many subgroups beyond index 16 (`scan2.py`), and O33 (v = 4096, no table case).
- `existence.py` types the two constants in; it does not recompute them (B2: read them from `f17_counts.out` or keep the constants with a pointer here).
