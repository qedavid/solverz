# E32 Lat5: an exact re-run of the search round's lattice closing on its `none` rows (brief 5, 2026-11-16)

**Tests.** Whether the search round's `none` verdicts (lattice closing of the mod-q branch tree, floating-point Gram–Schmidt; 715 rows) hold in exact arithmetic · **Uses.** C9, C10, C24 (Lean), C4 (Σ|c| ≤ k) · **Scope.** the round's 715 rows, as tasks `out/main_tasks.txt` (679 rows, 36 largest in main_B), `out/nosym_tasks.txt` (103 rows without the symmetry cut) · **Decides.** A row with status NONE has no SDS, given those reductions: P2's label E for the open cases whose only traced support it is (141 cases, audit 1a). Computed, not in Lean.
**Command.** From this folder: build `Lat5/` (`dotnet build -c Release -o bin`; `Program_v1.cs.txt` + `patch_c4.py` is the first binary, `Program.cs` after `patch_fast.py`, `patch_dbg.py`, `patch_k.py` the second, `bin2`, run with `LAT5_KFACTOR=8`); `python run5.py <out.tsv> <tasks> <procs> <est cap> <secs> [sym] [maxsol] [maxd]` (`gen5.py` builds the relations); controls `python bf5.py <out> 1 orbit|full`, `python orbit_ctl.py`; `python compare.py main_A.tsv main_B.tsv retry_A.tsv` → `checked.tsv` · **Commit.** code and outputs copied unchanged from the main folder's git-ignored `scratch/parallel/5-search/` (binaries left out), first committed here · **Date.** 2026-11-16/17 (runs); recorded 2026-12-01 (audit 1a).
**Inputs.** `instances.csv` of 2026-11-16 (keys of the 715 rows; all still the same keys).
**Validated.** Against brute force (`bf5.py`, every orbit vector or every vector): 394 + 40 cases EQUAL with both binaries (`out/bf_orbit*.tsv`, `out/bf_full*.tsv`; 194 of them with solutions), 0 DIFFER. Known sets: 87 of 107 `exists` rows FOUND (exact SDS), 5 CUT, 15 SKIP (field degree > 130), **0 NONE** (`out/ctl_exists.tsv`; second binary 59 FOUND, 3 CUT, 0 NONE). The round's congruence lattices equal this engine's on 103 of 103 items (`out/lateq.tsv`). The round's five sets are exact SDS (`check_sets.py`).
**Machine, Runtime.** Ryzen 7 3700X, .NET, 3–4 processes at below-normal priority · main_A about 45 min, main_B 1,500 s cap per row.
**Checked.** **No Review:** the agent stopped at a usage limit before its report; its notes are `handoff.md`. A refuter pass on this folder is the open step (audit 1a).

**Outcome.** `out/main_A.tsv` 678 NONE, 1 CUT (N884, NONE on retry with the second binary, `out/retry_A.tsv`); `out/main_B.tsv` 35 NONE, 1 CUT; `out/nosym.tsv` 103 of 103 NONE without the symmetry cut. No set found on any `none` row of the round. `out/checked.tsv`: 480 rows `agree`, 235 not run in compare (their rows are in main_A/main_B by id).
**Data.** `out/` (as listed), `handoff.md`.

## Method

Same mathematics as the search round (`gen5.py`, own code): an M-fixed translate (C9) as an orbit vector; for primes q | n the mod-q branches from C24 (characters on Galois rings with Newton-lifted roots of unity); in each branch, the integer lattice of vectors meeting the branch's congruences; the closing enumerates every lattice point in the box, with exact integer LDLᵀ (Bareiss, BigInteger) and integer fixed-point enumeration (one-sided rounding: it can only enumerate more), exact leaf tests (autocorrelation, C4). A row is NONE when every branch closes without a solution and nothing hit a cap; a cap gives CUT.

## Limits

- No Review; validation as above. The first binary lacked C4 at the leaf until the patch (`main_A_before_c4.tsv` in the source folder is not used); four mode-c rows (N10801, N13505, N61672, N61675) are NONE only with C4.
- Its NONE rests on C9, C10, C24 (Lean); not on Tan's Thm 3.4.
- Not every search-round row was re-run: the ones absent from `out/` keep the round's floating-point verdict (label N).
