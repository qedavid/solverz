# Handoff: brief 5 (independent lattice engine for the search round)
Started 2026-11-16 17:49 (machine clock). Time box ~4 h (to ~21:50).

## Files (all in this folder)
- `gen5.py` own generator (Galois ring, Newton-lifted roots of unity; modes orbit = a/b/c, full = d; `c24_only`).
- `Lat5/Program.cs` own engine (C#, `dotnet build -c Release -o bin` in Lat5/): exact integer lattice steps, Bareiss
  LDL^T in BigInteger, integer fixed-point enumeration (one-sided rounding), exact leaf tests, asserts.
- `run5.py <out.tsv> <tasks> <procs> <est_cap> <secs> [sym] [maxsol] [maxd]` driver; `bf5.py` brute-force control.
- `audit/` the search round's own sources rebuilt with `-C overflow-checks=on` (`run_chk.py` -> `chk.tsv`).
- `n2996/` the set N2996: all M-fixed solutions (`all_sols.txt`), the C24-only tree.

## Done
- Controls: `ctl_exists.tsv` (107 rows with a known set: 87 FOUND exact, 15 SKIP (field degree > 130), 5 CUT at 60 s,
  0 NONE); `bf_orbit.tsv` (394 EQUAL to brute force, 194 of them with solutions, 0 DIFFER; 688 DEAD not compared).
- N2996: exact SDS (own check); my engine lists 48 M-fixed sets, all one affine orbit (960 sets, stabiliser = M).
  The round's "1,422 M-fixed sets" counts with multiplicity (v1 prints duplicates: 20 SOL lines, 6 distinct).

## Running (started 18:10)
- `python run5.py main_A.tsv main_A.txt 3 2000 900 1 20` (679 rows, their run <= 60 s), log main_A.log.
- `python bf5.py bf_full.tsv 1 full` (mode d against brute force, v <= 13).
- `audit/run_chk.py chk.tsv 2 120` (all 715 rows through the round's own engines with overflow checks).
## Next
- `main_B.txt` (36 largest rows) with 4-5 procs after A; rows SKIP/CUT in A again with maxd 400 / longer cap.
- Compare (checked.tsv), boxpts comparison on single-lattice rows, report.md.

## State 18:20
- Engine patched 18:14: leaf test now includes C4 (sum |c| <= k); file header carries k. Without it 4 mode-c rows
  (N10801, N13505, N61672, N61675) have integer vectors with the right autocorrelation; with it NONE (agree).
- main_A restarted with maxd 400 (`python run5.py main_A.tsv main_A.txt 4 2000 900 1 20 400`); 524 of 679 NONE, 0 else.
- `python compare.py main_A.tsv main_B.tsv ...` writes checked.tsv and prints the strata.
- report.md started (what was built, controls). To add: N2996 section, audit of congruences, findings, verdict.
- WebSearch hit a usage limit: the literature check for (120, 51, 2) was not done.

## State 18:41 (resumed after a usage-limit stop at ~18:30)
- report.md: the harness refuses it ("subagents return findings as text"). The full report goes in the final message;
  running findings are kept here.
- main_A: 661 of 679 done, 660 NONE, 1 CUT. Audit (overflow-checked rebuild): 597 of 715, no panic, 576 NONE, 21 CUT (120 s cap).
- lateq.tsv (lateq.py: are the round's congruence lattices equal to mine, item by item?): 103 of 103 SAME.
- check_sets.py: the round's five sets are exact SDSs. n2996/: 48 M-fixed sets = one affine orbit; their v3 engine lists
  the same 48 (729 lattices, 192 box points in both engines). n2996/structure.py, rank.py: no RDS/trace/product shape.
- Findings so far: (1) "1,422 M-fixed sets" is a count with multiplicity (v1 does not dedupe), the number is 48;
  (2) four mode-c rows are `none` only through C4 (sum|c| <= k), which the report's Lean list omits;
  (3) i64 growth in add_relation is unchecked in the release build (no overflow seen in the checked rebuild so far).
- Next: main_B (36 largest rows) after A; nosym_tasks.txt (103 rows, sym=0); orbit_ctl.py; literature for (120,51,2);
  compare.py -> checked.tsv; final message = full report.
- 18:50 N2996 credit: Gordon's sds.json (GitHub commit 0363d5b, 2026-11-12) has SDS(120,51,2,[120]) = Yes, "Gordon 2026
  character/multiplier search". n2996/gordon.py: his set is exact and equals N2996 under x -> 17x (also 71, 113, 119).
  He-Chen-Ge (arXiv:2306.05631), He-Wu, Gordon 2022: no construction with these parameters.

## State 18:55
- main_A done: 679 rows, 678 NONE, N884 (mode d) CUT at 900 s with K = n + 1.
- Engine v2 in Lat5/bin2 (patch_fast.py, patch_dbg.py, patch_k.py; v1 source kept as Lat5/Program_v1.cs.txt): lazy centre
  sums (LAT5_VERIFY=1 compares with the direct sums), LLL repeated until no swap, sum-penalty weight K = n*LAT5_KFACTOR+1.
  Use: export LAT5=<path to Lat5/bin2/Lat5.exe>; export LAT5_KFACTOR=8. N884 then NONE in 9.5 s (16 lattices, 1.1e8 nodes).
- Running: main_B (36 largest rows, 3 procs, cap 1500 s) -> main_B.tsv; a chain on 1 proc: bf_orbit_v2.tsv, bf_full_v2.tsv,
  retry_A.tsv (N884), ctl_exists_v2.tsv, nosym.tsv (103 rows, sym=0); audit/chk.tsv still going (2 procs).
- Then: orbit_ctl.py; `python compare.py main_A.tsv main_B.tsv retry_A.tsv` -> checked.tsv; final message = full report.

## State 19:05
- Audit pass 1 done: 715 rows, 691 NONE, 24 CUT at 120 s, no overflow panic. chk2.tsv = the 24 cut rows at 700 s (running, 2 procs).
- bf_orbit_v2 (394 EQUAL), bf_full_v2 (40 EQUAL), retry_A (N884 NONE) done with engine v2; main_B 12 of 36 NONE.
- NEW, the sharpest test: audit/replay.py (patch_replay.py: Lat5/bin3 with LAT5_REPLAY; audit/oslat3f_trace.rs = their
  engine + a counter). Same file, same tree, per closed node: lattice points their float enumeration reached vs my exact
  count. Test: 5 rows EQUAL (N51489: 1,934 nodes, 597,606 points). To run on audit/replay_tasks.txt:
  `python audit/replay.py audit/replay.tsv audit/replay_tasks.txt <procs> 150 1` (start when the 1-proc chain ends).
- 19:07 nosym.tsv: 103 of 103 NONE without the symmetry cut. ctl_exists_v2 stopped at 62 rows (59 FOUND, 3 CUT, 0 NONE). replay.tsv started (1 proc).
