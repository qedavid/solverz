# H89 refuter notes (I25, mod-q split on quotients) — started 2026-11-19

## Status log
- started: reading sources
- 13:30 read I25, C3, C24, C5, x_modq_split.rs (Split, Dfs, lattice), contraction.rs Demand, kills.py, p17 notes.
- prep.py (this folder): kills.tsv (162) = H89.tsv rows; keys = WT instances.csv; all status open; every H is a quotient
  of G, |H| | v, q prime, q | n, gcd(q,|H|)=1, n+λv square: 0 problems. tasks.txt written. No q = 2 among kills.
- Engine reading so far: branch logic, unit reduction (min of orbit; units commute with negation), reverse echelon,
  DFS pivot residue, translation (|a0| max) + Σ=+s WLOG all sound. Lattice: L0 basis (free param vectors + q e_pivot)
  generates the full lattice; embedding W(ΣY−s); FP radius² S+0.5, w=sqrt(room)+1e-9 (float, not a certificate).
- Next: indep89.rs (own Rust, std only): classes via cyclic quotients × irreducible factors of Φ_m mod q
  (Cantor–Zassenhaus), all 2^P branches, own RREF/lattice/LLL/FP with slack, exact leaves.
- 13:25 indep89.rs compiled (rustc -O, std only, this folder): modes lattice | box | member. First 4 kills: NONE,
  P matches kills.tsv (3,7,7,7); N1052 8,448 nodes (all 128 branches).
- ctrl.py: 524 known sets in WT objects/ verified as SDS (FFT autocorrelation); 756 (set, H, q) contractions
  (componentwise quotients h <= 81, odd q | n, gcd(q,h)=1). member mode: 756 OK (self-inverse classes vanish, every
  pair has a vanishing class; 326 with P > 0, 161 with a pair where both vanish). Perturbed (y0 += 1): 756 BAD.
- RUNNING (started ~13:35, background): `indep89.exe lattice tasks.txt 2e9 > kills_lat.out` (timeout 3 h) and
  `indep89.exe lattice ctrl_tasks_u.txt 3e6 > ctrl_lat.out` (timeout 2 h; 736 unique control tasks, must never be NONE).
  Collect: grep -c NONE / FOUND / CUT in each .out.
- 13:40 first lattice run stopped after 11 rows (all NONE; kills_lat_a.out) because N3025 (box row) is slow in
  lattice mode. Box rows done in box mode (kills_box.out, all branches, no translation symmetry, own DFS):
  N3025 NONE (1.5e7 nodes), N20961 NONE (2.3e7), N44080 NONE (3.2e7), N44099 NONE (4.2e7). P agrees (2,1,0,0).
- First control run (ctrl_lat.out, all branches) useless (P up to 40, non-pinned: CUT); replaced by mode `ctrl`
  (indep89b.exe): enumerate only the branch the known contraction Y lies in; must FIND.
- RUNNING: `indep89.exe lattice tasks_lat_rest.txt 2e9 > kills_lat_b.out` (147 lattice rows, timeout 4 h);
  `indep89b.exe ctrl ctrl_y.txt 5e7 > ctrl_y.out` (756 controls, timeout 1.5 h).
- 14:10 FINDING (engine input validation): engine copy built in engine_copy/ (own workspace, target in this folder).
  On N2996 (120,51,2) in C120 — an exists row in fact (objects/O149.txt, verified SDS here; WT instances.csv still
  says open) — x_modq_split accepts broken tasks and prints NONE: [20] q=11 (11 ∤ n=49) lattice NONE; [2,10], [2,20]
  (not quotients of C120) NONE; [7] (7 ∤ 120) NONE. Valid tasks [40] q=7, [30] q=7: lattice FOUND. run_task checks
  only q ∤ |H| (assert) and n+λv square; never q | n, H quotient of G, |H| | v (broken_tasks.txt, broken_box.out,
  broken_lat.out). Not affecting the 162 kills: prep.py checked every kill (H, q) meets all preconditions.
- Side note: N2996 status `open` in WT instances.csv but O149 (SetRows.N2996.hasSDS) is a verified set.
- Kills lattice run: 20 rows NONE so far; N4111 (P=12, 4096 branches) 272 s. Literature: Tan arXiv 2608.18468 (CW
  only, λ=0; mod (1−ω) on C3 kernel); none of the 162 rows has λ = 0. Jedwab–Li 2211.11986 (expository).
- 14:25 checks: no killed row has a known set (objrows.py vs WT objects 524 and main objects 107; merge sets_all.tsv,
  conflicts.tsv: no kill row). No kill has q | v; gcd(v,n) > 1 only N20961 (4), N44080, N44099 (7); f = 1: 26.
  No kill row has λ = 0 (no CW rows).
- ctrl_sel.out (one-branch controls, cap 2e8): 4 FOUND, 8 CUT, 0 NONE (stopped; CUT-heavy). ctrl_y_first.out: 8 FOUND.
- RUNNING: kills (kills_lat_b.out, 20/147 done, P=12 h=45 rows ~5 min each, ETA ~16:00);
  `indep89c.exe cmp cmp_tasks.txt 1e8 > cmp.out` (294 control quotients h 4..30: every vector of every branch, lattice
  vs box, must be SAME). indep89c.exe = indep89.rs current (v1 kept as indep89_v1.rs = the binary indep89.exe).
- 14:45 engine outputs (scan.out, lat_all.out, val_lat.out): no task with both NONE and FOUND lines; pushfwd.py: 345
  FOUND (row, H') on killed rows, none with the killing H as a quotient of H' (a C3 vector pushes forward, so that
  would contradict a NONE): consistent.
- 15:00 cmp (lattice vs box, every vector of every branch) stopped after 16 tasks: 10 SAME (969 vectors), 4 CUT,
  2 SKIP (P > 10), 0 DIFF (cmp_part1.out).
- exact_fp.py (this folder): exact (Fraction) Fincke–Pohst on branches exported by `indep89d.exe export`; checks the
  reduced basis generates L exactly (each vector satisfies the system mod q, |det| = q^rank) and enumerates with R = S,
  no slack, bounds by exact comparisons. Test: N1052 (7,168 nodes), N3279 (2,016), N5028 (1,728): exact NONE.
- RUNNING: `indep89d.exe export ex_sample.txt ex_sample.exp` then `python exact_fp.py ex_sample.exp 3e6 >
  exact_sample.out` (108 rows: all 26 f=1 + lattice rows with engine nodes <= 6e4 and P <= 7; timeout 3 h).
- 15:10 HOW TO COLLECT (if resumed): kills verdicts = kills_lat_a.out (11) + kills_lat_b.out (147 lattice rows) +
  kills_box.out (4 box rows); every line must say NONE (grep -c NONE; any FOUND = refutation of that row, any CUT =
  row unconfirmed). Exact sample = exact_sample.out (108 rows, `exact NONE` expected). If kills_lat_b.out is short of
  147 lines after the process exits (timeout), rerun the missing ids: grep -v -F -w -f <(awk '{print $1}'
  kills_lat_b.out) tasks_lat_rest.txt > tasks_lat_rest2.txt; nice -n 10 ./indep89.exe lattice tasks_lat_rest2.txt 2e9.
  So far: 35/162 rows NONE (11 + 24 lattice) + 4 box rows NONE; exact NONE on the first sample rows.
- 15:35 exact_sample.out: 108/108 rows exact NONE (all 26 f=1 rows + 82 f>1 lattice rows).
- RUNNING: `sh exact_rest.sh` (remaining 50 lattice rows, one at a time, cap 1e6 exact nodes, 30 min per row,
  4 h total; output exact_rest.out: `exact NONE` / CUT / TIMEOUT per row).
- 16:30 kills: 158/162 NONE so far (kills_lat_a/b + kills_box), P equal to kills.tsv on every row, max Gram backward
  error 1.5e-15; N69204 (P=12) running, then N69221, N69222, N69385. summarize.py prints the tally.
- exact (exact_sample.out + exact_rest.out, done): 148 rows attempted, 139 exact NONE, 9 exact CUT at 3e6 nodes
  (N3867, N41438, N44169, N8402, N5072, N20786, N20787, N65587, N2896); P >= 10 rows not attempted exactly.
- RUNNING: `indep89c.exe cmp cmp_tasks2.txt 2e7 > cmp_part2.out` (rest of the 294 cmp controls, 1 h cap).
- 16:45 FINAL kills: 162/162 NONE in indep89 (158 lattice all branches, 4 box all branches); P equal to kills.tsv on
  all; max Gram backward error 1.5e-15. Exact (rational) NONE on 139 rows + the 4 box rows (integer DFS) = 143;
  float-only (mine): 19 rows = 9 exact CUT at 3e6 (N3867, N41438, N44169, N8402, N5072, N20786, N20787, N65587,
  N2896) + 10 P >= 10 not attempted (N4111, N12456, N12484, N12612, N14942, N14945, N45812, N45813, N45814, N69204).
  Of the 90 I25-only rows: 74 exact NONE, 2 box (N44080, N44099), 14 float only (N8402, N12456, N12484, N12612,
  N14945, N20786, N20787, N41438, N44169, N45812, N45813, N45814, N65587, N69204).
- 16:55 cmp stopped (cmp_part1.out + cmp_part2.out): see final tally in the report; 0 DIFF. No process of mine left
  running. Report delivered as the final reply.
