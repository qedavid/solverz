# O4 refuter: handoff (kept current)

Started 2026-11-17 ~18:00. Brief: plan.md section O4; rules tried.md.
Compute (coordinator, 2026-11-18 05:08, latest): <= 4 busy threads in total (all processes and workers together), no
extra jobs beside a run; every process below-normal priority; 6 GB RAM (8 GB while > 16 GB free).

## State
- [x] T-A7 / P1: proof checked by hand (sound; both sides N and P for one D). code/cp.py (own rules: pair bound with
  involution parity, coset pigeonhole, zero pairs at involutions) kills exactly 65 open rows = transfer B's P1 65 (incl.
  T-A7's 55); 0 of 229 exists rows; 2644 table-none rows. T-A7b/c/q rows not covered by cp.py (orbit versions): to do in
  the Rust engine (N14942 rests on transfer A alone). Credit search: to do.
- [x] M2: SURVIVES. Proof checked by hand (char. argument + positivity + F F^- = n^2, the G-coefficient cancels); periodic
  classes: D periodic => k = lam (and my engine ran them anyway: all none). code/m2_known.py: 1,795 tests on the 749
  verified sets (3 with gcd > 1), 0 failures; units outside M' fail 1,043 of 1,182 times (teeth).
- [x] H2: SURVIVES. code/h2_check2.py: exhaustive inside G[2]: only z0=10 (280 C0 sets) and (2,(8,)) meet the summed
  identity; (2,(8,)) has 0 solutions; pattern A dies by the hand count outside G[2] (240 > 210), checked by hand.
- [x] S8: proof re-derived by hand (spike via Turyn + Fourier mod q + trace/AM-GM; line sums; inversion; block types:
  T=0 concurrent with |delta|<=1 by support count; T=+-1 all lines of sign -T, no three concurrent, m <= q by dual
  hyperoval; |T|>=2 impossible; fibre sums t +- delta_g by Parseval). code/s8_check.py (own list, own row selection):
  83 open rows without a set excluded = the 50 claimed + 33 decided none elsewhere (24 by ant/join, 9 by structure S1/S2);
  20 rows with a set all in the list; 20 table-none rows outside. s8_struct.py: 36 known sets under the hypotheses all
  block-shaped; 4 outside the hypotheses are not (teeth). s8_blocks.py: block types by brute force q=3,5 equal my list;
  q=3 all 681 functions with coefficients 0/3 decompose. Verdict: SURVIVES (credit: Turyn 1965 inversion; check Ma).
- [~] second engines:
  - eng/ (Rust orbsearch, own code): validated = brute force on 83 small parameter sets (exact solution counts);
    controls: 19 exists rows found (c9), N1216/N26075 (m2aff), Z_3^5 BvLS-type set (units). Runs: main_runs.tsv.
    Transfer B single-engine rows all `none` again: P2 x12, N13017, N29017, N14942 (T-A7c), N3488, N39946 (M2),
    N15130-4 (M2 affine, all classes incl. periodic), N15235/N15237 (P3) by a stronger reduction: one zero + mu = 0 mod 4
    => minus set is a (243,22,1,2) PDS, eigenvalues 4, -5 integral => union of rational classes ('units' orbits).
    Pending at 18:20: N20238 (m2), N15130 class 0, neg-mode (+-x only) rerun of N15235/N15237 (neg_runs.tsv).
  - code/specmilp.py (own 0/1 program, lists from 4-ant's exact engine copied to code/ext/xeng.py): 13 small controls
    right. Running: T-A5 rows (milp_ta5.tsv, cap 600), controls (milp_ctl.tsv), then structure S1-S3 (ids_struct.txt,
    252 rows) -> milp_struct.tsv. Restart: python milp_run.py <out> <cap> 3 <ids> (resumable).

## Log
- 17:52 start. ~18:00 T-A7/P1 recomputed; H2, S8, M2 checks done. 18:20 engines running (see State).
- 2026-11-17 ~18:15 paused by the user; resumed 2026-11-18 04:20 (~3 h left). Done before the pause: milp_ta5.tsv 4 rows
  (N3710, N3806, N3716, N17651 none). Restarted: N20238 m2, N15130 m2aff, neg runs, MILP (T-A5 rest, controls, structure).
- 04:50 results: T-A5 all 7 rows none by specmilp (milp_ta5.tsv; N3806 648 binaries, 22.5 s). N15130 class 0 none
  (2.2e9 nodes), N20238 none (489 s): every M2-alone row confirmed. extra_runs.tsv: transfer B's 97 confirming P2/M2
  rows all none (N20238 cut at 300 s there, none in main_runs2). Full MILP on structure rows cuts at 60 s (N1899,
  N2032, N2056): stopped; coordinate-quotient sieve (code/qmilp.py) too weak (all proper quotients feasible on N2032).
  Running: neg_runs (main_runs2.tsv, N15235/N15237 in transfer B's +-x formulation), listrows.py (structure's 16
  empty-list rows: exact lists + V-quotient MILP -> listrows.tsv), milp_struct_long.tsv (14 smallest structure rows,
  cap 1200 s, 2 workers), extra_runs2.tsv (N65125 m2aff, T-A7b rows N12763 N65702 N69390).
  Then: python code/collect.py -> checked.tsv; final report.
- 05:10 transfer C: all 13 none rows none again by specmilp (milp_tc.tsv). Transfer B: all 193 none rows rechecked
  none (collect.py). MILP positive controls at v = 64-128 (milp_ctl.tsv): sets found so far on N667, N3543, N3545.
  Stopped N15235 neg run (decided by the units reduction anyway); N15237 neg run continues to its cap (~05:18).

## Verdicts for the final report (draft)
- Complement positivity (T-A7 = P1, with P1', I2, involution parity): SURVIVES. Credit: not in Gordon 2022 (HTML read)
  nor He-Wu 2026 (HTML read); a web search found nothing in the weighing-matrix literature; z = 1 case = T1411.
- M2: SURVIVES. Credit: second multiplier theorem (Hall 1947, Menon 1960; group-ring form Arasu-Xiang 1995, JCD 3,
  257-268); application to G - D of an SDS not in Gordon 2022 / He-Wu.
- H2: SURVIVES (exhaustive inside G[2]; hand count outside).
- S8: SURVIVES (hand proof re-derived; independent list; 83 = 50 + 33 rows; structure on 36 known sets).
- Side: P3 one-zero rows: minus set is a PDS with lambda' - mu' = -1 (mu = 0 mod 4) -> AJMP 1994 (JCTA 67) classification:
  Paley or (243,22,1,2); with integral eigenvalues 4, -5 the set is rational: orbsearch 'units' decides N15235,
  N15237 (and N15236, N15239, already none by ant) in < 0.1 s. Useful for O2's one-zero rule.
- 04:45 NEW ROWS (still-open): N12765 (225,224,55,[15,15]), N15360 (244,243,74,[2,122]), N15361 (244,243,74,[244]):
  one zero, mu = 0 mod 4 => minus set N = -N is a PDS (225,56,13,14) / (244,54,11,12), lambda'-mu' = -1, eigenvalues
  6, -7 integral => N rational. AJMP 1994 (JCTA 67:116-125): abelian PDS with lambda-mu = -1 are Paley or (243,22,1,2)
  up to complement => none. Computation: orbsearch 'units' (new_rows.tsv): none (N15360/1 by orbit sizes, 0 nodes;
  N12765 251,185 nodes). These are the only k = v-1 rows in still-open.tsv. Tell O2 (one-zero rule).
- 04:50 full MILP on mixed structure rows: N2032/N2056 cut at 1,200 s (also with Galois normalisation tried): stopped.
  N65125 (only structure row with an M2 multiplier): class 0 cut at 1,200 s. T-A7b N12763/N65702/N69390 none.
  listrows.py stuck on N36332 (xeng at w = 364): stopped; list rows not rechecked (N18750 V-quotient cut).
  Units-mode controls: Paley SDS found on Z_5^2, Z_7^2, Z_11^2, Z_13^2 (units_ctl.tsv).
  Running: Galois MILP on the 23 rigid structure rows (milp_struct_rigid.tsv, cap 600, 5 workers) + N15237 neg run.
- 05:10 N15237 also none in transfer B's +-x formulation (2.3e10 nodes, 2,224 s). Rigid structure MILP: N5974 none,
  9 cut at 600 s; restarted with 4 workers (cap rule) for the other 13 (milp_struct_rigid.tsv, resumable).
  When it ends: python code/collect.py, then the final report (verdicts above).
- 05:46 FINAL. Rigid structure MILP (Galois-normalised, cap 600 s): none on N5974 and N27493, cut on 21 (N46342 finished: see milp_struct_rigid.tsv). checked.tsv written by code/collect.py: transfer A 68/74 none again (6 T-A7q not rerun, all none in
  join/ant/search); transfer B 193/193; transfer C 13/13; structure 64 none again (S8 50 + 9 S1/S2 via S8, N758 and 2 S3
  by cp.py, N5974 and N27493 by MILP), 21 cut, 218 not rechecked. No disagreement anywhere. Nothing of mine is running.
  The final report is the hand-back message.
