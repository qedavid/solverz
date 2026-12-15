# H94 refuter notes (2026-11-19): F3 fibre rules B, M1, Z2 + block structure for any U
Target: scratch/ideator/2026-11-17-deeper/F3-classify/ (fibre-rules.md, report.md), 16 rows rows/H94.tsv.
Scripts here in scratch/parallel/round2/H94/. Status log below, newest last.

## Check 1 (math), hand re-derivation — draft SURVIVES (details in report)
- Block structure: re-derived independently (Turyn m | chi(D); inversion over V with gcd(m,|V|)=1; Galois trace + AM-GM
  => one nonzero coeff, root of unity; chi=1: B=(A-tau0 V)/m, BB^(-1)=1+cV => sum_c (b_c-b_{c+g})^2=2 => one level
  differs by +-1; |V|=2,3 checked separately). Uses only: rigid, gcd(m,|V|)=1, V != 1. Shape of U unused. OK.
- Rule B: p g(0) - t_c/p^a = sum_{chi in B\1} beta_c(chi); Tr Z[zeta_{p^j}] in pZ for j>=2, Tr(a) = -a mod pi for j=1.
  Needs only p self-conj mod exp V (not full rigidity) for the congruence; the "owns a point" form needs order-p chars good.
- M1: triangle equality => supp in coset of K=cap ker(S_c), S_c u {1} = K^perp, x = (m/|K|)1_K. EDGE CASE: m=2,|K|=1
  gives x = 2*delta (no repeated difference) => "needs mu >= m" false for m=2; irrelevant for m=8 rows.
- Rows by hand: N38249 counts (N1,N2,N3): N3>=14 from k3>=10; (6,11,14),(11,6,14),(6,6,19) only; 6-point blocking
  set = line. OK. N45732/N45747: t/9=(1,1,1,1,2)/(2,2,2,2,1), B=Z3xZ9 in dual, 4 points, 5 fibres: OK.
  (384,372,308): s=344,t=(112,112,120),mu=4, special fibre mass 8: OK.
  (486,481,400): z_A in {0,2,4}: z_A=0 => S_A empty vs 104; z_A=2 => N0=80 (pair diff must have order 3) vs 144;
  z_A=4 => z_B=1, N0=0 vs 92. OK for every U of order 243.
  (216,165,84),(270,189,108): plain kc in {18,24} (parity), kc=24 => z=3, N0=22 not in {6,18} (hand); all plain 18
  => special must be 39 resp. 27 (z=0 excluded: N0 18 vs 26). OK.
- fibre-rules.md slip: "fibre B ... needs N0 = 86, 92, 98" should be 104, 98, 92 (z_B = 5, 3, 1). Cosmetic.
## Runs (2026-11-19 ~19:40)
- core.py: my own Row/M1/B-pigeonhole/Z2 (exact F_2[x]/Phi_d per char order). A(U,z) agrees with F3 table for Z3^3 z<=4,
  and for all 6 groups of order 243 at z<=2 ({242},{0},{80}).
- run_rows.py rows -> rows_out.txt (16 rows; Z2 computes A(243,z<=4), slow); run_rows.py control [cap] -> table controls.
- setctl.py broken -> setctl_out.txt (known sets in worktree objects/, block structure, B congruence, M1 premise, Z2 types;
  one-entry-changed broken inputs). timeout 3000 s.
## Results (19:55)
- rows_out.txt: my independent engine (core.py) kills 15/16 rows with the rule F3 names: B pigeonhole N45732, N45747;
  M1 the five 384 rows; Z2 the 8 rows (same allowed size lists as F3's z2_open.txt, plain list longer since my cap
  computes A(243,4)/(243,3)-complements). Params m, s, U, V, tau match. Worktree: N41269, N41273, N67179, N67182 already
  none by C46; the other 12 open.
- b38249.py: PG(2,5): no blocking set <= 5 points, the 31 six-point blocking sets are exactly the lines; Parseval counts
  (14,6,11),(14,11,6),(19,6,6) only -> every case has a 6-point fibre -> N38249 none. SURVIVES.
- Table consistency: other groups of the same parameters are none (Ma/C34/C36/C46/C48) or open; no exists row.
  N41274 [2,8,24] (open in worktree; merge says S3) is also an M1 kill not in H94; N45734/N45749 [9,45] are B-pigeonhole
  kills (rank-2 Omega_1, 4 points) that F3 credits to the MILP instead.
- 20:05 BUG in my own core.py/setctl.py (fixed): character levels used d//q (wrong when q > d); first setctl run
  (setctl_out_buggyZ2.txt) showed Z2fail only on groups with a Z9 factor; all B checks ok there. Fixed tables now agree
  with F3's z2_table for (3,3,9) z<=3 and the 243-groups z<=3. Rerun: setctl_out.txt, rows_out2.txt, a4_out.txt (A(243,4)).
- f3probe.py (F3 engines imported read-only): fibre.decide kills (405,88,7)/(405,97,16) on [9,45] too (rule B), cut on
  [3,3,3,15]; na on non-rigid (216,165,84) [3,3,24], [3,72]; z2 'na' when exp U > 63. As expected.
- Literature: Turyn 1965 PJM 15:319-346 (abstract page opened; the self-conjugacy/Fourier-inversion counting method);
  Ma's lemma (cyclic Sylow; via arXiv 1903.07334 Result 2.4 statement, citing Pott LNM 1601 Lemma 1.5.1) - the cyclic-B
  case of rule B is in its spirit; Arasu-Ma 2001 JACO 14:91-101 found, full text password-protected (not read).
  No source found stating rule B (general B), M1 or Z2. He-Wu 2608.22936 is the latest SDS paper found.
- setctl_out.txt (fixed code) DONE: 136 known sets (worktree objects/, v <= 520) under H: fibre sums pattern 136/136,
  spikes on all 8690 chars, rule B congruence 107633 (B, fibre) checks over 34407 subgroups, 0 failures; 16 fibres of
  mass m: all cosets with mu >= m; Z2 types exact on 82 sets (21016 checks), 0 failures; 136/136 broken inputs
  (one entry changed) fail both the SDS check and the block structure. (1 set with v > 520 skipped; 387 not under H.)
- control_out.txt DONE (my M1/B-pigeonhole/Z2, all table rows v <= 520 under H): exists 69 rows, 0 kills by any rule.
  none rows re-proved: B 1063, M1 203, Z2 412. Open rows killed: 35 (rule, row) pairs; beyond the 16: N373, N1042,
  N1054, N2069, N2450, N2451, N5292, N8538, N11547, N11549, N15522, N19378, N41274, N42920, N42922, N42923, N45734,
  N45749, N46342, N46344 - every one is `none` in merge decided.tsv by another engine (ANT A1-A3, structure S1-S3,
  F3 MILP): no conflict, and an independent agreement.
- m2edge.py: no table row hits the M1 m = 2 edge (mass 2 = m, mu < 2). The flaw is only in the general statement.
- a4_out.txt: A(243,4) = {26,62,134} for (3,3,3,3,3), (3,3,3,9) = F3's table (rest running).
- Write-up gaps (not errors): Z2 worked rows omit the count step (plain kc in {18,24}; k forces some 24); N19345 also
  needs special kc = 27 excluded (N0 18 vs A(U,0) = {26}); the engine does both.
- applic.py: of the 69 exists rows under H (v <= 520), B applies to 69, Z2 to 34, M1's premise (a fibre of mass m) to 9;
  none killed. a4_out.txt: A(243,4) = F3's table on all 5 non-cyclic-U groups of order 243 ((9,27): {26,134}).
## Verdicts (final): Check 1 SURVIVES (minor flaws: M1 m=2 edge; M0 wording; worked-row slips). Check 2 SURVIVES.
## Check 3 SURVIVES. Check 4 SURVIVES 16/16. Check 5 SURVIVES (S8 step re-derived; M1 coset proved; Z2 table entries used
## re-computed). Check 6 UNCLEAR-credit: no source found for B (general), M1, Z2; Ma's lemma/Ma-Schmidt exponent bound
## family for cyclic B; Turyn 1965 for the self-conjugacy step. Overall SURVIVES. Nothing left running of mine.
- a4.py stopped by me at (3,81) (not needed: [3,162] is none by C21).
