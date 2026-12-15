# H91 refuter notes (MF partial multiplier theorem on quotients), started 2026-11-19
Status log (append-only). Scripts in this folder.

## Read so far
- brief.md, F2 multiplier.md, report.md, index.md
- Read qscan.py, qscan2.py, qpost.py, common.py, Statement.lean (IsSDS: D D^(-1) = (k-lam) + lam G, lam in Z).
## Check 1 (math) first pass: all steps re-derived, no gap found yet
- integrality: sigma_t fixes primes over p|n1 iff t in <p> mod exp H; gcd(|H|,n1)=1 for Fourier inversion. OK.
- S S^(-1)=m^2 (|sigma_t z|^2 = sigma_t|z|^2 in abelian field), chi0(S)=m. OK.
- lower bound: n1 S = X_H^(t) X_H^(-1) - mu|K|H with X = G - D >= 0 (coeffs 0..2), mu = lam+v-2s. OK; s>=0 WLOG (D -> -D leaves S unchanged).
- S = m g  =>  D_H^(t) = g D_H (multiply by D_H, n != 0); normalisation needs gcd(s,|H|)=1: s^2 = n + lam v, p | |H| => p !| s. OK.
- sc division: v_P(chi S) = v_P(m) for P over self-conjugate p; T = S/m_sc integral (gcd(|H|,m)=1). OK.
- T T^(-1) = m'^2 => T^(t)T^(-1)/m'^2 = Y integral, Y Y^(-1)=1, chi0(Y)=1 => Y=g: normalised T fixed by M_S(m'). OK.
- norm: sigma(AB) = chi0(A)sigma(B)+chi0(B)sigma(A) => s sigma(T)=0 => T normalised; iterate, D_H invertible (chi(D_H) != 0). OK.
- extended Mann: conj = sigma_{q^a} sigma_t on chi(D_H), t fixes D_H, sigma_q fixes primes over q => 2v_Q = e. Works for any char order w|exp H with -1 in <q,M+> mod w (cyclic H not needed).
- N11627: v=217,k=148,lam=98,n=50,s=146,mu=23; pos on G (K=1): 25>23 so 5 multiplier; 5 generates (Z/7)^*, so chi(D) of order 7 is rational with square 50: impossible. OK by hand.
- conservative quirks (not unsound): knapsack counts m'.g (g != 0 fixed by M_S) as nontrivial; caps -> 'cut'.
## Check 4 (rows) running
- mfi.py (own exact engine: orbit knapsack largest-first, parity+|sum|<=budget prunes, exact T T^-1; norm identity exact
  mod two primes ~2^31), run64.py -> all64.tsv (bg, started 2026-11-19, cap 3h; rerun skips nothing: delete file first).
- sample N1618 N11627 N33423 N69041: claimed group = mine; N11627 dead at w=7 q=2.
## Check 6 (literature) so far
- Gordon-Schmidt "A Survey of the Multiplier Conjecture" (personal.ntu.edu.sg/bernhard/Publications/pub/Multiplier_Survey.pdf, pdftotext):
  Result 1.4 = McFarland thesis Thm 6 p.68, stated for difference sets: (v,n1)=1, t = u^f_u for primes u|n1, (v, M'(n/n1))=1 => multiplier.
  M'(2)=2.7, M'(3)=2.3.11.13, M'(4)=2.3.7.31: F2's MCF values CORRECT. No gcd(n1,n/n1)=1 needed there.
  Result 2.5(c) (McFarland): E E^(-1)=m^2, E>=0 => E=mg (= F2's pos step). Result 2.6/2.7 = LMS Thm 3.3/3.2 for ARBITRARY X in Z[G].
- Leung-Ma-Schmidt "A Multiplier Theorem" (JCTA 2014; pub/multipliers.pdf): Thm 3.2: X X^(-1)=m^2, (|G|, M(m))=1 => X trivial,
  for any X in Z[G]; M(m)=(4m-1)M(m,2m-2) if 4m-1 prime. Their M(2)=2.3.7 does NOT divide M'(2)=2.7, so LMS 3.2 does not
  cover F2's mcf2 use when 3 | |H|. McFarland's m<=4 values: whether his thesis proves triviality for arbitrary X (no sign/coefficient
  condition) is NOT visible in either source -> mcf label unsupported by an opened source; use comp (check 5).
- Gordon arXiv:2212.10630 Thm 5.1 (SDS, from McFarland's thesis via Tan DCC 2018 Result 3.2): only the all-primes form (C9).
  No partial (n1 | n) multiplier theorem for SDS there.
- Arasu-Xiang, Multiplier theorems, J. Combin. Des. 3(4) 257-268 (1995), doi 10.1002/jcd.3180030403: full text not opened
  (abstract only: multiplier theorem for a central element A of ZG generalising most known ones).
## Check 3 (controls)
- control_sets.py -> ctlsets.tsv: 56 valid objects with gcd(v,n)=1, 194 (set, quotient) cases, only 4 with M+ > M0
  (O72, O73, O75 on G; O448 = N21455 on H=Z95), 0 failures for my group and for F2's qscan2 group; teeth: claiming all units
  fails on 135 of 194. No known set exercises the norm route.
- control_cf2.py -> ctlcf.tsv (bg, started): F2's cf/cf2 solutions decoded with my orbits, exact check, fixed by MY M+.
- control_cf2.py DONE -> ctlcf.tsv: 183 tasks, 2150 coset-sum solutions decoded with my orbits, all exact, all fixed by MY M+;
  35 of the tasks have a norm-route group (positive control for the norm test on quotient solutions). 0 failures.
- osearch.py: own exact orbit search (meet in the middle on sum/sumsq, then exact orbit quadratic forms). Positive controls:
  O448 (285,213,17) Z95 gens 7 FOUND 2; (7,4,2) FOUND; O72 (251,126,61) FOUND.
- batch1.sh -> rows_os.tsv (bg): osearch on 24 small-r H91 rows with F2's claimed groups, 1200 s each.
- rows_os.tsv so far (own exact orbit search, F2's group): NONE N33423 N33424 N59393 N16719 N16735 N11613 N3475 N45481 N51500
  N39823 N39838 N21482; CUT N11629 N61102. N3475, N45481, N39823, N39838: cand=0, i.e. no orbit vector even meets
  sum = s and sum of squares = n + lam|K| (N3475: 14 orbits of size 9, s = 57 not divisible by 9).
- F2 pass files: every one of the 64 rows has a NONE or DEAD line in q1/q2/r1 (N11627: DEAD on H=217); no CUT read as none.
- Class C rows (N55116, N55154, N68875) have gcd(v,n)=2; MF only needs gcd(|H|,n)=1 and gcd(s,|H|)=1 (holds). OK.
- all64.tsv: first 48 rows: F2's claimed group is contained in my group on every row (my routes: pos/sc/comp/norm; mcf never used).
  Every mcf row so far is comp-trivial in my code. N49237 slow (n = 3.7.13 on Z419, big budgets); mfi now SKIPs m'^2 > 400.
  Resumed with run64.py all64.tsv <16 ids> (bg) -> appends to all64.tsv.
- unit_norm.py: Z7 T=-1+Q: t=3,6 pass (no exclusion), t=2 excluded; enum_T Z7 m=2: 3 (trivial + 2 Fano), Z13 m=3: 9, Z11 m=3: 3,
  Z31 m=4: 13, Z5 m=2: 1 -- consistent with McFarland's M'(2..4) primes.
- rows_os.tsv final: NONE 19 (N33423 N33424 N59393 N16719 N16735 N11613 N3475 N45481 N51500 N39823 N39838 N21482 N21489 N3079
  N59261 N11930 N55116 N55154 N57852); CUT 5 (N11629 N61102 N36164 N36198 N69041) at 2e8 candidates.
## Check 6 more
- Muzychuk, Difference sets with n = 2p^m, J. Algebraic Combin. 7 (1998) 77-89 (abstract opened at EMIS): for DS, t a power
  of each prime of n/2 is a multiplier without n > lam (DS-specific; no 7 | v exception). Full text 503, not read.
- Qiu 1994/1997 (n = 3 n1) not opened. No source found for the norm iteration. Search for SDS/weighing second multiplier: none.
- teeth.py -> teeth.out: on 30 (set, quotient) cases with >= 2 primes of n, 64 proper P; on 7 of them M_P contains
  non-multipliers of the normalised D_H (O448 on Z15, Z19, Z57, Z95, Z285; O63 on Z217) -- both engines refused them
  (control_sets bad = 0 for mine and F2's). pos would not have fired on any.
- control_norm2.py: negative control on Z217 with D = T7 (x) U31 etc. (lam = 0, n = 100, no coefficient bound, pos off):
  neither my code nor F2's qscan2 claims any t beyond M0 = {1}; 5 (not a multiplier of T7 x U31) not claimed. Weak (no claims).
  The norm route is exercised on real data by control_cf2 (35 norm-route tasks, 0 failures) and refused correctly on O448/Z285.
- all64.tsv: 63 of 64 done (N49237 running alone -> n49237.tsv). All 63: key and status match instances.csv (worktree),
  F2's claimed group = my group (same order, same orbit count r). mcf rows all comp-trivial in my code:
  N3452 N3458 N3468 N3475 N11613 N11629 N11930 N15734 N16719 N16735 N20084 N20096 N20210 N21482 N21489 N39823 N39838
  N55116 N55154 N57852 N63451 N63452 N68875 (23). Norm-route rows (29 + N61102 whose normalised list is empty) reproduced exactly.
- LMS M(4) = 2.3.5.7.31 (b = 6 includes 2^4-1 = 15), so the Z85, Z95, Z275, Z475/[5,95] mcf4 rows are covered by McFarland's
  M'(4) only, not by LMS Thm 3.2; comp covers them.
- N11627 numbers: n=50, s=146, mu=23, 5 has order 6 mod 7 (generator), so chi(D) for chi of order 7 is rational, chi(D)^2 = 50. Dead.
- batch2.sh -> rows_os2.tsv (bg): N11629 N69041 N61102 N36198 N36164 at cap 1.5e9 candidates, 3600 s each.
- batch2 (cap 1.5e9): all 5 CUT again (the half enumeration exceeds 4e6 rows) -> my engine has no verdict on N11629 N69041
  N61102 N36198 N36164.
- control_exists.py -> ctlexists.tsv (bg): every exists row, quotients |H| <= 600 with gcd(|H|,n)=1: my M+ and the extended Mann
  test must never declare it dead. Collect: tail ctlexists.tsv (#STATS line).
- To collect if resumed: n49237.tsv (run64 on N49237), ctlexists.tsv.
- N49237 verified directly (run64 killed as redundant): M0 = {1}; M_P for P={3,13} mod 419 has order 11 and contains 13;
  enum_T(Z419, m'=7, lo=6, M_S=<7> of order 19) complete with only the trivial T -> comp7; claimed |M| = 11, r = 39 = F2's.
  => all 64 rows: F2's multiplier group reproduced exactly by independent code.
- control_exists.py DONE: 392 exists rows, 402 quotient cases, 15 with M+ > M0, 0 declared dead by the extended Mann test.
  Two enlarged cases not in F2's ctl.tsv: N7891 (182,38,2) on Z91 (norm route, |M+|=3) and N10557 (208,108,8) on Z13 (sc).
- control_extra.py: F4's N7891 set (real SDS): on Z91 the normalised D_H has stabiliser of order 6 containing my and F2's
  norm-proved group of order 3. F2's N21455 on Z95: comp4 group (12) inside stabiliser (36). 17 cases, 0 failures.
- control_sets2.py (objects with gcd(v,n) > 1 too) -> ctlsets2.tsv (bg).
- control_sets2.py DONE -> ctlsets2.tsv: all 524 objects valid SDS; 530 (set, quotient with gcd(|H|,n)=1) cases, 8 with M+ > M0
  (sc: O57, O273, O518; comp: O72, O73, O75, O448; norm: O236 = N7891 on Z91), 0 failures mine, 0 failures F2, F2 group = mine
  on all 530; teeth: claiming all units fails on 168.
## Final tally (2026-11-19)
- Multiplier groups: 64/64 reproduced independently. Orbit search independently NONE: 19 rows + N11627 by hand = 20.
- My CUT: N11629 N61102 N36164 N36198 N69041. Not attempted (r >= 21 with K = 1 or too large): 39 rows.
- Rows whose lattice closing rests on oslat9 alone (no xpack none, no own NONE): 42.
- Verdicts: 1 SURVIVES; 2 SURVIVES; 3 SURVIVES; 4 groups SURVIVES, emptiness SURVIVES on 20 / UNCLEAR on 44; 5 resolved except
  float lattice closing (UNCLEAR, H103); 6 UNCLEAR (credit of SDS transfer, comp, norm iteration not found; AX 1995 unread).
