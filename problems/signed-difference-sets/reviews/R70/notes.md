# H6 refuter notes: N20961 under C38 (and I25)

Started 2026-11-19 21:52. Scripts in this folder. Read-only elsewhere.

## Row
N20961 = SDS(280,252,216,[280]) (instances.csv line 20962, status open). n = 36 = 2^2 3^2, s = 246.
Cert (MaDividedResRows/N20961.lean): p=2 r=2 i=2 e=2 b=1 ks=[5] A=[[1],[1]] P=[[5],[16]] bounds=[126,125]
Q=1521 t=1512 s'=123 qs=[(3,2,1)] -> M=3, c=14, H' = Grp[2,5] (C10).

## Hand check (1)
- c = 280/20 = 14; 4Q = 6084 = 252+216*27; 2t = 3024 = 216*14; (2*123)^2 = 60516 = 252+216*279. OK.
- 3 prime, 3 !| 20, 3^2 = 9 = -1 mod 2 and mod 5 (so on C2 x C5), 3^2 | 36. OK.
- Two-line kill: Z = W/2 all congruent to r mod 3; sum Z = 10r = r mod 3 must be +-123 = 0 mod 3, so r = 0,
  so |Z_h| <= 12 (multiple of 3, <= c = 14), |sum Z| <= 120 < 123. Same on W: W = 0 mod 6, |W| <= 24, |sum| <= 240 < 246.

## Check 4 (own search) DONE 22:10
`h6search.py` (own DFS, every vector, both signs, no normalisation, per-shift difference prune, leaf recheck),
`run_n20961.py`: N20961 c=14: M=3 -> 0 vectors (97 nodes); M=1 (no residue) -> 0 vectors (46,289 nodes).
Positive control c=15: exactly 20 vectors = +-(12 + 3 delta_g), as the hand proof predicts, with and without residue; same on Z10.
So the row dies even without the residue (consistent with C28's x_even_contraction kill, 259,314 nodes, scratch/c26/even_open.out:1062).

## Certificate (check 2) notes
- Row file theorem: `¬ HasSDS (ZMod 280) 252 216`, w = ⟨20961, [280], 252, 216⟩ = instances.csv `SDS(280,252,216,[280])` (open, Gordon Open).
- c fields recomputed by hand (p2 r2 i2 e2 b1 ks[5] A[[1],[1]] P[[5],[16]] bounds[126,125] Q1521 t1512 s'123 qs[(3,2,1)]).
- Same `MaDivResCert.not_hasSDS` path as R46's 14 rows; generator format identical; p = 2 with two bounds as the 7 p=2 rows in R46.
- New vs R46: q = 3 (R46 rows had q = 5, 7), H' = Z2 x Z5 (R46 p=2 rows: Z2 x Z13 / Z2 x Z17). Nothing structurally new.
- olean: .lake/build/lib/lean/SignedDifferenceSets/MaDividedResRows/N20961.olean 2026-11-10 14:03 (source 13:59); build log
  scratch/build-SignedDifferenceSets.MaDividedResRows.N20961.log "Built ... (34s)". Root imports it (SignedDifferenceSets.lean:860).
- No #print axioms log naming N20961 found in WT/scratch (R46's probe predates it). Gap, not an error.
- grep sorry/native_decide/axiom/admit/extern/unsafe/implemented_by/opaque: none in N20961.lean, MaDividedRes.lean.

## Running
- 22:00 `objects_p2.py` (PID 725701 timeout / 725702 python, cap 3000 s) -> objects_p2.out, objects_p2.log.
  Collect: read objects_p2.out (last line = stats; VIOL lines = failures). If dead, rerun:
  `nice -n 10 timeout 3000 python objects_p2.py <WT>/objects objects_p2.out`.

## Check 3 (controls) DONE 22:05
- objects_p2.py -> objects_p2.out: 336 known sets with 4 | n, 1,088 (set, p=2 cyclic quotient) cases: C3 identities, 2 | W,
  Z constant mod M, |Z| <= c, sum|Z| <= k/2: 0 violations. 51 cases with 3 | M (24 with |H'| >= 2); 32 own searches find the true Z.
  Same shape as N20961 (p=2, M=3, H' = Z10): O130 C4xC20 (80,50,14) Z = 2 - 3 delta; O215 C2xC80 (160,40,4) Z = 1 + 3 delta. Both found.
- exists_p2.py -> exists_p2.out: 233 exists rows with 4 | n, 646 (row, cyclic quotient) cases, Q/t/s' integral on all;
  30 with M > 1, |H'| >= 2 searched: a vector found on all 30 (N1181, N1216, N5885 on H' = Z10 with M = 3). 0 violations.
- Lean tests (Tests/MaDividedRes.lean): the only p=2, M=3 control is N449 on H' = Grp[1,1] (|H'| = 1: residue vacuous);
  bad certs refused only for N25970. No Lean test with a nontrivial p=2, M=3 H'. Minor gap.

## Without Ma (22:08)
`w_level.py`: W on Z2 x Z5 (fibres 28) with C5's residue mod 3 only, no division by 2: 80 vectors (6,155 nodes), e.g.
W = (27,27,24,24,24,27,21,24,24,24) (W/3 = 8 + d, d three +1 and one -1). So the kill needs Ma's step at p = 2 (odd values 21, 27
excluded by 2 | W). It rests on the Lean-verified `Ma.dvd_contract_quot` with CycloFacts 2 2 ((2,2) in maPairs).

## Other engines on N20961 (all consistent, no FOUND contradicting)
x_ma_c5 KILL [10] 328 nodes; x_ma_divided (no residue) KILL 518,628; x_even_contraction (C28) KILL 259,314; d15x Div KILL;
I25 on C20 q=3 P=1 2 branches NONE 4.7M nodes (scratch/p17/n20961_all.out); E8 on C20 CUT at 5e10 (no FOUND on C10/C20);
H89 own box DFS NONE 2.3e7 (exact integer). R46 never mentions N20961 (grep reviews/R46: 0 hits).

## Literature (22:15)
Opened: He-Wu arXiv 2608.22936 (html): no v = 280, no Ma's lemma, no second prime, no division by p.
AGZ arXiv 1908.08447 (ar5iv): Thm 2.1 (Turyn congruence A = 0 mod p^a for self-conjugate p), Lemma 1 (sum/square sum of
intersection numbers), Prop 1 uses "3 self-conjugate mod 10"; p = 2 used; no Ma 1985, no second-prime combination.
Arasu-Ma 2001 JACO (EMIS pdf): password-protected, not readable. Yayla arXiv 1408.6883: "Ma's lemma" (Ma-Ng 2009) bound form, any prime.
Search "signed difference sets ... (280,252,216)": nothing on this row.

## Running (2)
- 22:06 `c20_route.py 50000000` (timeout 2400 s) -> c20_route.out: route B (C3 alone on C20, no Ma/residue), own search, cap 5e7 nodes.
  Collect: cat c20_route.out ("C20 vectors 0 ..." = NONE, "CAP" = undecided by me). If absent after 23:00, it died/was killed.

## Verdicts so far (22:12)
1 math SURVIVES (all hypotheses hold; two-line hand proof; Ma's step is essential: without it 80 W-vectors).
2 certificate SURVIVES (statement = table row; cert recomputed; both bounds proved; both signs via negation; same path as R46;
  nothing new but q = 3 / H' = Z2 x Z5 values). Gap: no #print axioms log naming N20961.not_hasSDS.
3 controls SURVIVES (0 violations; same-shape exists rows N1181, N1216, N5885 and sets O130, O215 not killed).
  Gap: Lean tests have no nontrivial p=2, M=3 control (N449's H' has 1 element).
4 row SURVIVES (own search: 0 vectors with and without residue; c=15 control finds the predicted 20).
5 open points SURVIVES (C28/P7 consistent; R46 never covered N20961; I25/H89 independent route agrees).
6 literature: nothing on the row; method credit as C29/C34 (Ma 1985, Turyn 1965, AGZ 1908.08447).

## For the user (draft)
- Sum-residue shortcut (no search): Ma gives p | W on H', Turyn gives W = r mod M with |H'| r = s mod M; if
  |s| > |H'| * max{|x| <= p c : p | x, x = r mod M}, no SDS. Kills N20961 in two lines (W in 6Z, |W| <= 24, 240 < 246).
  A "counts within one residue class" form (C39 counts restricted to Z = r mod M) would need no autocorrelation in the kernel;
  may settle other C38-type rows cheaply. Not pursued.
- Lean tests: add a nontrivial p=2, M=3 control (O130 C4xC20 (80,50,14) or O215 C2xC80 (160,40,4) on H' = Z10:
  Valid holds, noVectorRes = false); today's only p=2 M=3 test (N449) has |H'| = 1.
- N1181, N1216 (Gordon Yes, exists) have no object in objects/; they are same-shape controls (H' = Z10, M = 3).
- Credit for the rule: as C29/C34 (Ma 1985 / Pott 1995 Lemma 1.5.1; Turyn 1965; AGZ arXiv:1908.08447). The row: not in print.

## Route A implies route B (22:10)
C3 on C20 (YY^(-1) = 36 + 3024 H) gives |chi(Y)|^2 = 36; for chi(u) = -1 (orders 4, 20) one prime above 2, so chi(Y) in 2O; Ma's
lemma then gives Y(h) = Y(h+u) mod 2, i.e. W even on C10; C5 gives W const mod 3; the sum kills. So I25/H89's "no C3 vector on
C20" (exact integer box DFS, 2.3e7 nodes) is a computational confirmation, in this instance, of the Ma step that known sets
cannot discriminate (R46 Finding 6 caveat).
Opened also: Gordon arXiv:2212.10630 abstract (Signed Difference Sets, DCC): no table on the abstract page. Searches: "Ma's lemma ...
p^a X1 + P X2" (statement form seen only in snippets, not opened); Arasu-de Launey-Ma DCC 25 (2002) bibliographic only.

## Next (22:10)
- Waiting on c20_route (PID 728697 timeout / 728699 python; waiter task bcpfxoon1). Then run (1 thread each, in turn):
  `python gen_mirror_copy.py` (node counts, COPY of the generator mirror) and `python c20_control.py <WT>` (C20 search positive control).
- Then hand in the report (verdicts above).

## Results 22:47
- c20_route.py: killed by its 2400 s timeout before 5e7 nodes, no output -> route B NOT decided by my code (Python too slow).
  c20_control.py not run (moot). Route B rests on H89's exact box DFS (2.3e7 nodes) and I25's engine (4.7M nodes).
- gen_mirror_copy.py (COPY of the generator's mirror, not independent): bound 126 -> True, 381 nodes; bound 125 -> True, 381;
  c = 15 -> False (finds the vector); M = 1 -> True at 259,313 nodes (= C28's 259,314). Claim "381 nodes per bound" reproduced.
No process of mine running.
