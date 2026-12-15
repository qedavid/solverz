# H92 refuter notes (O2 rigidity lemma + RL/RL2), started 2026-11-19
Resume: read this file; scripts live in this folder.

## Plan
1 math re-derivation; 2 engines read; 3 controls; 4 independent recompute of rows; 5 open points; 6 literature.

## Findings (appended as final)
- Files: mine.py (helpers), gen.py (own job generator: primary coords, all coordinate pairs nu<=mu, r prime),
  mk.py (rows -> job file), eng/ (own Rust engine rlcheck: DFS on M-orbits of y~, exact integer C-S prune),
  ctl_known.py (known sets: rigidity, M-invariance, true-lift jobs -> jobs/ctl_true.txt + ctl_true_vec.txt).
- rowcheck.py: all 29 rows open in worktree instances.csv, keys equal H92.tsv; all gcd(v,n)=1, n square, s integral.
- ctl_known.py: 523 objects (O33 v=4096 skipped), 325 (set, quotient) pairs meet the lemma's hypotheses: 0 rigidity
  failures, 0 M-invariance failures after the C9 translate (or the h=0 translate when gcd(v,n)>1); 951 true-lift jobs.
- Running: out/ctl_true.out (engine on 951 true-lift jobs, cap 5e6, timeout 3000 s); out/t_N6009.out (all pairs of N6009).
- N6009: my engine kills it on P=3110/2110 (H=Z4xZ2xZ2 -> H~=Z8xZ2xZ2), 16 jobs NONE; = O2's pair.
- ctl_true.out: 944 FOUND, 7 CUT at 5e6 (O150, O151, O290 x2, O291 x2, O57), 0 NONE -> rerun the 7 at a higher cap.
- verify_truth.py: all 951 true lifts meet every demand (y~ form and W form: fibre sums 0, W = -Y mod r,
  |W+Y o pi| <= r ct, autocorr r(r-1)n / -rn on kernel / 0) -> 0 failures.
- Math (check 1) re-derived by hand: lemma holds (see report); C9 Lean statement's M = {t coprime to |G| : t = p^f on G
  for every prime p | n} = data.multiplier_group = my gen.mult_group.
- Running: out/o2pairs.out (my engine on O2's pairs, 134 jobs, cap 1e8, timeout 7200 s).
- brute_validate.py: engine vs plain enumeration on 5,887 synthetic jobs (15 group/M/map cases, ct 1-3; 570 positives):
  0 disagreements, 0 cut.
- Literature: He-Wu arXiv 2608.22936 (html v2): Lemma 2.2, Thm 3.2 (v_p(n) even), Cor 3.3; no rigid-image lemma.
  Arasu-Gordon-Zhang arXiv 1908.08447 (ar5iv): Thm 2.1 (Lander / Jungnickel: AA^(-1) = 0 mod p^2a, p self-conj => A = 0 mod p^a)
  and the remark "If Theorem 2.1 applies with p^a = s, then the trivial solutions are the only ones" = the lambda = 0 case.
- o2pairs.out partial: all NONE so far (19 rows done).
- o2pairs.out DONE: all 28 RL rows NONE on every job of O2's pair (134 jobs, 0 CUT, max 15,859,755 nodes N44764).
- rl2.out DONE: N10825 RL2 (H~=Z2xZ5xZ7, H1=Z2xZ7, H2=Z2xZ5): 8/8 jobs NONE (<= 68,320 nodes).
- Running: out/exists64.out (exists rows, all eligible pairs |H~|<=64, cap 2e6, timeout 5400 s).
- exists64 + exists120b DONE: exists rows with n square, all eligible pairs r<=5, |H~|<=120: 221 groups on 97+ rows,
  217 lift, 4 cut, 0 KILL (no false kill).
- ctl_rl2 DONE: RL2 control, 165 (row/object, H~, H1, H2) groups on 73 names: 163 lift, 2 cut, 0 KILL.
- parity: jobs dead at the root (<= 1 node): N6009 8/16, N6012 4/8, N27273 8/16, N27277 4/8, N27278 4/8; no row dies by
  parity alone (every row has jobs needing a real search).
- Running: out/ctl_cut.out (7 positive controls cut at 5e6, rerun at 3e8).
- ctl_broken.py: 504/504 one-sign-flipped sets refused by is_sds; on 124 quotients with n square, gcd(|H|,n)=1 but a
  prime of n NOT self-conjugate, 91 images are not rigid (e.g. O131 (84,68,4) on Z7: [0,0,0,4,4,4,8]) -> the test bites.
- Independence (check 5): O2's wide_lift.py / wide2_lift.py / rigid_dlift.py all build jobs via rigid_lift.jobs_for /
  rigid_lift.lifts + rigidscan options; lift.exe, wsearch, dsearch, lift2, lift_brute read those job lines -> engines
  independent in search only, not in job generation. My gen.py + eng/ share nothing with them.
- Lean hint: the "Parseval" step needs no characters: Y = b0 H + qT in C3's identity gives TT^(-1) = 1 + mu H
  (coefficients integral), so sum T^2 = 1 + mu and (sum T)^2 = 1 + mu N.
- Literature search for the rows' parameters (210,177,8) (315,267,11) (416,319,30) (480,293,4): nothing found.
- allpairs17 DONE (17 RL-only rows, every eligible pair r<=5, |H~|<=60, cap 2e6): 148 groups: 118 lift, 17 KILL, 13 cut.
  Every RL-only row with a pair in range is killed by O2's pair; extra kill pairs: N35519 and N64824 also by
  H=Z6 -> H~=Z30 (r=5); N27278 by two embeddings of Z4xZ4 -> Z8xZ4. N10825: single lifts 8 lift / 1 cut (needs RL2).
- ctl_cut: O150, O151 FOUND at 1.69e8 nodes; O290 x2, O291 x2, O57 still running (cap 3e8, timeout 3000 s).
- replay.py: along all 951 true lifts, no pruning test of eng/rlcheck fires at any prefix (engine order) -> 0.
- ctl_cut: O290 CUT at 3e8 (positive control unresolved by search; covered by replay.py). Remaining O290, O291 x2, O57
  run in background until timeout 3000 s; collect: cut -f1,3,4 out/ctl_cut.out (FOUND expected; CUT = no info).
- Window check: O2's pairs give window (c < q <= 2c) for N6009 N6012 N44234 N44764 N48649, beyond (q <= c) for the
  other 23 RL rows; N10825 RL2 beyond (c1 = 15, c2 = 21, q = 13). |M| as O2 states.
## Verdict draft: SURVIVES on all six checks (5: O2's two engines are not independent in job generation; closed here).
- ctl_cut stopped by me after O290 #1 (O290 #2, O291 x2, O57 not finished; replay.py covers them). Nothing of mine is running.
