# H100 refuter notes (self-conjugate value model; transfer C towers, T-A5 milp_rigid)
Started 2026-11-19. Scripts here; read-only elsewhere.

## Status log
- Read transfer-c report+handoff, transfer-a report.
- Early observation: N3806 SDS(128,122,22,[4,32]) has n=100; 5 is NOT self-conjugate mod 32 (5^j = 1 mod 4 always),
  so it is outside the rigid class; T-A5 decided it "from lists" (ant full_solutions copy), single run. Check milp_gen.py.
- check_rows.py (own code): all 20 keys parse, v = prod(factors), s^2 = k + lam(v-1) square.
  Class (n square, every prime of n self-conj mod exp G): 19 of 20 rows; N3806 NOT (5 not self-conj mod 4,8,16,32).
  Worktree instances.csv already says `none` for N470, N758-N766 (8), N17651, N17659 (researcher settled them);
  still open: N321 N331 N373 N739 N3710 N3716 N3806 N16859 N17519.
  T-A7 (complement positivity, re-derived by hand: X=G-D, XX^(-1) = n + (v-2s+lam)G, entries 0/1/2) kills
  N470 (q=11, mu=10) and all eight (64,58,42) rows (q=3, mu=2: some g has a minus-minus pair -> coefficient >= 4 > 2).
- Read milp_rigid.py: translation normal form at unit-vector classes (i in {0} or {0,w}) is sound; status 2 -> none.
- N3806 rests on milp_gen.py (lists from ant_copy/spec4) and O4's specmilp (lists from 4-ant xeng): both ANT lists +
  HiGHS. Lists recorded: w=2:2, w=4:12, w=8:24, w=16:48, w=32:96 = 3w for w>=4, matching the hand derivation
  alpha = zeta^j * 2 * (2+i)^a (2-i)^(2-a), a in {0,1,2} (5 splits into P, Pbar swapped by conjugation; Z[zeta_2^e] PID).
- sct.py: own engine (exact ints; own Ramanujan formula sum_{d|gcd} mu(w/d) d, own class enumeration, per-node
  vectorised DFS with interval pruning, translation canonical forms). Lists: rigid rn*roots of unity of Q(zeta_w)
  (w odd: +-zeta_w^j), and n100_list for N3806 (hand derivation).
- ctl_brute.py -> ctl_brute.out: 131 in-class (k,lam) on 16 small groups (v<=18), engine count up to translation ==
  brute-force count, 0 mismatches (75 cases with solutions). ctl_broken.py: dropping one w=4 value 12 -> 5 sols;
  32 single-entry mutations of a set refused by is_sds.
- run_rows.py N739 (own engine, chain [2,1,1]->[2,2,1]->[2,2,2]->..->[2,2,16]): NONE in 407 s, nodes 1,2,15,554,7344,0
  (rows_try.tsv). Transfer C used chain 1x1x2..1x1x16, 2x1x16, 2x2x16 (1,2,7,10,144,0): different chain, same verdict.
- RUNNING (19:35): qkill.py on order-32 quotients of the (64,58,42) rows (bash task bbqu6v9et; pid 651653 chain);
  plant.py 900 64 > plant.out (pid 654625 timeout / 654631 python). Collect: read plant.out; qkill output was to the
  task file (rerun `python qkill.py <q> 64 58 42` if lost).
- qkill.py (first lemma-free DFS) too slow (killed). qkill2.py (heavy-first, generic value multisets, own code):
  (64,58,42) complement X = 2Q - Y on order-32 quotients: [2,2,2,4] 0 X (N758), [2,2,8] 0 (N759), [2,16] 0 (N761,
  N765), [32] 0, [2,2,2,2,2] 0; [4,8] 64 X (no kill there); G=[2,2,2,2,4] (h=1) 0. Multisets: {3,2,1^7}, {2^4,1^4}.
- Literature opened: AGZ arXiv 1908.08447 Thm 2.2 (Lander, group-ring form via Jungnickel 1992; self-conj mod |G|);
  Tan arXiv 1610.01914 Result 2.6 (Turyn [Pacific J Math 15 (1965) 319-346]: X in Z[zeta_v], XXbar = 0 mod t^(2b),
  t self-conj mod v => X = 0 mod t^b) and Result 2.3 (Kronecker). Turyn's PDF at msp.org is scanned+encrypted:
  could not read the lemma number. Jedwab-Li arXiv 2211.11986: no statement of the lemma.
- RUNNING: ctl_qkill2.py (task ba7ckpmox) and plant.py (plant.out).
- 20:00 memory fix: sct.run expansion is chunked (CHUNK 20M int32 entries) and fcap counts kept entries (100M int32);
  ctl_brute rerun after the patch: 131 cases, 0 mismatches (ctl_brute2.out). Killed a stray qkill.py (Windows PID
  12948) and the first plant run (PID 40824, 2.3 GB). Plant restarted (task bwnhozd4l...) -> plant.out.
- NOTE: in Git Bash, `pkill -f` does not kill the Windows python; use taskkill //PID <winpid> //T //F, PIDs from
  scratchpad ps.ps1 (Win32_Process CommandLine).
- ctl_qkill2b.py: qkill2 vs brute force on 11 small (group,k,lam): h=1 translation classes EQUAL in all 11
  (7,3,6,0,0,12,12,28,7,19,0,7 classes), index-2 quotient images of every SDS present (0 missing). qkill2 validated.
  (ctl_qkill2.py on transfer-C sets was too slow on dense complements; killed, not needed.)
- sct.run(mult=True): canonical forms under y -> u*y + t (u unit mod exp G); validated on 7 small rows: every plain
  solution's orbit rep present. run_rows.py spec ID:chain:m enables it.
- Found: T-A5 reads scipy status 2 as none; scipy 1.17.1 maps HiGHS kModelError to 2 too (_linprog_highs.py), and
  T-A5 keeps no message. O4's specmilp records "infeasible (HiGHS Status 8)" for all 20 rows (milp_ta5.tsv, milp_tc.tsv).
- O3 did NOT run the 7 T-A5 rows (report: reproduces transfer C's 30 rows only); merge summary §4 line 168: T-A5 rows
  "O4's MILP agrees". So N3710 N3716 N3806 N16859 N17519 rest on two HiGHS runs only (T-A5, O4); N3806's lists both
  from ANT engines (ant_copy/spec4; 4-ant xeng).
- RUNNING 20:20: run_main (task bglvm2r33): N321, N331, N373 (chain 1.5,0.5,1.2), N470 (0.3,1.3,1.3,1.2) -> rows_main.tsv.
- rows_main.tsv (own engine sct, plain translation canon): N321 NONE 9 s (chain [1,3],[2,3],[2,6],[2,12],[2,24];
  nodes 1,3,52,619,0), N331 NONE 1 s (1,3,39,229,0), N373 NONE 121 s ([1,5],[5,5],[5,10]; 2,740,0),
  N470 NONE 15 s ([3,1],[3,3],[3,9],[3,18]; 2,37,108,0).
- lpcert.py (own LP relaxation + exact Farkas check) small tests: Z16 (6,2) and (10,6) LP infeasible with exact
  certificate; [4,4],[2,8] (6,2) and [2,2,4] (9,0) LP feasible (as they must be / no claim).
- lpcert_rows.out: LP relaxations of the six rigid T-A5 rows are FEASIBLE -> no plain Farkas certificate; HiGHS needed
  branch and bound.
- listcheck.py: N3806 lists for w=4, 8 exhaustive (sum c^2 = 100, exact norm) == hand list (12, 24). w=16, 32 by the
  ideal argument (P = (2+i), N(P) = 5^(w/4) = N(2+i); (1-zeta) self-conjugate; unit of modulus 1 is a root of unity).
- RUNNING 20:50: run_ta5 (task bkvg3yvy5): N3716 mult, greedy chain then Z32-first chain, 1200 s each -> rows_ta5.tsv.
  plant (task bkbsexqmd): ctl_brute3 then plant.py 240 -> plant.out.
- He-Wu arXiv 2608.22936 (opened): Lemma 2.2 (p^j = -1 mod m, p not dividing m => P = Pbar), Thm 3.2 (v_p(n) even);
  no root-of-unity value statement. Search "signed difference sets character values self-conjugate root of unity":
  nothing beyond He-Wu on SDS.
- sct counts=True (lemma-free plus/minus/zero count filters per level: sum max(0,Y) <= p, sum max(0,-Y) <= q,
  sum floor((c+Y)/2) >= p, sum floor((c-Y)/2) >= q, #odd(c-|Y|) <= v-k): ctl_brute counts 131 cases 0 mismatches
  (ctl_brute_counts.out). tlimit now also checked per expansion chunk.
- N3716 plain greedy+mult (no counts): nodes [4,8] 49,135 at 59 s, then stuck (killed).
- RUNNING 21:15: plant (task b6wji4u93): plant.out then plant_counts.out; run_ta5 (task bf6gyo7li): N3716 mc greedy,
  N3716 mc Z32-first, 2000 s each -> rows_ta5.tsv, run_ta5.log.
- C3 (worktree claims/C3.md) imposes only the off-diagonal autocorrelations (= lam*|ker|) and the box. On the order-32
  quotients of (64,58,42): (sum Y)^2 - sum Y^2 = 84*31 = 2604 and sum Y^2 <= 128 force sum Y = +-52, sum Y^2 = 100,
  so qkill2's extra constraints are implied: C3 noVector holds on [2,2,2,4], [2,2,8], [2,16] (lemma-free, own code).
- O3 results/runs contain none of the 7 T-A5 rows (grep).
- rigid_all.py: 71 in-class known sets (objects/ + transfer-C sets.tsv, all orders): exact SDS and every nontrivial chi(D) = sqrt(n)*root of unity (numerical, 1e-6): 0 failures.
- plant.out (plain engine, 240 s cap) so far: PLANT-OK on O10, O100, O101 (54,38,2) [3,18] 18,792 sols, O11, O13-O20
  (all (32,20,4) groups and (32,28,12)); O21, O22 (36,11,2) CUT (fcap). Continuing (task b6wji4u93).
- Worktree instances.csv: N470, N759, N760, N762, N764, N766 none by C48 (complement positivity, Lean); N758 by C43 (+C48); N761, N765 by C46 (+C48); N17651, N17659 by C46. So 11 of 20 rows already Lean-settled by other claims.
- !!! N3716 and N3710 die on the quotient Z2 x Z32 (box 2) in the rigid value model: sct plain chain Z32-first,
  nodes [1,2]1 [1,4]2 [1,8]8 [1,16]32 [1,32]19 [2,32]0 (0.1 s); same with mult+counts (1,2,6,14,7,0). Greedy chain
  ([2,1],[4,1],..) was CUT at 2000 s ([4,8] 49,127 nodes). rows_ta5.tsv.
- Fixed sct int8 -> int16 keys (s = 184, 200 overflow int8 for N17519, N17651, N17659; not used before the fix).
- qimg_h90copy.py = H90's qimg.py with LISTS -> H100/lists (H90 folder stays read-only); lemma-free mode = exact
  Fincke-Pohst lists from H90's fpl.exe.
- qimg_h90copy (H90's independent exact checker; exact fpl lists for d<=16 had exactly 2,4,8,16 values = lemma lists;
  lemma list at d=32): N3716 on Q=[2,32] NO-IMAGE, 121,960 nodes, 3.8 s, complete (qimg_N3716_2x32.out).
- On Z2xZ32 with box 2, C3 alone forces sum Y = +-72, sum Y^2 = 144 ((sum)^2 - sum sq = 80*63, sum sq <= 256), i.e.
  |chi(Y)|^2 = 64 for all nontrivial chi; for a 2-group this already forces chi(Y) = 8*zeta (2 totally ramified).
  So N3710, N3716 die by C3 noVector on Z2 x Z32 (a proper quotient), not only by the MILP on G.
- !!! N3806 (n = 100, outside the rigid class) dies on Z2 x Z32 (box 2) with the hand lists: sct plain, chain
  Z32-first, nodes 1,6,36,129,8,0 (0.6 s) (rows_ta5b.tsv). Lists: w<=8 exhaustive (listcheck.py), w=16 equal to H90's
  exact fpl.exe list (48 values; cmp_fpl.py, lists/16_100.txt), w=32 by the ideal argument only.
- RUNNING: run_ta5b (task byk59j8ae): N16859, N17519, N17651 ([2,2,64], Z64 first), N17659 ([4,64]) -> rows_ta5b.tsv.
- !!! rows_ta5b.tsv (sct plain, Z_big-first chains): N16859 NONE at Z2xZ64 (1403 s; Z64 637 nodes), N17519 NONE at
  Z2xZ64 (0.3 s), N17651 NONE at Z2xZ64 (0.1 s), N17659 [4,64] NONE at Z2xZ64 (0.0 s). All 7 T-A5 rows die on a
  proper quotient Z2 x Z32 or Z2 x Z64 with box 2.
- H90 checker (qimg_h90copy, lemma lists at d=32,64): N17519 on [2,64] NO-IMAGE 991,792 nodes 31.7 s complete;
  N17651 on [2,64] NO-IMAGE 134,840 nodes 3.8 s complete (same quotient problem as N17659). N16859 running.
  qimg_n3806.py fixed (params returns (key, P)); rerun after the chain.
- plant.out final (plain sct, 240 s cap): 53 in-class sets (36 objects v<=64 + 17 transfer-C sets): all exact SDS,
  all rigid; 18 PLANT-OK (every level image present; e.g. O101 (54,38,2), O14-O18 (32,20,4), N743 (64,46,30)),
  35 CUT (time/fcap; no partial check in that run), 0 MISSED. plant_counts run stopped (counts not used in verdicts
  except two N3710/N3716 runs that plain mode confirms).
- RUNNING 21:20: chain plant.py 120 (partial-level checks on cuts) -> plant2.out; qplant O40, O44, O31 -> qplant.out.
- H90 checker on N16859 [2,64]: TIMEOUT at 1800 s (54.5M nodes, incomplete). Rerunning longer after N3806.
- H90 checker on N3806 [2,32] with its own exact lists (d<=16: 2,12,24,48) and my d=32 list (96): NO-IMAGE, 62,056 nodes, 2.3 s, complete (qimg_N3806.out). N16859 long run (7200 s) started ~21:30 -> qimg_N16859_2x64_long.out.
- plant2.out (stopped early): 7 cut sets (O21,O22,O26-O30), every completed level (3-5 levels) contains the set's image (missed=[]).
- qplant.out: O40, O44 (125,*) images present on Z5, Z25; O31 (256,106,42) [16,16] images present on Z2..Z16 and Z2xZ16 (32,381 nodes); O42 (343,54,5) on Z7, Z49. (fcap cuts after that.)
- qplant O81 (128,68,4) [2^7]: images present on the first 4 levels (1,2,16,2047 nodes), then cap.
- N16859 second own run with multiplier orbits (rows_ta5c.tsv): NONE at Z2xZ64, Z64 level 73 orbit nodes, 137.5 s.
- RUNNING (only job left): H90 checker long run on N16859 [2,64], 7200 s cap, started ~21:31 ->
  qimg_N16859_2x64_long.out (collect: tail -1; RESULT line says NO-IMAGE/TIMEOUT). Nothing else depends on it.

## Summary of verdicts (for the report)
1 math SURVIVES; 2 engines FLAWED (minor: T-A5 status-2 conflation, floating point; report formula omits the factor
2 for odd |C|); 3 controls SURVIVES; 4 rows SURVIVES (all 20 recomputed, 0 failing); 5 open points FLAWED (record:
N3806 outside class; O3 never ran T-A5 rows; O4 = HiGHS only there); 6 literature SURVIVES (Turyn via Tan 2018 R2.6,
Kronecker R2.3; Turyn's own lemma number unread). New: all 7 T-A5 rows die on Z2 x Z(v/4), box 2 (exact).
- H100.tsv keys == worktree instances.csv keys for all 20 rows (0 mismatches).
- 21:52 finalising. Still running: Windows PID 24168 (qimg_h90copy.py --row N16859 --quot 2,64 --time 7200), capped by
  timeout 7300 (ends by ~23:32). Stop: taskkill //PID 24168 //T //F. Result: tail -1 qimg_N16859_2x64_long.out.
