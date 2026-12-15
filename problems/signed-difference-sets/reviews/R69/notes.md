# H98 refuter notes (2026-11-19)

Target: one-zero rule (T1411, SDS form) + O4's AJMP / rational-class route; rows N1333, N15178, N15206, N15235, N15237 (P3),
N12765, N15360, N15361 (AJMP).

## Derivation (my own, check 1)
D = G - Z - 2N, Z = {0}, P = G - 0 - N. Expand D D^(-1) = (v-2-4m)G + 1 + 2(N+N^(-1)) + 4 N N^(-1) = n + lam G.
So 4NN^(-1) + 2(N+N^(-1)) = (n-1) + mu G with mu = lam - v + 2 + 4m = lam + v - 2s (s = |P|-|N| > 0 wlog by D -> -D).
O4's drive.row_params uses mu = v - 2s + lam: same for z = 1.
Coefficient at g != 0: 4*#{..} + 2([g in N]+[-g in N]) = mu; mu = 0 mod 4 => N = -N (g of order 2: automatic).
Then N^2 + N = (n-1)/4 + (mu/4) G: PDS (v, m, mu/4 - 1, mu/4), lambda'-mu' = -1; chi(N) = (-1 +- sqrt n)/2.
Rows: N1333 n=61 mu=20; N15178 n=241 mu=200; N15206 n=193 mu=72; N15235/7 n=81 mu=8 PDS(243,22,1,2);
N12765 n=169 mu=56 PDS(225,56,13,14); N15360/1 n=169 mu=48 PDS(244,54,11,12).
Table (worktree instances.csv): all 8 open; N15234 (243,242,161,[3^5]) exists (BvLS PDS control).
Also open with z=1, same rule applies: N12763 [3,75], N12764 [5,45] (225,224,55); N15236 [3,3,27], N15239 [9,27].

## What ran (scripts in this folder)
- pdscore.py: groups, rational classes (units of exp G), exact class character sums |c| mu(d)/phi(d) (checked vs complex sums), direct PDS/SDS checks.
- brute.py: brute force over unions of rational classes (|N| = m, chi(N) in {r,s}); only pruning = rows fixed by the size
  composition. Controls: Paley (25,12,5,6) Z5^2 20 found, (49,24,11,12) Z7^2 70, (81,40,19,20) Z9^2 486 (all direct-verified);
  Z25, Z81, [3,27]: 0. Rows: [3,9,9] 1,414,140 subsets, 0 found (N15237); [3,3,3,9] 233,242,308 subsets (+4.39e9 skipped by
  fixed rows), 0 found (N15235) (brute_3339.out). Also 0 on [3,3,27], [9,27], [3,81], [243]; (225,56,13,14) on [15,15]
  (14.3M), [3,75], [5,45], [225]; (244,54,11,12) on [2,122], [244].
- dfs.py: interval-pruned DFS, same counts as brute on the controls; [3,9,9] 0 (104k nodes), [15,15] 0 (1.19M nodes).
  Background (started ~now): dfs_3339.out ([3,3,3,9] all), dfs_33333.out (BvLS control, first). Collect: tail the .out files.

## Findings (final unless marked)
F1 (check 1, SURVIVES, with a simplification). identity.py: complement identity checked on 80 random one-zero D; row
  parameters exact. mu = 4m - n + 1, so mu = 0 mod 4 <=> n = 1 mod 4. N = -N <=> D symmetric. The trace at 0
  (v D(0) = sum_chi chi(D) = s + (a - c) sqrt n = 0) gives: s != 0 => n square and sqrt n | s. This kills N1333, N15178,
  N15206 (n = 61, 241, 193 not squares; no exp-3 hypothesis needed) and N12765 (13 !| 112), N15360, N15361 (13 !| 135)
  with no AJMP and no search. Equivalently the PDS (225,56,13,14), (244,54,11,12) fail the SRG multiplicity integrality
  (f = 1512/13, 1647/13), and (81,20,4,5) etc. would be conference type (needs m = (v-1)/2). AJMP is never needed.
F2 (check 3, SURVIVES). rule.py over all k = v-1 rows of the worktree table: 54 exists rows (53 lam = -1, N15234) all pass;
  0 conflicts. bvls.py: (243,22,1,2) PDS from the ternary Golay [11,5] two-weight code (weights 0,6,9) gives
  SDS(243,242,161) in Z3^5 (direct check), char values {4,-5}; broken input (one class swapped) refused.
F3 (check 4, SURVIVES). N15237 [3,9,9]: brute force 1,414,140 unions, 0; DFS 0. N15235 [3,3,3,9]: brute force
  233,242,308 unions (+4.39e9 compositions excluded by the chi_0 row, kernel G[3]: 2a - 3b in {4,-5}), 0.
- 21:50 stopped dfs_33333 (BvLS DFS control, too slow in Python; the BvLS control is done by bvls.py instead).
  Running: dfs_3339.out (PID 13512, cap 2000 s from 21:41), Paley Z3^4 DFS first-mode control (PID 10752, output in the
  agent task file only; rerun `python dfs.py 3,3,3,3 40 4 -5 first 600` to repeat).
- Extra (not H98 rows): brute none on [3,3,27] (N15236), [9,27] (N15239), [3,81], [243] for (243,22,1,2);
  controls (81,40,19,20) and (81,20,1,6) on [3,3,9], (81,20,1,6) on [9,9]: brute and DFS agree (0).
F4 (check 2, SURVIVES). O4 eng/src/main.rs (orbsearch): X = 1 - D in {0,1,2}, autocorrelation of X = mu at g != 0 (same
  identity), monotone prune sound, reach tables exact, forced zero orbit {0}. jobs.py 'units' = all t coprime to exp G:
  the same orbits as my rational classes (68 / 50 / 35 / 8 / 6 orbits incl. {0} match my class counts 67/49/34/7/5).
  N15360/1 'nodes=0': no subset of sizes {1,1,1,60,60,60,60} / {1,2,60,60,120} sums to 54 (hand-checked).
  transfer-b eng/src/main.rs (packsearch, mult=242 zfirst): orbits {x,-x}; zero forced to {0} (only size-1 orbit);
  symmetry cut "first N orbit is a class rep" is sound (units fix 0 and map +-orbits to +-orbits; reps precede
  non-reps in the order). Not needed for any row once rationality is used.
F5 (check 5). Which argument each row needs: N1333, N15178, N15206, N12765, N15360, N15361: hand (trace), no AJMP, no
  search. N15235, N15237: N = -N + integral eigenvalues 4, -5 => rational (Galois) => exhaustive search over unions of
  rational classes (O4 units search; my brute + DFS). No uniqueness of the (243,22,1,2) graph used anywhere; AJMP allows
  these parameters and plays no role.
F6 (literature). AJMP 1994 abstract (corescholar.libraries.wright.edu/math/580): abelian PDS with lambda - mu = -1 are,
  up to complementation, Paley type or (243,22,1,2). He-Chen-Ge DCC 92 (2024) 2323-2340 (arXiv 2306.05631, ar5iv read):
  Lemma 3.1 PDS (lambda-mu=-1) => SDS (v, v-1, v-4k+4mu-2) (the converse direction); Lemma 3.2 = AJMP as "nontrivial
  regular abelian PDS"; Cor 3.10 gives (243,242,161). Necessity direction not in He-Chen-Ge, Gordon (ar5iv v1), He-Wu v2
  (their k = v-1 result is Thm 4.4, a mod 8 condition; Thm 4.7 C_p^m with p^m - k <= m). DGS 1971 Canad. J. Math 23:816-832
  (bibliographic record only; theorem text not opened) is the matrix-form source the card cites.
- 21:53 dfs_3339.out: [3,3,3,9] DFS complete, 37,927,191 nodes, 0 sols, 659 s: agrees with brute (F3 now two methods).
  Brute's skipped 4,388,227,935 = C(40,11) + 27 C(40,8) exactly (compositions b = 0, 1 killed by the chi_0 row, kernel G[3]).
- 21:58 Paley (81,40,19,20) Z3^4 DFS first-mode control: found 1 (22.6M nodes, 397 s), direct PDS check ok.
- Running: o4ctl.py (O4's orbsearch.exe on my own orbit files in ./o4in: N15234 positive, N15235/7/6/9, broken mu=12,
  m=23, non-partition); output in the agent task file; rerun `python o4ctl.py` to repeat (each run capped 600 s).
F7 (minor text errors, not affecting rows): inventory H125 says "N12765, N15360, N15361 by PDS orbit sizes": only N15360/1
  die by sizes; N12765 (sizes 2x4, 4x6, 8x24, 56 reachable) needed O4's 251,185-node search (or the trace argument).
  Coverage card T1411 (cards-tier2.md:137) "N15235 and N15237 can only get sets" is outdated by O4's units search.
Verdict draft: (1) SURVIVES (AJMP and exp-3 unnecessary), (2) SURVIVES, (3) SURVIVES, (4) SURVIVES all 8,
  (5) SURVIVES, (6) SURVIVES for AJMP/He-Chen-Ge statements; DGS text unread (extract only).
- Known k = v-1 objects (worktree objects/): O4 (5,4,-1) C5 and O5 (9,8,-1) C3xC3: zero translated to 0, minus sets
  {1,4} and {(1,1),(1,2),(2,1),(2,2)} are symmetric (n = 5, 9 = 1 mod 4), s = 0: rule passes them (by hand).
- Trace identity on the BvLS SDS (243,242,161) Z3^5: chi(D) = -9 (132 chars), +9 (110), s = 198, s + sum = 0 (numeric).
Literature opened: corescholar.libraries.wright.edu/math/580 (AJMP abstract, JCTA 67(1):116-125, doi 10.1016/0097-3165(94)90007-8);
  ar5iv 2306.05631 (He-Chen-Ge); ar5iv 2212.10630 (Gordon v1: no PDS link, Prop 2.2 (v,v-1,-1) from QR);
  arxiv.org/html/2608.22936v2 (He-Wu: Thm 4.4 k = v-1 mod 8, Cor 4.5, Thm 4.7; no symmetric/skew, no AJMP);
  Cambridge page of DGS II (extract only; CJM 23(5):816-832, doi 10.4153/CJM-1971-091-x);
  en.wikipedia.org/wiki/Strongly_regular_graph (multiplicity integrality, conference graphs).
  Searched, not found: a source stating the SDS-form necessity (one zero => symmetric/skew minus set); Ma survey text
  (DCC 4 (1994) 221-261) not opened.
- o4ctl.py (O4's orbsearch.exe on my orbit files): N15234 set (240 nodes, direct SDS (243,242,161) ok); N15235 none
  472,696 nodes; N15237 none 61; N15236 none 43; N15239 none 19 (all = O4's logs). Broken: non-partition refused
  (panic), m = 23 none; mu = 12 run killed (slow, no set by ~5 min). o4ctl2.py: (25,24,-1) Z5^2 units: mu = 24 set
  (direct ok), mu = 20 / 28 none.
- 22:00 nothing of mine running. Next: final report (verdict SURVIVES on all six checks).
