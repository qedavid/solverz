# H95 refuter notes (F3 block MILP), 2026-11-19

Scripts here; read-only elsewhere. Report = final reply.

## Log
- Read report.md, fibre-rules.md, handoff.md, blockmilp.py, fibre.py, rows.py, rowstruct.py, bcheck.py.
- 25 rows of rows/H95.tsv match worktree instances.csv (keys, status open).
- Finding (engine, minor): scipy 1.17.1 `_linprog_highs.py:41` maps HiGHS kModelError to status 2, the same code as
  kInfeasible; blockmilp.py:261 reads status 2 as infeasible without looking at res.message.
- Plan: (a) own exact DFS engine in Rust (std only) `towerdfs/`: classes x (fibre, root), exact coset-sum checks at every
  subgroup of the dual as it completes, first-use order on plain fibres (not the k-order), translation fix on basis
  classes; (b) plug known sets into blockmilp's own rows (`modelcheck.py`); (c) rerun HiGHS to read messages.
- Built `towerdfs/` (Rust, std only) and `drv.py` (own row parameters: m, s, U/V split, self-conjugacy, taus).
- checkset: all 134 known rigid sets (127 sets.tsv ids + objects O21, O22, O62, O100, ...) ACCEPTED by towerdfs's
  checks in normal form (translation fixing basis roots, plain fibres first-use order, D negated if sum < 0):
  `checkset.jsonl`.
- Full-group DFS too weak: N6191 (exists, [9,18]) CUT at 120 s per tau (`ctl_search.jsonl`).
- Added quotient mode (`mult=|W|`, values in [-|W|,|W|]) and `qdrv.py` (all quotient types mu <= lambda).
  N8744: quotient Z16 x Z2 (W = 2) NONE, exhaustive, 1.47M nodes, 14.8 s (`q_test.jsonl`); all smaller quotients QFEAS.
- modelcheck (check 3): all 134 known rigid sets satisfy every row of F3's own program (blockmilp.build with
  USE_B = True, PUSH = 1; 162,318 rows, 123,698 with integer slacks) in F3's normal form (basis shifts 0, special
  fibre 0, plain fibres by k descending): `modelcheck.jsonl`. 0 failures.
- Running: qdrv on the 25 rows (q25a.jsonl: 192/320 rows; q25b.jsonl: 384/405 rows), cap 300 s per quotient;
  resumable? no (appends; rerun only missing ids). Collect: python -c over q25*.jsonl, first NONE per (id, tau).
- q25a so far (joint quotient DFS, exhaustive NONE): N8744, N8748, N8788, N8792, N8843, N8847, N27086 at Z16 x Z2
  (W = 2); N9050 at Z8 x Z2 x Z2 (W = 2, 0.8 s). N8810, N8814: every quotient up to order 32 QFEAS (obstruction only
  at the full group). N27087: all quotients QFEAS so far.
- Added a second exact method: `supports` mode (per-fibre enumeration by support, translation per fibre) + exact cover
  (`sup.py`, exe in target3). N8744 at Z16 x Z2: NONE (64 / 36 supports, no cover), agrees.
- Slip: for ~3 min a 3rd thread ran (sup_test while q25a, q25b ran); stopped.
- Written `rehighs.py` (rerun F3's program, record HiGHS's message: kInfeasible vs kModelError), `qctl.py` (quotient
  controls on rows with known sets: never NONE). Run when a slot is free.
- Soundness of the quotient kill (my argument): pushforward of D to (U/W) x V has values in [-|W|, |W|], the same
  spectrum on characters trivial on W (one fibre, m*root), coset sums bounded by |B-perp|*|W|, sum |g| <= k; only the
  type of U/W matters. Joint DFS and supports+cover both implement this.

## Check 1 (mathematics) — draft verdict SURVIVES
Re-derived: (i) Turyn's lemma gives m | chi(D) for every nontrivial chi of G (needs every prime of m self-conjugate
mod exp G); chi(D)/m is a root of unity (Kronecker). (ii) For chi != 1 on U, A_chi = sum_c f^_c(chi)[c] in Z[zeta_d][V]:
inversion over V and gcd(m,|V|) = 1 give A_chi/m in Z[zeta_d][V] with E E* = 1; summing |sigma(e_c)|^2 over Galois and
AM-GM on norms leaves exactly one nonzero coefficient, a root of unity in Q(zeta_d) (= +-zeta_d^u, d odd; zeta_d^u,
d even). Galois-equivariance puts a whole class (cyclic subgroup) on one fibre. (iii) chi = 1: all t_c = s/|V| mod m;
B = (A - tau0 V)/m has psi(B) roots of unity, so sum_c (b_c - b_{c+g})^2 = 2 for g != 0; counting level sets
(sum |L|^2 = (w-1)^2 + 1) forces B = jV +- [c0]: t = (tau,..,tau,tau+delta m), delta = +-1. (iv) Inversion on U gives
the fibre formula with Ramanujan sums. (v) s >= 0 is WLOG (D -> -D). V's group structure plays no role (fibres are
labels). Rows: class rows, fibre rows (divided by g = gcd(m,|U|); t_c = 0 mod g is necessary, so build() = None ->
"infeasible" is right), Parseval (true at P*N = 0), k-order on plain fibres + translation fix on basis classes (compatible:
translate first, then permute), rule B (trace argument: Tr Z[zeta_{p^j}] in pZ for j >= 2, Tr(alpha) = -alpha mod pi
for j = 1), PUSH rows (coset sums of the fibre rows). Hypotheses: rigid; U a p-group and t_c = 0 mod p^a for B rows;
B-row slack bound |w| <= 40 must exceed (p-1)#Omega1-points/p + 1 (true here: <= p^a + 1 <= 17; false in general for
m >= 41, e.g. m = 49 rank >= 3).
- q25a stopped by me after N27087 (to keep 2 threads); N27090, N27091 not reached by the joint DFS.
- sup25 (supports + cover): N45734, N45749 NONE at Z9 x Z3 (W = 3) in seconds (7 classes, 120 / 120 supports).
  Hand reason (my own, = rule B pigeonhole): every B of order 27 in the dual Z9 x Z9 contains all 4 points of Omega_1;
  t/9 = (2,1,1,1,1) resp. (1,2,2,2,2) are all nonzero mod 3, so each of 5 fibres needs one of 4 points.
- TODO: sup N27090:16x2; qctl controls; rehighs.
- q25b (joint quotient DFS): N40204, N40208, N40213, N40219, N40223 NONE at Z16 x Z2 (W = 4), ~2.85M nodes, 71-86 s each.
- sup25: N27087 at Z8 x Z4 (W = 2): supports CUT at 300 s (1024 / 1008 supports listed, no cover among them).

## Check 2 (engine) — draft: SURVIVES with two minor flaws
- blockmilp.py:261 status 2 = infeasible; scipy also returns 2 for HiGHS kModelError (scipy/_linprog_highs.py:41).
  The runs store no res.message, so the files cannot tell them apart (rehighs.py records it).
- blockmilp.py:144 slack bound 40 on B-row slacks: valid only while p^a <= ~39 (fine for all 25 rows: <= 17).
- No missing variable: signs (1,) for even d is right (-zeta_d^u = zeta_d^(u+d/2)); basis classes fixed to u = 0 is a
  valid translation normal form; k-order rows valid; build() None (t_c not = 0 mod gcd(m,|U|)) is a valid kill; time
  limit (status 1) is read as cut, solver points are rebuilt and checked exactly.
## Check 3 (controls) — draft SURVIVES: modelcheck 134/134 known rigid sets satisfy every row (USE_B, PUSH = 1).
- q25b done: N40228, N41149, N41153, N41158, N41239 NONE at Z16 x Z2 (W = 4) too. 20 of 25 rows now NONE by my engines.
- Running: q25c (N27090, joint, maxo 32) then qctl (controls, cap 10 s, maxo 32) -> q25c.jsonl, qctl.jsonl.
- q25c: N27090 NONE at Z16 x Z2 (W = 2), 19.8 s.
- sup25: N27087 NONE at Z8 x Z2 x Z2 (W = 2): complete per-fibre enumeration (2048 / 2032 supports, 19.6M / 8.4M
  functions), no exact cover. sup25 stopped after that (I replaced its full-group runs by the B-first tower below).
- qctl so far: 0 NONE (QFEAS 520+, CUT 16) on proper quotients of rows with known sets; no control has a Z16 quotient
  (no known rigid set has exp(U_2) >= 16), so pyq.py (pure Python) re-checks the Z16 x Z2 kills.
- Added BFIRST env (towerdfs target4): DFS completes first a subgroup of the dual of that order with largest exponent.
- Running pyq_runs.sh -> pyq.log (12 quotient problems, pure Python).
- pyq (pure Python, no k bound, no symmetry): NONE for Z16 x Z2 with (m,t0,tau,nV,W) = (8,8,16,3,2), (8,24,16,3,2),
  (8,40,32,3,2), (8,8,16,5,2), (8,8,16,3,4), (8,24,16,3,4), (8,104,112,3,4), (16,80,64,3,4) and Z9 x Z3 (9,18,9,5,3),
  (9,9,18,5,3); support counts match towerdfs (64/36 for N8744).
- sup26: N27091 NONE at Z8 x Z4 (W = 2), complete (1024 / 1008 supports, 10.1M / 4.3M functions). N27087 has the same
  Z8 x Z4 quotient problem (same parameters), so it is killed there too (its own sup25 run was cut just short).
- Running: B-first full search (BFIRST=32, target4) on N8810, N8814 -> full_bf.jsonl, cap 1500 s each.

## Literature (opened)
- He, Wu, arXiv:2608.22936 v2 (2026): SDS character criterion, Thm 3.2 (v_p(n) even under self-conjugacy, Turyn [10]);
  no block/coset structure, no rows of order 192/320/384/405.
- Arasu, Gordon, Zhang, arXiv:1908.08447 (ar5iv): Thm 2.1 = the self-conjugacy divisibility (Lander/Jungnickel form);
  no coset lemma. Turyn 1965 PJM 15 pp. 319-346 PDF opened but not readable by my tools (scanned); the project's
  library note (scratch/library/coverage/tier1-summary.md:90-92) cites Lemma 8-9, Thm 10-12 (pp. 337-345) for n = N^2
  on Z_N^2. Not verified by me. Exponent bounds: project note D14x says Ma-Schmidt/Turyn forms need D >= 0 (not SDS).

## For the user (not pursued)
- The 23 kills found here are quotient kills: Z16 x Z2 (W = 2 or 4; 9 classes) for 18 rows, Z8 x Z2 x Z2 (W = 2;
  N9050, N27087), Z8 x Z4 (W = 2; N27087, N27091), Z9 x Z3 (W = 3; N45734, N45749 = rule-B pigeonhole by hand).
  These are small finite statements (decide-sized) and look like better Lean targets than the full MILP.
- No known rigid set has exp(U_2) >= 16; every exp-16 row here dies at Z16 x Z2. An exponent-type lemma for SDS at
  m = 8 (W <= 4) may be behind it.
- pyq: Z8 x Z2 x Z2 (8,56,48,3,2) NONE (29 / 213 supports): N9050 confirmed in pure Python.
- full_bf: N8810 B-first full search CUT at 1500 s (63.1M nodes); N8814 running until ~19:03 (full_bf.jsonl).
- pyq last run (Z8 x Z2 x Z2, 5 fibres, N27087) stopped by me after 20 min (Python cover too slow); N27087 rests on towerdfs (two quotients).
- rehighs (PUSH = 1): N27090, N45734, N8744, N8810 (43.6 s), N8814 (38.9 s): "model_status is Infeasible" (HiGHS
  status 8), not kModelError. N9050: time limit at 60 s (F3's own runs: infeasible 43.2 s once, cut at 75 s and 150 s).
- full_bf: N8814 B-first full search CUT at 1500 s (41.2M nodes). Nothing running now (19:02).

## Final state
- 23 of 25 rows `none` by my exact engines (quotient kills, integers); N8810, N8814 rest on HiGHS only (every quotient
  of order <= 32 feasible; full searches cut). Controls: checkset 134/134, modelcheck 134/134, qctl 682 runs 0 NONE.
- Report delivered as the final reply (SubagentHandback).
