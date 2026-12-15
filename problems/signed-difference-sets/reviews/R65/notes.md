# H93 refuter notes (2026-11-19)
Target: F1's Theorem G + inertia descent; 14 rows (scratch/handover/rows/H93.tsv).
Scripts here; read-only elsewhere. 2 threads, nice -n 10.

## Plan
1. math re-derivation (hand) -> findings below
2. own rule scan over instances.csv + exists rows / objects controls
3. structure statement (eta, z) tested on every known set of shape Z_p x K, n = p^a
4. N36167: independent (121,40,13) search in Z_11^2
5. N4042: independent search (own code)
6. literature

## Findings (appended as final)

### F-A (final) Theorem G re-derived by hand: holds
- Kronecker: a = chi(D) != 0 (|a|^2 = n); sigma_t in the decomposition group of every p | n fixes every prime above p in Q(zeta_d),
  so (sigma_t a) = (a); |sigma_s sigma_t a|^2 = sigma_s sigma_t(n) = n (abelian, conj commutes): unit with all conjugates of
  modulus 1 -> root of unity. Trivial chi: s^2 = n + lam v gives chi_0(E_t) = 1. D^(t) = E_t D: pure algebra (D* D = n + lam G, G D^(t) = sG).
- Denominators: n E_t in Z[G]; v E_t in Z[G] by Fourier inversion (character values algebraic integers) -> gcd(v,n) E_t in Z[G].
- Channels: psi-part E^psi in Z[zeta_d][G_V] needs gcd(V, n) = 1 ((1/n)O cap (1/V)O = O); Parseval at every Galois conjugate
  gives sum_w Tr|c_w|^2 = phi(d), AM-GM -> one w, c_w a root of unity in Q(zeta_d) = +-zeta_d^i. Same w on the Galois class.
- Imprecision (no effect on the 14 rows): "E_t = sum_{d|U} eta_d x_d e_d" is right only for cyclic G_U; for non-cyclic G_U
  the sum runs over the rational idempotents (cyclic quotients of G_U), one sign and translation each.
- "t need not be 1 on U": right; channel psi^t (after t on V) = unit * translate of channel psi; Tan's Thm 3.4 is t = 1 mod u.
- Control (ctl_sets.py -> ctl_sets.log): 544 distinct known sets (all objects/ in worktree+main, rounds' sets.tsv):
  F F* = n^2 and n D^(t) = F D for up to 6 t in T: 544/544; channel structure (one root of unity of order | 2 ord psi times one
  element of G_V, every psi of G_U) on all 456 with gcd(v,n) > 1 and T != 1, incl. non-cyclic: 456/456.

### F-B (final) inertia descent re-derived by hand: holds; hypotheses
- tau = (a,y) -> (g a, y) is t = g mod p, t = 1 mod exp K: in D_p (j = 0), so in T (n = p^a has one prime).
- E_tau = eta_1 x_1 e_1 + eta_p x_p e_p (channels of Z_p); R = D e_p, so R^(tau) = eta x_p R; the Z_p-part of x_p is removed by a
  Z_p-translation (needs g != 1 mod p: p odd); K-part z stays. (p-1) z = 0 from tau^(p-1) = 1 and chi(R) != 0 for chi nontrivial on Z_p.
- chi(D) = G(rho, psi) chi_K(f) (rho != 1), -p chi_K(f) (rho = 1), rho = eta chi_K(z); f = R(1,.) in (1/p)Z[K] in general.
- eta = +1: rho(chi_K trivial) = 1 -> (p sum f)^2 = p^a, impossible for a odd (sum f in (1/p)Z; the argument still works).
- eta = -1, ord z odd: sum_{j<p-1} (-1)^j z^j = 0 because p-1 is a multiple of 2 ord z (CRT on j mod 2, j mod ord z):
  R(0,.) = 0, c = p A, A in {0,+-1}^K, f integer, f in {0,+-1}, supp f disjoint from supp A + <z>, f f* = n/p (rho != 1 always).
  A A* = n/p^2 + (lam/p) K. a = 1 & |K| > 1: identity coeff (1+lam)/p and off-identity lam/p both integers: impossible. Sound.
- gcd(p-1, exp K) odd <=> every z with (p-1)z = 0 has odd order. Correct.
- Needed hypotheses: p odd prime, p || v (Sylow-p = Z_p), n = p^a, |K| > 1 (for the a = 1 kill), G abelian. All checked in the rule.
- Controls: statement found (translation, eta, z) on all 5 distinct known sets of the shape (O108 = N212, O214 = N5644, O447 = N19854,
  O505 = N36168, O513 = N44181), z = 0 in all; eta = -1 with fibre over 0 = c/p on the 4 with a odd.

### F-C (final) rule implementation: independent re-implementation agrees on all 70,543 rows
- rule_scan.py (my code, my derivation) vs F1 inertia_scan.rule: 1 disagreement, N43071 (F1 says none via table lookup
  A = N3898 none; mine says descend: I do not use lookups). Not an H93 row. 63 open rows killed by the rule (a1/size), incl. all 12
  rule-based H93 rows. No exists row and no row with a known object (objects/) is killed. 24 table-none rows agree (7 a1, 17 size).
- Small rows killed by the a = 1 rule checked exhaustively without theory (small_exhaust.py): SDS(21,9,2) and SDS(21,16,9)
  on Z_21: 0 sets (125,970 and 15,504 candidates); harness finds SDS(7,6,-1) (6).
- Negative controls (neg_ctl.py): a flipped or moved entry in N212/N5644 fails is_sds, Theorem G test and the inertia test.
- Paley fix: v == p returns None (both implementations). p^2 | v, p = 2, n not a prime power: None.

### F-D (final) per-row arithmetic (hand + rule_scan.py)
- D2 rows, a = 1: s^2 = n + lam v is a square for all 11 (s = 37,296,139,278,151,302,157,314,163,326,71); K = Z_3^2 (N30021,
  N30261), Z_3 (p = 139,151,157,163), Z_7 (N69993, p = 71); gcd(p-1, exp K) = 3,3,3,3,3,7: odd. Kill = a = 1 branch. SURVIVES.
- N44187 (399,357,14): p = 7, K = Z_57, a = 3, gcd(6,57) = 3; s = 77, s_A = 11 > k_A = 9; also k_A + n/p = 58 > 57. SURVIVES.
- N36167 (363,282,39) on Z_3 x Z_11^2: a = 5, gcd(2,11) = 1 so z = 0; s = 120, s_A = 40 = k_A: A an ordinary
  (121,40,13) DS in Z_11^2. n36167_indep.py: all C(24,8) = 735,471 unions of 3-orbits, character test: 0; control on Z_121: 88
  (= 4 inequivalent cyclic classes x 22 fixed translates; Baumert/Hall: 4 classes). Second engine agrees. Multiplier 3: second
  multiplier thm (n1 = 27 > 13, gcd(27,121) = 1); fixed translate since gcd(121,40) = 1. Lander 1983 Ch. 5 lists (121,40,13) in Z_11^2
  as nonexistent (exercise; library note books/Lander_1983...md l. 624).

### F-E (final) literature and credit (searches 2026-11-19)
- Channel structure of Theorem G = Tan 2018 Thm 3.4 (arXiv:1610.01914v4, pp. 6-8; local text scratch/library/coverage/validation/tan2018.txt
  l. 346-373) applied per channel: Tan's X^(t) = sum sigma_t(X_g) g^t (l. 79-82) acts on the coefficients too, and Thm 3.4 has NO
  hypothesis t = 1 mod u. So "t need not be 1 on U" is in Tan as printed; new only relative to how the join used it (t = 1 mod u).
  Tan credits Arasu-Ma (Nonexistence of CW(110,100), DCC 62 (2012), Thm 3.3) for the cyclic case (tan2018.txt l. 288-292, 1293).
- Character level (chi(D^(t)) = root of unity * chi(D) for t in the intersection of decomposition groups): classical; Yamamoto 1963
  (Pacific J. Math. 13, 337-352, "decomposition field of a difference set"; PDF found at msp.org, not openable here), Schmidt 2005
  Lemma 2.3(c) (library note papers/L66.md; paper not opened by me).
- Inertia descent (D = P_p A + twisted u B on Z_p x K, n = p^a): not found in print (3 searches). Related, different: Miller 2025
  arXiv:2511.10231 (opened abstract+HTML): Thm 1, t = 1 + p^(e-1) mod p^e, e >= 2, t = 1 on H, not a multiplier of a 0/1 DS.
  For 0/1 sets the descent forces B = 0 (alternating signs), i.e. a case of Lander's conjecture (cyclic Sylow p, p | n), known for
  n = p^a by Leung-Ma-Schmidt, Trans. AMS 356 (2004) (listing seen in search, page 403: not opened). For SDS the conjecture fails
  (N212, N5644), and the descent is the SDS replacement.
- (121,40,13) in Z_11^2: Lander 1983 Ch. 5 problems (library note); Hall/Baumert: 4 inequivalent cyclic sets (matches my 88 = 4 x 22).

## Running: nothing (both N4042 runs finished 2026-11-19; earlier entry kept for the record)
- n4042_indep.py -> n4042_indep.log (DFS, all 36 Z, ~20 s per Z; done when the log has a TOTAL line)
- n4042_char.py -> n4042_char.log (no-pruning character scan of all C(40,7) M for one Z, planted test first)
  Both 1 thread, nice 10, timeouts 7200 s / 5400 s. Collect: read the two logs; if a run died, rerun the same command from this folder.

### F-F (final) For the researcher / user (draft items)
- Credit: cite Tan 2018 Thm 3.4 (+ Arasu-Ma 2012 Thm 3.3, cyclic) for the channel part of Theorem G; drop "t need not be 1 on U"
  as a novelty (it is in Tan as printed). Theorem G's group-level packaging (E_t, denominators | gcd(v,n)) is a 3-line consequence.
- Imprecision: descent.md section 1 channel sum over d | U is for cyclic G_U only; general G_U: one term per cyclic quotient.
- Positive control for the inertia statement stays thin (5 distinct sets, all z = 0); no z != 0 example exists in the data.
- Idea (not checked, not pursued): the converse with z != 0 (D(g^j,y) = A(y) + (-1)^j B(y - jz), supp B disjoint from supp A + <z>)
  should also give SDS; a source of z != 0 test cases.

### F-G (final) N4042 (133,121,44) on Z_133: reduction re-derived, two searches agree
- T = <11> (11 = Frobenius of 11; 11 mod 19 in <7 mod 19> = {1,7,11}); |<11>| = 3 odd -> eta = +1 on both channels; 10 = t-1
  invertible mod 133 -> translate so E_11 = h e_1 + e_7. Contraction c19: c19(y) = c19(11y - h) and c19(11y) = c19(y) mod 7
  -> h != 0 forces c19 constant mod 7: sum = 19r + 7B = +-77 gives r = 0, then sum c^2 = 385 not in 49Z. So h = 0, D 11-invariant.
- mod 2: Z planar (133,12,1) (n odd, lam even); WLOG s = 77 (D -> -D): |M| = 22 = 1 mod 3 so 0 in M; my expansion gives
  2MM* + ZM* + MZ* = 33 + 11G, i.e. 11 off 0 (all terms >= 0: pruning sound).
- n4042_indep.py (own code): 36 planar 11-invariant Z (full C(44,4) enumeration), one orbit of the unit group (108 units,
  36 images); planted targets found 3/3; all 36 Z: 12,350,592 nodes, 0 solutions (node count equals orb.rs: same pruning).
- n4042_char.py: no pruning, all C(40,7) = 18,643,560 M for one Z by |chi(Z) + 2chi(M)|^2 = 77 at all 132 characters;
  planted target found (336 s); Z (1,8,9,40): 18,643,560 M, 0 solutions (305 s). Third method, no pruning: agrees.

## Verdict (final): SURVIVES on all six checks; no row fails. Credit correction (Tan Thm 3.4) for the report.
