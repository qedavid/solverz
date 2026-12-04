# Refuter report: E1, E2, E4 of scratch/crosstables2/theorems-beyond.md (2026-11-28)

Target: three new claims in `scratch/crosstables2/theorems-beyond.md` §2 (an agent's unreviewed reasoning), all built on the
slice lemma C69 (`claims/C69.md`; `papers/P2/sections/results.tex` thm:slice, cor:ruleP; Lean `Slice.slice_congr`).
Scripts: `scratch/refuter/beyond/*.py` (this folder). A predecessor run left no report; this one starts from scratch.

## Restatement

- (S_h) a: Z_p x V -> Z[zeta_h], V finite abelian, with sum_x a(x+d) conj a(x) = n[d=0] + mu (n, mu rational integers),
  p | n, p^2 does not divide n, p does not divide h|V|. Claim: |V| sum_y a_i(y+g) conj a_j(y) == z_i conj z_j mod p Z[zeta_h].
- (E) energy rule: some slice j has energy E_j = sum_y |a_j(y)|^2 (or a Galois conjugate of it) >= p/2.
- E1: no group-invariant Butson BH(G,h) (G abelian, first row X in Z[zeta_h][G], entries h-th roots of unity, X X* = |G|)
  if some prime p has p || |G|, p does not divide h, p^2 > 2|G|; same for almost h-ary nearly perfect sequences of
  type -1 (one zero entry, X X* = v - G).
- E2: no abelian (u, n, u, u/n) RDS (|G| = un, |N| = n, k = u, lambda = u/n) if some prime p has p || u, p^2 > 2u, and N is
  not a p-group.
- E4: no abelian (v,k,lambda) DS with p || n = k - lambda, p || v and v < p^2.

Ambiguity: "p || |G|" in E1 includes G = Z_p (V trivial). The natural reading includes it; tested below.

## F1 (serious, E1 near-Butson clause and rule (E) as stated): REFUTED for V trivial (v = p)

The energy rule (E) "some slice has energy >= p/2" and E1's clause "no almost m-ary nearly perfect sequence of type -1
when p || v, p does not divide m, p^2 > 2v" both include |V| = 1 (v = p). There the proof's last step ("chi(a) = 0 for chi
nontrivial on V") has no chi to use, and the statements are false: the Legendre sequence X = sum_{x != 0} (x/p)[x] on Z_p
(one zero, values +-1) has X X* = p - Z_p (Jacobsthal: sum_x (x/p)((x+d)/p) = -1 for d != 0), so it is an almost binary
nearly perfect sequence of type -1 with p || v = p, p does not divide m = 2, p^2 > 2p for every odd p; every slice (a single
point) has energy <= 1 < p/2. Checked for p = 3..31 by `legendre.py`. Fix: require |V| >= 2, i.e. v != p (v has a prime
factor other than p). With |V| >= 2 the zero-carrying slice is not constant, and the argument goes through.
For Butson matrices the case G = Z_p is still true, but not by this proof: Duc-Schmidt (L250 Result 1.5, prime-power
cyclic case) gives BH(Z_p, h) iff p | h. So E1 for BH is correct as stated, with |G| = p covered by that citation.

## F2 (serious, E4): true but vacuous; not a partial Lander's conjecture

E4's hypotheses "p || n and p | v" are never met by difference set parameters, in any group: from k(k-1) = lambda(v-1),
k^2 = lambda v + n, so p | v and p | n give p | k; then n(v-1) = k(v-k) has p^2 | k(v-k) while p does not divide v-1, so
p^2 | n. Hence p | gcd(v,n) always forces p^2 | n, and the slice lemma (which needs p || n) never applies to a genuine
difference set. Brute force over all (v,k,lambda) with v <= 4000 and every prime p | gcd(v,n): 3930 pairs, none with
p || n (`e4_vacuous.py`); `e4_params.py` finds 0 parameter sets in E4's range for v <= 3000. E4 is a tautology of the
parameter equations (no abelian group, no v < p^2, no slice lemma needed), and says nothing about Lander's Conjecture 6.3
(Lander 1983, p. 224, which is about p | gcd(v,n), where p^2 | n automatically). The slice step itself is correct
(c_j(g) == k_j mod p and 0 <= c_j(g) <= k_j < p force full or empty slices), so nothing is false; the content is nil.
Verdict for E4: FLAWED (the claimed consequence is empty). Record nothing; do not spend Lean on it.

## F3 (serious for E1's value and credit): the bound p^2 > 2|G| is superfluous for Butson, and the stronger theorem is already public

E1's proof is correct (F5), but for Butson matrices the energy step is not needed. Let a: Z_p x V -> mu_h be a BH(G,h),
p || |G|, p unramified in Q(zeta_h) (p does not divide h; for p = 2 also h = 2 mod 4 is fine, mu_h = +-mu_{h/2}).
(B) The slice sums z_j form a perfect sequence on Z_p: sum_j z_{j+i} conj z_j = sum_{g in V} c(i,g) = |G|[i=0], and
|sum_j z_j|^2 = |G|. For a prime P of Z[zeta_h] above p, in F[Z_p] = F[u]/(u^p) (F = Z[zeta_h]/P, u = t - 1) the images
Z = sum z_j t^j and Z# = sum conj(z_j) t^-j satisfy Z Z# = 0, so val_u(Z) + val_u(Z#) >= p; exactly one of sum z_j,
conj(sum z_j) lies in P (v_P(|G|) = 1), so one of Z, Z# has valuation 0 and the other is 0: all z_j in P or all
conj z_j in P. Either way |z_j|^2 in P for every P above p, so |z_j|^2 = 0 mod p.
(C) (S_h) at i = j, g = 0 gives |V| E_j = |V|^2 == |z_j|^2 == 0 mod p, so p | |V|: contradiction.
So: no BH(G,h) whenever some prime p || |G| is unramified in Q(zeta_h), with no size condition and V trivial allowed. This
proves Do Duc's Conjecture 3.1(i) (L250 p. 11) for every prime p || n and all of 3.1(ii) (2 || n needs 4 | h).
Checks (`bh_brute.py`, logs `bh_brute_small.log`, `bh_brute_mid.log`): exhaustive circulant/group-invariant searches find
BH(Z_6,h), h <= 26, only for h = 12, 24; BH(Z_2,8) found, BH(Z_2,h) none for h in {2,3,5,6,7,9,10}; BH(Z_3,6) found,
none for h in {2,4,5,8,10}; none for BH(Z_7, 6|10|12), BH(Z_12,4), BH(Z_2 x Z_6,4), BH(Z_10, 4|6|8), BH(Z_14,4); controls
BH(Z_4,2), BH(Z_4,4), BH(Z_2^2,4), BH(Z_3,3), BH(Z_6,12) found. Hiranandani-Schlenker's Table 1 (L234 p. 7) agrees,
e.g. BH(Z_12,8) marked "0" with no known obstruction, which (B)+(C) excludes. On perfect Z[i]-arrays (mu = 0) with 5 || n,
(B) and (C) hold on all 160 sequences on Z_5 and all 1120 arrays on Z_5 x Z_2 found (`strong_check.py 5 3`).
Literature: a public, unreviewed repository github.com/acprk/butson-hadamard-prime-once (README read 2026-11-28; Lean,
Claude agents, local build dated 2026-10-09) states exactly this theorem ("Theorem S'": p || |G|, p unramified in
Q(zeta_h) => no BH(G,h)), with the proof idea "a prime above p forces all coefficients of each partial evaluation into one
prime; Parseval on a single coset", claims 2323 of Duc's 2687 open pairs, and a Corollary R containing Leung-Schmidt-Zhang
Sect. 6. So E1 (and E2, F4) are weaker than an already public claim; credit cannot be ours for the Butson statement.
Not for near-Butson: there sum a = 0, the contraction is not perfect and (B) fails, so the energy form is still needed.

## F4 (moderate, E2): the fold is right; the claimed reach of LSZ's families is overstated

Checked: an abelian (u, n, u, u/n) RDS R (|G| = un, |N| = n) meets every N-coset once (the contraction rho(R) has
rho(R) rho(R)^(-1) = u G/N: nonnegative integer coefficients with sum u and sum of squares u, so all 0 or 1); for a character tau nontrivial on N,
X = sum_{r in R} tau(r)[r + N] has X X* = u[0] (coset N: u; other cosets: lambda sum_{g in c} tau(g) = 0). If N is not a
p-group, the p'-part of any extension of a character of N of prime order q != p is again nontrivial on N, so
ord tau can be taken prime to p; if N is a p-group no such tau exists. With u = p is impossible (n | u, n >= 2 forces
N = Z_p). So E2 follows from E1 with |V| >= 2. Sanity: (12,3,12,4), Feng's (p(p+1),p,p(p+1),p+1) and
Davis-Jedwab-Mowbray's (p^2t(p+1), p+1, ...) have no prime p || u with N not a p-group: not excluded.
Overstatements in theorems-beyond.md §2: (i) Result 7.1(b), Thm 7.4(c), Cor 7.7(3) of L267 (pp. 23-25) have p^c resp. p^d
with any exponent >= 1; E2 needs p || u, so it cuts only the exponent-1 subfamily to finite ranges (p < 4*2^a3^b,
< 6*2^a3^b, < 8*2^a3^b5^c: arithmetic checked); exponents >= 2 are untouched. (ii) E2 as stated settles none of the 13
cases LSZ leave open in Tables 1-3 (n <= 100; `e2_tables.py`), because p^2 <= 2u in all of them. It does settle the
leftovers n = 4*73 of Thm 7.3(b) ((584,292,584,2)) and pb = 73 of Thm 7.8(a) ((584,146,584,4)): 73^2 > 1168.
Corrected/stronger statement (via F3): no abelian (u, n, u, u/n) RDS when some prime p || u and N is not a p-group (any
size). That settles 8 of the 13 open table cases: (48,24,48,2), (192,96,192,2), (39,13,39,3), (117,39,117,3),
(48,12,48,4), (80,20,80,4), (192,48,192,4), (320,80,320,4); and for m = p prime, p not dividing n, it excludes every
abelian (pn, n, pn, p) RDS (LSZ Cor. 6.3 only gives p <= max{4n^4, 2n^2 - 1}). This rests on F3's argument, which needs
its own review and Lean; the public repository cited in F3 claims a Corollary R covering LSZ Sect. 6.

## F5 (check, S_h and rule E): the proof steps hold for |V| >= 2; numerical tests agree

Steps checked against results.tex thm:slice: (1) sum_j A_{j+i} B_j = n[i=0] + mu sum_g psi(g) = n[i=0] == 0 (psi != 1);
(2) Frobenius in k[Z_p] is valid for any commutative ring of characteristic p, coefficients in Z[zeta_h] change nothing;
(3) exclusivity: sum_j A_j = chi(b) mod P and sum_j B_j = conj(chi(b)) mod P; if both lie in P then n = chi(b) conj chi(b)
lies in P^2 whether or not P = conj P, impossible as p is unramified in Q(zeta_{lcm(h,|V|)}); no self-conjugacy used;
(4) Fourier inversion over V, then intersect over all P above p (unramified) to get the congruence mod p Z[zeta_h].
Rule E: |V|(c_j(g) - E_j) in pZ[zeta_h], |sigma(E_j - c_j(g))| <= 2 sigma(E_j) < p for every embedding, so the norm of
(E_j - c_j(g))/p is 0; Cauchy-Schwarz equality makes every slice constant on V, so chi(a) = 0 for chi nontrivial on V,
against |chi(a)|^2 = n != 0. Needs |V| >= 2 (F1) and strict E_j < p/2. Minor: "p || n" needs n rational, or read as
v_P(n) = 1 for all P above p when mu is an irrational real cyclotomic integer.
Numerics (`slice_h_z5z2.py`, p = 5 split in Z[i], V = Z_2, entries |Re|,|Im| <= 3 for s = a0 + a1, d = a0 - a1): 8480
objects a: Z_5 x Z_2 -> Z[i] with flat spectrum and 5 || n (n in {5, 10, 45, ...}), 0 violations of S_h over all i, j, g,
0 failures of rule E; the control that drops the conjugate (`slice_h_z5z2_broken.py`) gives 30560 violations on the
R = 2 set. Over Z[w] (`slice_h_eis.py`, p = 7 split, p = 5 inert) the small alphabets gave no objects (inconclusive).
Near-Butson clause with |V| >= 2 (`nps_brute.py`, log `nps_brute.log`): no almost m-ary type -1 NPS for v = 10 (m = 2,
3, 4, 6, 8), 14 (m = 2, 3, 4), 21 (m = 2) as predicted; also none for v = 6, 12, 15 (outside E1's range); controls
v = 7 (m = 2, 3) and v = 11 (m = 2) found.

## Literature (opened unless marked)

- Do Duc 2020, DCC 88 (L250, `scratch/library/text/papers/L250.txt`): Conj. 3.1 (p | n => nu_p(h) >= ceil(nu_p(n)/2);
  n = 2 mod 4 => 4 | h); Thm 3.3 needs p self-conjugate mod lcm(n,h); Thms 3.2, 3.7, 3.11 need p | h or h = p'^b, 2p'^b;
  Result 1.4 (Brock) needs the squarefree part odd and p^j = -1 mod h; Result 1.5 (Duc-Schmidt): for G = Z_{p^a} the
  conditions are necessary, so BH(Z_p,h) iff p | h. None states E1; E1 is not implied by them.
- Hiranandani-Schlenker 2015 (L234): Table 1, n, l <= 15: no circulant BH with p || n, p not dividing l; consistent.
- Leung-Schmidt-Zhang 2022 (L267): Cor. 6.3 (p <= max{4n^4, 2n^2 - 1}), Thm 6.5, Result 7.1, Thms 7.3-7.8, Tables 1-3.
  E2 strengthens Cor. 6.3 to p < 2n; does not contradict any stated existence.
- Lander 1983 (books text): Conj. 6.3 p. 224 (cyclic Sylow p => p does not divide gcd(v,n)), Thm 4.30 (self-conjugate).
- Leung-Ma-Schmidt 2009 preprint "On Lander's conjecture for difference sets whose order is a power of 2 or 3"
  (personal.ntu.edu.sg/bernhard/Publications/pub/lander23.pdf): Result 1.2 (LMS 2004: n = p^b, p > 3), Thm 1.3.
  Irrelevant to E4 once F2 is seen; also no statement of the p | gcd(v,n) => p^2 | n remark (I did not find a source
  stating it; it is two lines of arithmetic).
- Leung-Schmidt 2005 field descent (L54): Thm 4.2 bound; does not imply E1/E4.
- Winterhof-Yayla-Ziegler 2018 (L262): near-Butson BH_gamma(v,m) via Lam-Leung, Brock and norm equations; nothing like
  E1's near-Butson clause.
- github.com/acprk/butson-hadamard-prime-once README (2026-11-28): Theorem S' = F3's statement, unreviewed, Lean claimed.
- Not opened (paywalled or no local text): Brock 1988, de Launey 1984, Winterhof 2000, Ma-Ng 2009, Arasu-de Launey-Ma
  2002, Schmidt's survey L255, Leung-Chue-Zhao 2025 (DCC 93, 5143-5157; search snippets only: a necessary condition for
  cyclic Butson matrices of order 2p and a classification of order 6). Web searches (2026-11-28) for "p || n, p not
  dividing h, Butson/perfect sequence" found no peer-reviewed statement of E1 or F3 among pages opened.

## Verdict

- (S_h), the slice lemma over Z[zeta_h] with p unramified: SURVIVES (every step checked, F5; 8480 split-prime test
  objects, broken control caught). Worth a Lean proof; it is the base of everything below.
- Rule (E) "some slice has energy >= p/2": REFUTED as stated for |V| = 1 (Legendre sequence, F1); SURVIVES with |V| >= 2.
- E1, Butson part: SURVIVES (G = Z_p true by Duc-Schmidt, not by this proof). Not new: the size condition p^2 > 2|G| is
  superfluous (F3) and the stronger statement is already public (unreviewed repository, F3). Prove F3's form instead.
- E1, near-Butson / almost m-ary type -1 clause: REFUTED as stated (v = p, F1). Corrected: v != p (|V| >= 2), p || v,
  p not dividing m, p^2 > 2v => none; SURVIVES my tests in that form (F5); new as far as the sources opened go.
- E2: SURVIVES as a statement; FLAWED in its claimed reach (F4: exponent-1 subfamilies only, none of LSZ's 13 open
  table cases). Corrected/stronger form via F3: p || u and N not a p-group => none (8 of the 13 open cases); needs review.
- E4: FLAWED: vacuous (F2; p | gcd(v,n) forces p^2 | n for every difference set), no content toward Lander's conjecture.

Overall: REFUTED (E1's near-Butson clause and rule E at |V| = 1), with E1-Butson and E2 surviving and E4 empty.
