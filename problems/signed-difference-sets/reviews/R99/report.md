# Review I9: C82 row theorem (N4503, N4527) and C102 channel join (N6802, N10805)

Refuter report, 2026-11-26. Targets:

1. `ChannelPowSearch.not_hasSDS_of_chanRow` (lean/SignedDifferenceSets/ChannelPowSearch.lean:794) and its rows
   `ChanPowRows.n4503_not_hasSDS`, `n4527_not_hasSDS` (lean/SignedDifferenceSets/ChanPowRows/Part01.lean:256, 497).
2. Claim C102 (claims/C102.md): `ChannelJoin.false_of_join1`, `not_hasSDS_of_join1Row`
   (lean/SignedDifferenceSets/ChannelJoin.lean:604, 681) and its rows N6802, N10805 (ChannelJoinRows/Part03-04).

Scripts: `scratch/refuter/i9/` (own code; no project solver used).

## Target 1: `not_hasSDS_of_chanRow`, rows N4503 and N4527

**Restatement.** For a cyclic quotient `phi : G -> Z_m` with fibres of size c, m = p*s, s = p^b*w, gcd(n, w) = 1
(n = k - lam > 0), the channel difference Delta(x) = F(x+s) - F(x) of the contraction F has |Delta| <= 2c, sum 0,
autocorrelation n(2[g=0] - [g=s] - [g=-s]), and for every Kronecker unit T with T*s = s (C82 = Tan 2018 Thm 3.4 at
order q = p^(b+1)) satisfies Delta(T x + b_T) = +-Delta(x); if per-class certificates show no such Delta exists,
there is no SDS. Rows: `n4503_not_hasSDS : ¬ HasSDS (ZMod 140) 80 16`, `n4527_not_hasSDS : ¬ HasSDS (ZMod 140) 124 60`
(ChanPowRows/Part01.lean:256, 497).

**F1.1 (statement, no defect).** Both row theorems are hypothesis-free and state literally "no SDS(140, k, lam) on
the cyclic group ZMod 140", with `HasSDS` from the approved Statement.lean. They match instances.csv N4503
`SDS(140,80,16,[140])` and N4527 `SDS(140,124,60,[140])`. Parameter sanity: k + lam(v-1) = 2304 = 48^2 and
8464 = 92^2; n = 64 in both. The general theorem's conclusion `¬ @HasSDS (Grp ms) _ inst k lam` holds for an
arbitrary `Fintype` instance (more general, not less). Vacuity is not an issue for the rows (no hypotheses
remain); `ChanRow` is discharged by `decide +kernel` with m = 140, p = 2, b = 1, w = 35, s = 70, T = 23, 37.
Checked by hand: 23 = 2^7 and 37 = 2^1 (mod 35), so both are Kronecker units for n = 2^6 (`KronOK`, a = 2);
both have order 12 mod 140; 23*37*51 = 43401 = 1 (mod 140); all units fix s = 70.

**F1.2 (observation, not a defect).** The certificate depends on (k, lam) only through n = k - lam: the same
certificate list proves no SDS on Z_140 for every lam with n = 64, i.e. also (140,64,0) = CW(140,64),
(140,67,3), (140,91,27), (140,107,43). This is consistent with the literature: Tan 2026 (arXiv 2608.18468,
Thm 5.4) proves CW(140,64) does not exist. No contradiction with any existing object was found (instances.csv has
no Z_140 row with n = 64 marked as existing).

**F1.3 (independent recomputation: confirms).** `scratch/refuter/i9/chan4.py` (own code). Z_140 = Z_4 x Z_35; the
faithful character Y -> i on the Z_4 factor sends D to X in Z[i][Z_35] with X X^(-1) = n (the lam*G term vanishes),
coefficients a + bi, |a|, |b| <= 2. Multiplier t = 37 (1 mod 4, 2 mod 35) gives X(2y + b) = u X(y), u a unit;
translating removes b. I search all four units u in {1, -1, i, -i} (weaker than C82's "u = 1 when T = 1 mod q"),
all orbit values (orbit sizes 1, 12, 12, 3, 4, 3), weight sum |X|^2 = n, and require zero periodic correlation.
Result: n = 64 has **0** solutions (14 s). Positive control: n = 16 gives 16 solutions, and an explicit CW(140,16)
(CW(4,4) x CW(7,4) inflated; `cw140_16.py`) has weight 16, autocorrelation 0, and its channel satisfies X(2y) = X(y),
so the mapping and multiplier relation are right. This confirms N4503 and N4527 using only multiplier 37 and the
order-4 channel, independently of the project's cover/class reduction, the second multiplier 23, and the
forest certificates.

**F1.4 (Lean, no defect).** `scratch/refuter/i9/Axioms.lean` via `lake env lean` on the built oleans (sources older
than their oleans; ChannelPowSearch, ChanPowRows/Part01, ChannelJoin, ChannelJoinRows/Part03-04 committed and
imported by the root `SignedDifferenceSets.lean`, lines 541-543, 930, 1062-1063). `#check` shows exactly
`¬HasSDS (ZMod 140) 80 16`, `¬HasSDS (ZMod 140) 124 60`, `¬HasSDS (ZMod 170) 74 10`, `¬HasSDS (ZMod 210) 104 40`;
`#print axioms` gives only `[propext, Classical.choice, Quot.sound]` for all four. I did not rerun
`lake build --wfail` (forbidden by the brief); that the oleans match the committed sources rests on timestamps.

**Target 1 verdict: SURVIVES.** The row statements say exactly what the table rows need; an independent
search (different reduction: order-4 channel in Z[i][Z_35], one multiplier, all units) finds no candidate,
with a positive control that finds the known CW(140,16) channels.

## Target 2: C102, the join of the contraction and an order-2 channel (|U| = 2)

**Restatement.** G of order 2|H|, psi : G -> H onto with kernel {0, u}, eps : G -> Z/2 a homomorphism with
eps(u) = 1, SDS D with lam >= 0 and n = k - lam prime to |H|. On a fibre {x, x+u}: c = Dx + D(x+u),
X = +-(Dx - D(x+u)), so (c +- X)/2 are the two values (in {0, +-1}), c = X (mod 2), and max(|c|, |X|) =
|Dx| + |D(x+u)|; summed, k. By the multiplier theorem (C10 for c with cc^(-1) = n + 2 lam H; C53 for X with
XX^(-1) = n) one translate of each is fixed by t; up to sign each lies in a complete list. If no (entry of Lc,
entry of Lx, relative shift gamma) meets every column and the count, there is no SDS.

**F2.1 (mathematics, no defect).** Column identity: checked all 9 (Dx, D(x+u)) cases by hand and Lean's
`col_pair` decides them (ChannelJoin.lean:461). Fixed translates: for a in Z[H] with aa^(-1) = n + mu H and
gcd(n, |H|) = 1, every t with t = p^f on H for each prime p | n gives sigma_t(chi(a)) = (root of unity) chi(a)
(primes over p are fixed by Frobenius); Y = (a^(t)a^(-1) - mu' H)/n then has root-of-unity character values and
coefficients in (1/n)Z and (1/|H|)Z[zeta], hence Y in Z[H], Y = +-g; the sum S (S^2 = n + mu|H|, prime to |H|)
fixes the sign and the centroid fixes the translate. So C10/C53 hold as used. The shift: Lean pairs entry
`uc` at y (= sigma c(y + b0)) with entry `ux` at y + (b0 - b1) (= tau X(y + b0)) (ChannelJoin.lean:650-655), so
gamma = b0 - b1, and `join1` tries every gamma < |H| (line 510). Signs sigma, tau are harmless (`colOK_signs`,
`abs_signs`). No gap.

**F2.2 (Lean statement vs claim, minor wording).** `false_of_join1` (ChannelJoin.lean:604) and
`not_hasSDS_of_join1Row` (:681) match C102 except that the Lean needs three hypotheses the claim's prose leaves
implicit: eps is a homomorphism (`G ->+ ZMod 2`; the claim writes `G -> ZMod 2`), n is a perfect square
(`hs2 : s2 * s2 = n`; forced anyway, since the real character of order 2 gives chi(D)^2 = n), and the
multiplier hypotheses on t (coprime to |H|, t = p^f on H for every prime p | n) plus s^2 = k + lam(v - 1).
None is vacuous for the rows (n = 64 = 8^2, t = 2, |H| = 85, 105 odd). Suggest the claim's text name them.
The row theorems are hypothesis-free: `¬HasSDS (ZMod 170) 74 10` (Part04.lean:433), `¬HasSDS (ZMod 210) 104 40`
(Part03.lean:2019), matching N6802 `SDS(170,74,10,[170])` and N10805 `SDS(210,104,40,[210])`; standard axioms
(F1.4). Parameters: 74 + 10*169 = 42^2, 104 + 40*209 = 92^2.

**F2.3 (independent recomputation: confirms).** `scratch/refuter/i9/join2.py` (own code). On H = Z_m (m = v/2),
multiplier 2, it enumerates all c with |c| <= 2, c(2x) = c(x), sum c = +S, sum c^2 = n + 2 lam, all
autocorrelations 2 lam; all X with |X| <= 2, X(2x) = X(x), sum X = +8, sum X^2 = 64, autocorrelations 0 (signs
fixed, the test being sign-blind); then every pair and every gamma.
N6802 (m = 85, orbits 10 x 8, 4, 1): 16 contractions, 16 channels (Lean's docstring: 16 and 16), **0 joins** (none
even passes the column test without the count), 0.6 s. N10805 (m = 105, 15 orbits): 16 contractions, 6 channels
(Lean: 16 and 6), **0 joins**, 4 s. Positive controls (objects that exist): CW(6,4), CW(10,4), CW(14,4),
SDS(10,10,6), SDS(14,14,10), SDS(30,30,26) all give join hits (2, 4, 8, 1, 1, 1); `join_control.py` builds
CW(14,4) and SDS(14,14,10) explicitly and their true (c, X, gamma) passes. My lists use fewer constraints than
the project's `Demands` (no parity, no marked-count bound), so agreement of the counts is a real cross-check.

**F2.4 (credit, needs a fix before a Solution).** C102's credit line ("the join ... as C74's Klein join (Tan 2018
Thms 4.10, 4.20)") is not supported by those theorems: Tan 2018 Thm 4.10 is a nonexistence theorem for
IW_a(u p^d', k^2) through the map kappa : Z[G] -> Z[zeta_u][V] (the channel, not a join), and Thm 4.20 classifies
ICW_2(77,100). What is in print, as opened (2026-11-26):
- the column identity: the decomposition S = (1 - g)X + (1 + g)Y for an order-2 subgroup <g>, used in the proof of
  Tan 2018 Thm 4.22 and cited there as Schmidt-Smith 2013 (JCTA 120, 275-287) Lem 6.2 (Schmidt-Smith not opened);
- joining separately classified components and testing integrality: Tan 2018 Thm 4.23 (no CW(60,36));
- the trivial and order-2 images used together on each fibre: Tan 2026 (arXiv 2608.18468) Lemma 3.2
  ("if b_j = +-3 then |f_j| = 1", fibres of size 4, for CW(140,36));
- the multiplier for the contraction (aa^(-1) = n mod G): McFarland, stated as Gordon 2023 (arXiv 2212.10630)
  Thm 5.1; for the channel: Tan 2018 Thm 3.4.
Not found: the |U| = 2 join itself (complete multiplier-fixed lists of contraction and order-2 channel of an SDS
with lam != 0, all relative shifts, column test plus count k). Arasu-Gordon-Zhang 2021 (arXiv 1908.08447) uses
folding, multipliers and orbit searches; its Thm 6.1 combination (1 - X^n)B(X) + (1 + X^n)C(X^2) is a
construction. Gordon 2023 has no twisted image. So the join as a test appears to be ours, built from the
published pieces above; the credit should name them instead of Thms 4.10/4.20.

**Target 2 verdict: SURVIVES** (mathematics, Lean statement and both rows; the credit line needs correcting, F2.4).

## Credit for target 1 (N4503, N4527)

**F1.5 (credit, needs a fix before a Solution).** C82 credits Tan 2018 Thm 3.4 only. Tan 2026 (arXiv 2608.18468,
Section 5, Thm 5.4 with Lemmas 5.1, 5.3; read in the arXiv HTML) proves no CW(140,64) with exactly this method: the
C_4 kernel of Z_140, the faithful character Y -> i into Z[i][Z_35], the multiplier t = 1 (mod 4), 2 (mod 35)
(i.e. 37), the x2 orbits of sizes 1, 12, 12, 3, 4, 3 with Gaussian values a + bi, |a|, |b| <= 2, and exact
correlation checks. That method uses only XX^(-1) = n under a nontrivial character, so it carries over unchanged to
any SDS on Z_140 with n = 64 (the lam*G term vanishes); `chan4.py` is that transfer and finds nothing. The paper
treats only lam = 0 and does not mention signed difference sets, so N4503 and N4527 are not in print as results,
but the argument is Tan's. A Solution for them should credit Tan 2026 Thm 5.4 for the method (as well as Tan 2018
Thm 3.4 for the multiplier); the project already lists Tan 2026 in README.md (line 63) and reviews/R96/n06.md.

## Literature (searched and opened 2026-11-26)

- Tan, Character and Multiplier Obstructions for Circulant Weighing Matrices, arXiv 2608.18468 (v2, 2026-09-01):
  abstract and HTML opened; Thm 5.4 (CW(140,64)), Thm 4.3 and Lemma 3.2 (CW(140,36)); no SDS, lam = 0 only.
- Tan, Group Invariant Weighing Matrices, arXiv 1610.01914 (v4 HTML): Thms 3.4, 4.10, 4.20, 4.22, 4.23 as above;
  weighing matrices only.
- Arasu, Gordon, Zhang, New Nonexistence Results on Circulant Weighing Matrices, arXiv 1908.08447 (ar5iv HTML):
  no join of contraction and twisted image.
- Gordon, Signed difference sets, arXiv 2212.10630 (v1 HTML): Thm 5.1 (McFarland multiplier), Lemma 5.2; no join.
- Web search "circulant weighing matrices table Gordon CW(n,k) n=140 weight 64": led to Tan 2026; the old
  dmgordon.org/cir/ URL is 404. No source found that treats SDS(140,80,16), SDS(140,124,60), SDS(170,74,10) or
  SDS(210,104,40).

## Verdicts

- Target 1 (`not_hasSDS_of_chanRow`, N4503, N4527): **SURVIVES**; credit to add (F1.5).
- Target 2 (C102, `false_of_join1`, `not_hasSDS_of_join1Row`, N6802, N10805): **SURVIVES**; credit line to fix
  (F2.4), claim wording to complete (F2.2).
