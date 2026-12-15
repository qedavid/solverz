# P2 findings: draft for the user (step C1, decision 6), 2026-11-28

Drafted by an agent from understanding.md, the reviews, reach data and the phase-A reports; saved by the researcher.
Each finding: **Paper** (precise sentence), **Plain** (for the user), evidence, status, place. Ranked by specialist interest.

**Status labels** (the paper's rule): **Lean** = Lean-checked (`lake build --wfail`, standard axioms only); **Paper+R** = proved
on paper and reviewed by the refuter (Review ID); **Computed (exhaustive)** = complete exact computation, not in Lean;
**Computed (not exhaustive)** = partial, float-only or capped; **Unreviewed** = not checked by anyone but its author.

**Numbers** are from the baseline `signed-difference-sets/p2-baseline` via build/numbers.tex unless marked "working tree"
(the working tree differs: N2996 left Z50, 478 → 477 sets, 163 → 162 triples). In the paper every number comes from
numbers.py at the new baseline (A13).

**Glossary.** SDS: a ±1/0 pattern D on a finite abelian group G of size v, k nonzero entries, with Σ D(x)D(x+g) = λ for
every shift g ≠ 0; n = k − λ. Difference sets are the all-+1 case; circulant weighing matrices are λ = 0 on a cyclic
group. Character: χ maps D to a complex number, |χ(D)|² = n for χ ≠ χ₀. Contraction: G folded onto a smaller H by adding
D over each fibre; values in [−c, c], c = v/|H| (the box). Multiplier: x ↦ tx mapping D to a shift of itself; it cuts a
search hugely. Nonnegativity (D ≥ 0): difference sets have it, SDS lack it; many classical proofs use it silently.

## Ranked list

1. F1. Multiplier conjecture and Hall's First Multiplier Theorem fail for SDS with λ ≠ 0, even with gcd(v,n) = 1 (O63, O448, O500); only McFarland's form survives. Sets Lean; non-multiplier computed (exhaustive; Lean check running); literature checked (A8), unreviewed. Intro + discussion.
2. F2. CW(195,100) does not exist (open in Arasu–Gordon–Zhang). Lean (`cw195_100_not_hasSDS`); R37. Intro.
3. F3. What carries over: arguments using only |χ(D)|² = n hold verbatim; those needing D ≥ 0 return only through G ∓ D, at the price μ' = v ∓ 2s + λ. Lean (C65, C92, C48); Paper+R (R102, R55). Intro paragraph, preliminaries remark, discussion.
4. F4. Ma's lemma needs a cyclic Sylow subgroup for SDS; the no-loss form is false ((9,8,−1) on Z₃²), it would kill 441 cases that have a set; published non-cyclic forms need D ≥ 0. Set Lean; failure hand + computed; count computed (working tree); unreviewed. Remark after Ma's lemma + discussion.
5. F5. Slice lemma for p ∥ n gives rule P and a ramified multiplier theorem stronger than Miller's and Arasu–Xiang's on its hypotheses. Lean (as stated with the corrected citations); Paper+R (R77, R101). Intro.
6. F6. Inertia theorem: no integer function on Z_pe with autocorrelation p·[g=0] + μ (Lander at prime order, for integer functions). Lean; Paper+R (R102: ours). Intro.
7. F7. Johnsen's −1 multiplier restrictions: the parity part carries over, the counting conditions fail (36 and 10 of 44 sets). Sets Lean; property computed (exhaustive); unreviewed. Discussion.
8. F8. Sylow divisibility of s and the cube rule (sharp at Paley GF(27), GF(243)). Lean (special form); Paper+R (R21, R24, R92, R101). Intro.
9. F9. Every rule is local; line tomography on Z_p² is the first global argument; pairs of quotients are provably too weak. Tomography Lean + R45, R47–R49; pair weakness hand proof + computed (exhaustive), unreviewed. Discussion.
10. F10. Why the 3,437 stay open: gcd 1 (1,139): trivial multiplier group 263, no self-conjugate prime 495, self-conjugate primes only to even powers 381; gcd > 1 (2,298): non-cyclic Sylow at p² ∥ n 765, two primes in gcd 666, p^{2b}, b ≥ 2: 648. Computed (structural). Open section + discussion.
11. F11. About 83% of nonexistence results (15,359 of 18,505) are classical tools applied systematically. Computed tally (chronological attribution); grouping needs the user and numbers.py. Intro.
12. F12. Reach is not necessity: Turyn and the box bound have unique reach 0; irreplaceable: exponent-3 characters 4,491, divided contraction 2,135, Wilbrink at 2 1,569, coset types 1,008, rule Q 859, parity 648, rule P 437. Computed (exhaustive scan, relative to 34 criteria); unreviewed. Discussion.
13. F13. Counting on the support: parity d(d−1) ≥ v−1, planar zero sets, complement positivity. Lean; Paper+R (R11, R55, R102). Intro item + discussion.
14. F14. Halving and doubling (ALMNR 2006, extended to λ ≠ 0). Lean; Paper+R (R28, R29, R34). Discussion; near the halving theorem.
15. F15. A rule's edge is a rich source (Ma at equality, W/p, self-conjugate primes inside the multiplier group). Lean; Paper+R (R40, R42, R43, R46, R30). Discussion.
16. F16. The new sets: all genuinely signed (no triple admits a DS); 356 of 524 only the trivial multiplier; mostly transfer through a quotient (142: 109 of order 2, 24 of order 3, 1 of order 4, 6 non-cyclic, 2 Hagita–Schmidt foldings; R111) and orbit ansatz (133); 325 no known family. Sets Lean; structure computed; unreviewed. Section 5 + discussion.
17. F17. Transfer theorem (signed Davis–Jedwab) carries a stored set to 330 other existence cases and is saturated: it reaches no open case (computed; not checked in Lean). Lean (in the root, axioms standard); R111 FLAWED in the counts only (corrected here). Section 5 only if Lean-proved.
18. F18. Existence frontier: p-groups with n a power of p (~350; ten twins of the semilinear-cyclotomy sets); NL family open from m = 7. Literature (R104 UNCLEAR); counts computed. Problems list.
19. F19. Searches on open cases: 648 exhaustive none (not Lean), 494 no-proof; worked case (45,33,2). Computed. Open section.
20. F20. "Open" often meant "never searched": 14 + 1 corrections; Gordon's update agrees with all 105 of our cases it decided (87 none, 18 exist). Corrections Lean + R7; agreement computed. Intro flow table.
21. F21. What Lean proves (now 24 as stated, 35 special form, 5 checker after the citation fixes). Audit; the refuter pass (D1) confirms. Method + intro.
22. F22. Tool errors caught (halfrows.py leaf-count citation, R57 false "none", R60 fake two-engine agreement, R63 float ILP kills; R102 five drafted statements false with correct Lean; 23+ credit corrections). Method section, 1–2 sentences.
23. F23. Cost and limits: 2,934 Lean files, ≥ 80.5 h machine time, longest case 2.8 h, > 8 GB kernel memory, median certificate 81 B; exhaustive lift reaches v ≤ 36. Computed from logs (lower bound). Method + discussion.
24. F24. Beyond SDS: slice lemma over Z[ζ_h] → E1 (Butson), E2 (semiregular RDS), E4 (Lander case). UNREVIEWED (refuter running). Discussion only after review.
25. F25. The spike rule H0 contains an open Leung–Ma–Schmidt 2009 case. Paper+R (R94, R95); not Lean. Problems list.

## Details

### F1. Multiplier conjecture and Hall's theorem fail for SDS
**Paper.** For λ ≠ 0 the multiplier-conjecture analogue fails even with gcd(v,n) = 1: in the (217,112,12) set on Z₂₁₇
(n = 100) 2 is not a numerical multiplier, and in the (285,213,17) set on Z₂₈₅ (n = 196) neither 2 nor 7 is. Hall's First
Multiplier Theorem fails too: in the (343,99,1) set on Z₇ × Z₄₉, p = 2 divides n = 98 and exceeds λ = 1 but is not a
multiplier. Only McFarland's form survives (t ≡ p_i^{f_i} mod exp G for all p_i | n), a theorem for all of Z[G]. For λ = 0
both already fail for CW(7,4) ⊗ CW(13,9) = CW(91,36).
**Plain.** For difference sets every prime dividing n but not v seems to be a multiplier; Hall proved it for primes above
λ, the general case is the multiplier conjecture. For SDS it is false, even Hall's proved case, because his proof needs
nonnegative coefficients. So multipliers cannot be assumed for SDS.
**Evidence.** scratch/p2-work/a8/structure.md §4 (78 sets, 93 tests; 12 failures: O63, O67, O116, O235, O290, O291, O448,
O455, O500, O501, O502, O518; nearly all at p = 2); check_nonmult.py; a8/literature.md (Arasu–Xiang 1995 Thm 2.4 and the
Gordon–Schmidt survey §3 use nonnegativity; no signed counterexample in print); cw_product.py; McFarland: C9, R13, R26.
**Status.** Sets Lean; non-multiplier computed (exhaustive), Lean check running; λ ≠ 0 not found in print; unreviewed.
**Place.** Intro (one sentence) + discussion.

### F2. CW(195,100) does not exist
**Paper.** No CW(195,100) exists (open in Arasu–Gordon–Zhang): contract to Z₅ × Z₁₃ (fibres of size 3); Ma's lemma at 5
(5² ≡ −1 mod 13) and the self-conjugacy of 2 mod 65 force constancy on cosets of the order-5 subgroup, contradicting n = 100.
**Plain.** An open entry of the weighing-matrix catalogue falls to our machinery in a few lines. (Decision 5b: it also
follows by dividing the contraction to Z₆₅ by 2, not by halving.)
**Evidence.** C31, Z100; `cw195_100_not_hasSDS`, `not_exists_cw195_100`; R37 (matrix form matches); Tan 2026 settles 8 of
AGZ's 22, not this one.
**Status.** Lean; Paper+R (R37). **Place.** Intro; "beyond SDS" subsection (decision 23).

### F3. What carries over, and what positivity costs
**Paper.** Every difference-set argument using only |χ(D)|² = n holds verbatim for SDS (Turyn, self-conjugacy, Pott's mod-q
vanishing, field and Kronecker descent, Iiams–Liebler–Smith inversion, Tan's channels, Wilbrink at 2). Arguments using
D ≥ 0 do not; they regain nonnegativity only from G ∓ D (autocorrelation n + μ'G, μ' = v ∓ 2s + λ), which gives a second
multiplier theorem when n₁ > v − 2s + λ (lem:pointmass), a ramified multiplier theorem (thm:ramified) and the complement
bounds; the cost is exactly μ'.
**Plain.** A proof that looks only at the size of character values transfers; one that says "all coefficients ≥ 0" does
not. Shifting to G − D recovers nonnegativity at the price of a larger λ, so it helps only lopsided sets.
**Evidence.** results.tex §res-multipliers; crosstables2/theorems-beyond.md §1; C65, C92, C48; R102; referee.md.
**Status.** Lemma and rules Lean; proofs Paper+R (R102, R55); the "verbatim" principle a remark.
**Place.** Intro paragraph, preliminaries remark (decision 25a), discussion.

### F4. Ma's lemma needs a cyclic Sylow subgroup
**Paper.** The cyclic factor Z_{p^j} in Ma's lemma cannot be replaced by a non-cyclic p-group for SDS: on Z₃² the (9,8,−1)
set has 3 | χ(D) for all χ ≠ χ₀ yet no subgroup of order 3 makes D constant mod 3 on cosets. The no-loss form would exclude
441 cases that have a set. The published non-cyclic forms (Ma–Schmidt 1995 Lemma 3.2, Schmidt 1997 Lemma 4.2) lose |S|/exp S
and need D ≥ 0; the exponent bounds built on them reach no open case.
**Plain.** Ma's lemma is proved only for a cyclic p-part; its tempting extension is false for SDS (a 3 × 3 example), and
the literature's non-cyclic versions need nonnegativity. This is the main reason non-cyclic-Sylow cases stay open.
**Evidence.** a12/progress.md, noloss_n2.py/.out, noloss_rerun.out (441, working tree), drafts.tex; O5 (to become a named
theorem); scratch/d14x/report.md; citation fix: the layered Lemma 2.3 is Ma–Schmidt JCTA 70 (1995).
**Status.** Set Lean; failure hand + computed; count computed (working tree); unreviewed. **Place.** Remark after Ma's lemma + discussion.

### F5. The slice lemma for p ∥ n
**Paper.** For an SDS on Z_p × V with p ∤ |V| and p ∥ n: |V|·Σ_y D(i,y+g)D(j,y) ≡ z_i z_j (mod p) for all slices i, j and
all g (z_j the slice sums). Consequences: rule P (no SDS when |G| = pm, m ≥ 3, m + 2 ≤ p) and rule R, a ramified multiplier
theorem (every t ≡ 1 mod p acting as a power of p on V and as q^{f_q} for the other primes q | n is a multiplier), with no
condition linking n and v at p, so strictly stronger than Miller's Thm 7 and Arasu–Xiang on its hypotheses.
**Plain.** When p divides n exactly once, a characteristic-p argument fixes each slice's overlaps mod p; for large p that is
impossible. It also gives free multipliers where classical theorems are silent, without positivity.
**Evidence.** C69, C71, C73; Slice.slice_congr, Ramified.exists_multiplier_ram (as stated); R77, R101; reach rule P 704,
unique 437; not found in print.
**Status.** Lean; Paper+R. **Place.** Intro.

### F6. The inertia theorem
**Paper.** For odd primes p ≠ e there is no integer f on Z_pe with Σ_x f(x)f(x+g) = p·[g=0] + μ. For D ≥ 0 at prime n this is
Lander's conjecture at prime order (Leung–Schmidt); for integer functions, hence SDS and their contractions, it is new.
**Plain.** No integer pattern of any size and sign on such a cyclic group has this overlap profile.
**Evidence.** C56; InertiaDescent.false_of_inertia; R102 (ours), R65, R98; reach 58, unique 0.
**Status.** Lean; Paper+R. **Place.** Intro; discussion.

### F7. Johnsen's −1 restrictions half carry over
**Paper.** −1 is a multiplier of 47 of the 524 stored sets; the 44 with k < v − 1 satisfy Johnsen's parity restrictions
(v, λ even, non-cyclic Sylow 2-subgroup), but 36 violate m | gcd(v,k,λ) and 10 his bound 2^{s₁} ≥ k/λ + 1: parity
transfers, 0/1 counting does not.
**Evidence.** a8/structure.md §2, a8/literature.md (Johnsen read in full; earlier note corrected), johnsen_check.py; O22.
**Status.** Sets Lean; property computed; unreviewed. **Place.** Discussion with F1.

### F8. Sylow divisibility and the cube rule
**Paper.** If G has a p-group quotient of order p^t (p odd) then p^{min(t, ⌈e/2⌉)} | s, p^e ∥ n. If n = pm² with p ≡ 1 mod 3
and every prime of m ≡ 2 mod 3, the 3-rank of every elementary abelian quotient is bounded by p alone; the Paley sets of
GF(27) and GF(243) attain it.
**Evidence.** C22 (R21, R24, R25), C96 (R92, R101); sharpness: theorems-beyond.md §6; reach Sylow 2,020 (unique 66), cube 214 (unique 123).
**Status.** Lean (special form); Paper+R. **Place.** Intro.

### F9. Local rules, one global argument, pairs not enough
**Paper.** All earlier criteria are local (one quotient, one prime, one modulus against 2c). On Z_p × Z_p the p + 1 line
contractions together determine D (Σ_i Y_i(π_i x) = pD(x) + s); their integrality mod p is the first argument reaching cases
every single quotient admits. Pairs of quotients fail only when K₁ ∩ K₂ = 0 and K₁ + K₂ ≠ G; on the 13 such cases among the
107 tested a complete search finds a compatible pair for every pair.
**Evidence.** understanding.md (I23, C40, D15x); C40–C44; R45, R47–R50; a12 (b).
**Status.** Tomography Lean, Paper+R; pair weakness hand proof + computed, unreviewed. **Place.** Discussion; one intro sentence.

### F10. Why the open cases are open
**Paper.** Of the 3,437: gcd(v,n) = 1 (1,139): McFarland applies but its group is trivial (263; e.g. (45,33,2) on Z₃ × Z₁₅,
n = 31 ≡ 1 mod 15), or no prime is self-conjugate (495), or self-conjugate primes occur only to even powers (381): only orbit
searches remain. gcd > 1 (2,298): no multiplier theorem on G; dominated by p² ∥ n with non-cyclic Sylow (765), two primes in
the gcd (666), p^{2b} ∥ n with b ≥ 2 (648), where cyclic Ma gives no modulus.
**Evidence.** a9/typology.md; understanding.md (core K). **Status.** Computed (structural); "missing tool" reading is interpretation.
**Place.** Open section + discussion.

### F11. The share of classical tools
**Paper.** Of the 18,505 nonexistence results about 15,400 are settled first by classical tools in signed form: Turyn's
congruences, moments and box (≈ 7,600), McFarland's multiplier theorem with orbit exhaustion (≈ 4,900), Ma's lemma (≈ 1,500),
small-exponent characters, field descent, tomography, Pott, Wilbrink (≈ 1,400); the new criteria settle the remaining sixth
and reach the frontier.
**Evidence.** Tally from build/numbers.tex and tables.tex (Z8+Z9+Z10+Z22 = 7,590; Z15+Z27+Z28 = 4,939; Z24 = 1,457;
Z17–Z19 = 654; Z30+Z36 = 342; Z44+Z90 = 276; Z79–Z81 = 87; Z82 = 14; total 15,359 = 83%); attribution is chronological.
**Status.** Computed tally; grouping needs the user; generate in numbers.py (decision 8). **Place.** Intro.

### F12. Reach versus unique reach
**Paper.** Alone over all 66,460 nonexistence cases, marked counts per coset (reach 13,098) contains Turyn, the moments and
the box bound (unique 0). Irreplaceable: exponent-3 characters 4,491, divided contraction 2,135, Wilbrink at 2 1,569, coset
types 1,008, rule Q 859, support parity 648, rule P 437. Known containments: Ma inside Ma with a second modulus, Schmidt one
step inside chains, Wilbrink inside its quotient form, exponent-2/4 characters inside Sylow, C15/C16 inside C9/C10, the Turyn
family inside marked counts.
**Evidence.** papers/P2/data/reach.tsv, curate_reach.py, reach-scan/report.md; completeness.md §6. Caveat: relative to the
34 scanned criteria; two scans lower bounds; counted cases include He–Wu's.
**Status.** Computed; unreviewed. **Place.** Discussion; reach chart.

### F13. Counting on the support
**Paper.** For v odd and λ even the zero set (d = v − k) contains every nonzero difference, so d(d−1) ≥ v−1; a planar zero
set with an order-3 multiplier action and 3 ∤ d repeats a difference; the complement 1 − D ≥ 0 has autocorrelation v − 2s + λ
off zero, bounding the minus points pairwise and per coset.
**Evidence.** C8 (R11); C60 (R102: false as first drafted, counterexample {0,1,3,9} ⊂ Z₁₃; ours); C48 (R55); d = 1 is He–Wu Cor 4.5.
**Status.** Lean; Paper+R. **Place.** Intro item + discussion.

### F14. Halving and doubling
**Paper.** For 4 | n on Z_{2^j} × K with 2 self-conjugate mod exp K and u the involution: D(x) ≡ D(x+u) mod 2 and
D = P·Z + (1−u)·T with Z of type (v/2, (k+λ)/4, λ/2) on G/P and T a weighing element of weight n/4. Conversely such a Z with
a weighing element inside its zeros gives an SDS (doubling: ALMNR 2006 Thm 2.3 for weighing matrices, extended to λ ≠ 0 and
a twisted form).
**Evidence.** C26, C28, C37; I21 (O79–O84, O101, O104); R28, R29, R44; R34 (credit ALMNR); R102.
**Status.** Lean; Paper+R. **Place.** Discussion; near the halving theorem (decision 12).

### F15. A rule's edge is a rich source
**Paper.** Several criteria gain most at the boundary of their hypotheses: Ma at equality (151), the Sylow trace at p = 2 with
equality, self-conjugate primes inside the multiplier group (26), the divided vector W/p (and W/p²) below a Ma quotient
(unique 2,135).
**Evidence.** C33 (R40), C34 (R42), C36 (R43), C38/C39 (R46), C25 (R30), C29 (R35); reach.tsv.
**Status.** Lean; Paper+R. **Place.** Discussion.

### F16. The new sets
**Paper.** All 475 sets behind our cases are genuinely signed, and none of the 162 new triples satisfies k(k−1) = λ(v−1).
356 of the 524 stored sets have only the trivial multiplier. Methods: transfer through a quotient 142 (109 of order 2, 24 of order 3, 1 of order 4, 6 non-cyclic, 2 Hagita–Schmidt
foldings; found by the E4 search, which carries a set over and checks it directly; R111), orbit ansatz
133, channel joins 38, norm-equation lists 36, block structures 31, …; 325 sets show no recognizable family.
**Evidence.** a8/methods_summary.tsv, methods.tsv (0 unknown), structure.md §1–3, triples.tsv; bias caveat (orbit unions).
**Status.** Sets Lean; methods from logs; structure computed; unreviewed. **Place.** Section 5 + discussion.

### F17. The transfer theorem, and why it is saturated
**Paper.** If D is cross-constant over N (cross-correlations of distinct cosets constant on N), its autocorrelation off N
depends only on its coset sums on G/N (its pieces in N matter only for shifts in N; R111 3b), so D transfers to every H with
N' ≅ N and H/N' ≅ G/N (and, with flat coset sums, to every H with a subgroup ≅ N of the same index): a signed Davis–Jedwab
building-set transfer. It carries a stored set to 330 other existence cases (e.g. (32,20,4) in six groups) and reaches no
open case (computed; not checked in Lean). The 142 transfer-class sets of F16 come from the E4 search, not from the
theorem; the theorem reaches 116 of them (R111 3c).
**Evidence.** scratch/transfer/progress.md; Transfer/Basic.lean (`isSDS_comp_symm`, `hasSDS_of_quotientEquiv`,
`hasSDS_of_flat`), clean under lake env lean, `--wfail` pending; prior work Davis–Jedwab (L74), toolbox T1394; [R111](../../../reviews/R111.md) (counts, independent re-derivation for v ≤ 64, the order-256/384 gap closed).
**Status.** Lean in the library root, axioms standard (R111); reviewed: R111 FLAWED in the counts only, corrected here. **Place.** Section 5 only if Lean-proved; discussion.

### F18. The existence frontier
**Paper.** p-groups with n a power of p (~350 cases, incl. the ten twins of the semilinear-cyclotomy sets) and the NL family
(n², (n+1)(n/2+1)+1, (n/2+1)(n/2+2)), known for m = 3–6 (O33 Lean), open from m = 7.
**Evidence.** understanding.md (core D1), ideas/I19.md, C12, R104, O33. **Status.** Literature (R104 UNCLEAR); counts computed.
**Place.** Problems list + open section.

### F19. Searches on the open cases, and a worked case
**Paper.** For 648 open cases an exhaustive computer search finds no SDS (not checked in Lean); for 494 more our search
found none, but we have no proof that none exists. The smallest open case (45,33,2) on Z₃ × Z₁₅: n = 31 ≡ 1 mod 15 (trivial
multiplier group), no self-conjugate prime, all contractions exist (Z₃: 6, Z₅: 20, Z₃²: 144), two float-only searches say none.
**Evidence.** a9/searches.md, a9/worked.md; decisions 5d, 27. **Status.** Computed. **Place.** Open section.

### F20. "Open" often meant "never searched"
**Paper.** 14 listed-open cases were already settled by published constructions, one more was corrected upstream; Gordon's
2026-11-12 update independently decided 105 of our cases and agrees on all (87 none, 18 exist).
**Evidence.** corrections.md, R2, R7, R67; papers/P2/data/gordon-0363d5b.tsv. **Status.** Corrections Lean + R7; agreement
computed. **Place.** Intro flow table + corrections subsection. (Decision 3: the paper does not call his stored sets wrong.)

### F21. What Lean proves
**Paper.** Every settled case is a Lean theorem naming its group and parameters, standard axioms only; of the 64 numbered
statements 24 are formalized as stated, 35 in a special form, 5 only through checker soundness (after the citation fixes).
**Evidence.** a10a/scope.md; papers/P2/data/scope.tsv. **Status.** Audit; D1 confirms. **Place.** Method + intro.

### F22. Tool errors that were caught
**Paper.** Lean rejected a generated certificate citing an orbit proof by its leaf count, for exactly the rows that have a
set; a re-implementation found false "none" verdicts on malformed tasks; a "two-engine agreement" read the same job files;
integer-program kills rested on floating point; none reached a settled case.
**Evidence.** understanding.md (halfrows.py, N9540/N9542); R57, R60, R63, R102; credit R96, R100, R34, R65, R2.
**Place.** Method section, 1–2 sentences (decision 24).

### F23. Cost and limits
**Paper.** 2,934 files (54.9 MB); ≥ 80.5 h machine time; longest case N10805 (2.8 h); > 8 GB kernel memory for single
declarations; median certificate 81 B; exhaustive lifting reaches v ≤ 36. For many open cases kernel time and memory, not a
missing idea, are the limit.
**Evidence.** a10a/stats.md; understanding.md; a9/searches.md. **Status.** Computed (lower bound). **Place.** Method + discussion.

### F24. Reach beyond SDS (UNREVIEWED)
**Paper (only after review).** Character-only criteria apply to any integer group-ring element with XX^(−1) = n + μG. The
slice lemma holds over Z[ζ_h] for p ∤ h; its energy form would give E1 (no group-invariant Butson BH(G,h) with p ∥ |G|, p ∤ h,
p² > 2|G|), E2 (no abelian semiregular RDS with p ∥ u, p² > 2u, N not a p-group), E4 (no abelian DS with p ∥ n, p ∥ v, v < p²).
**Evidence.** crosstables2/theorems-beyond.md; refuter running (scratch/refuter/beyond/). Settled beyond SDS so far:
CW(195,100), 4 RDS(469). **Status.** Unreviewed. **Place.** Discussion, only what survives.

### F25. A link to an open Leung–Ma–Schmidt case
**Paper.** The spike rule on Z₂ × V in its full form H0 contains a parameter set Leung, Ma and Schmidt (2009) left open for
difference sets of order 4^e on Z₂ × A × B. **Evidence.** R94, R95. **Status.** Paper+R; not Lean. **Place.** Problems list (optional).

## Before the paper states these
1. F1, F7: Lean check of the non-multiplier facts (running) or a refuter pass.
2. F4: name the (9,8,−1) check as a theorem; take the 441 from numbers.py.
3. F11: decide the classical/new grouping, then generate it in numbers.py.
4. F12: caption says unique reach is relative to the scanned criteria.
5. F17: wait for the `--wfail` build and a review.
6. F24: wait for the refuter.
7. All counts from numbers.py at the new baseline (A13).
