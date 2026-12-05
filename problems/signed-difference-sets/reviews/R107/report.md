# Literature check: is Leung-Ma-Schmidt 2009, Thm 1.3 (i) still open?

Date 2026-11-28. Literature only; no proofs, no computation. Written incrementally.

## Statement checked (read in full, library `scratch/library/text/papers/L1521.txt` = L671, same text)
K. H. Leung, S. L. Ma, B. Schmidt, "On Lander's conjecture for difference sets whose order is a power of 2 or 3",
Des. Codes Cryptogr. 56 (2010) 79-84 (doi:10.1007/s10623-009-9344-5; preprint dated 2009-02-23, personal.ntu.edu.sg/bernhard/Publications/pub/lander23.pdf).
(NB: the task text names the 2004 Trans. AMS paper in the title; the paper meant is the DCC 2010 one. The Trans. AMS paper is L38 = the p > 3 case.)

Theorem 1.3. G abelian of order v with a (v,k,λ,n) difference set, k < v/2, n a power of p in {2,3}, Sylow p-subgroup S cyclic.
Then n = p^(2t), |S| = p, and one of:
 (i) p = 2 and v ≡ λ ≡ 2 (mod 4);
 (ii) (v,k,λ,n) = (9*2^(2t-1) - 2, 3*2^(2t-1), 2^(2t-1), 2^(2t));
 (iii)-(v) three p = 3 families.
Proof structure (Lemmas 3.1-3.7): D = A + α^(2^(s-1)) B + P C with |A| = (n+√n)/2, |B| = (n-√n)/2, |C| = λ/2 (Lemma 3.1);
v ≡ 2 mod 4 (Lemma 3.3, via λ ≥ n - √n and v ≤ 4n); Lemma 3.5: either 2 || λ or 2^(2t-1) || λ.
2 || λ  = case (i); 2^(2t-1) || λ  = case (ii) (then λ = 2^(2t-1) since λ < n; for t ≥ 2 this has λ ≡ 0 mod 4, so (ii) is disjoint from (i)).
Remark 3.8 (verbatim): "For many values of t, standard results [2] can be used to show that difference sets with the parameters as stated in
Theorem 1.3 cannot exist. However, it seems difficult to prove this for all t."
Note the remark covers all of (i)-(v); it does not single out (i). Case (i) is not a parameter family but a congruence class:
all (v,k,λ,n=4^t) with v ≡ λ ≡ 2 (mod 4) (t ≥ 3 by Notation 2.2; t ≤ 2 excluded by [2]).

## Searches so far (all opened; dates 2026-11-28)
Citation indices (the only way to find "papers citing LMS 2009"; Google Scholar is not reachable from here):
- OpenAlex W2021950303 (LMS 2009): cited_by_count 0; `filter=cites:W2021950303` returns 0 works.
- Crossref `api.crossref.org/works/10.1007/s10623-009-9344-5`: is-referenced-by-count 0 (reference list: Baumert, BJL, Jungnickel, Jungnickel-Schmidt, Lander,
  LMS 2004, Leung-Schmidt field descent, Pott, Schutzenberger; nothing later).
- Semantic Scholar DOI lookup: empty citation list (index gap probably; 0 is not evidence by itself).
- OpenAlex title search "Lander's conjecture difference sets": the only works with Lander's conjecture in the title are Feng-Leung-Schmidt-Smith 2014 (J. Algebra 403),
  LMS 2004 (TAMS 356), LMS 2009 (DCC 56), Osifodunrin 2012 (Math. Commun. 17: "a version" for k < 6500, Sylow 2-subgroup of order >= 16 (s >= 4), i.e. not our |S| = 2).
- Works citing LMS 2004 (19 in OpenAlex): field descent 2005, Xiang survey 2005 (FFA 11), Baumert-Gordon 2004, Duc-Schmidt 2019, Gilbert-Rzeszotnik 2010, FLSS 2014,
  Osifodunrin 2012/2013, Gallardo/Ryser papers, LMS 2009 itself, and one 2026 Zenodo item ((243,121,60) in C3xC9xC9). None is a sequel on case (i).
- Works citing FLSS 2014 (6 in OpenAlex): Duc 2019, Trout 2017 thesis (wrongly credits the p > 3 theorem to "Feng and co-authors"), a 2019 Schmidt-student thesis,
  Schmidt 2026 (arXiv:2609.07088, Gauss-type Hadamard DS; no Lander content), two papers on central PDS in p-groups. None treats p = 2 cyclic Sylow Z_2.
- Schmidt's own publication page (personal.ntu.edu.sg/bernhard/Publications/publications.html; items up to 2022 + 2026 preprint; "Lander's conjecture: items 15, 20, 28"):
  items 15 = FLSS 2014, 20 = LMS 2009, 28 = LMS 2004. No later Lander paper by Leung, Ma or Schmidt.
- Wikipedia "Difference set" (accessed): "Powers of 2 or 3: if cyclic Sylow then order 2 or 3 and parameters in a few exceptional forms (LMS 2010)": same state as the paper.
- Library (1061 texts, `scratch/library/text/papers`): the only texts discussing LMS 2009's content are L671/L1521 (the paper itself); FLSS 2014 (L42) states as "Result 1.2" only
  the p > 3 theorem and says "in the case that n is not a prime power there is not much reason to believe Lander's conjecture holds".

## More searches (opened, 2026-11-28)
- Semantic Scholar graph API (paper 9420b02e72942dff784814d57982306a70806790, year 2010): citationCount 0, influentialCitationCount 0, referenceCount 12.
  Its citing list for LMS 2004 (20 papers) includes LMS 2009 itself, FLSS 2014, Duc-Schmidt 2019, Osifodunrin 2013, Morris 2023 (circulant Hadamard, arXiv 2302.08346, now withdrawn
  "Error found by AI"), Zhan 2023 (distance-regular Cayley graphs), and Ryser/circulant-Hadamard papers; none is a sequel to LMS 2009.
- Semantic Scholar citing list of the Leung-Schmidt field descent paper (53 papers dated 2010-2026): all Barker/circulant-Hadamard/sequence/generalised-bent/weighing-matrix papers;
  none about Lander's conjecture for p = 2 (Tan 2016 "Group invariant weighing matrices" and Leung-Schmidt 2016-2019 are the nearest, and are about W(G,k), not Lander).
- arXiv full-text search and Google Scholar / MathSciNet / zbMATH are not reachable from this environment (HTTP 403/429/redirect): the "no citing paper" conclusion rests on
  OpenAlex + Crossref + Semantic Scholar (all 0), Schmidt's publication page, web searches (about 12 queries, all returning only LMS 2004/2009, FLSS 2014, Osifodunrin, Wikipedia), and the library.
- Handbook of Combinatorial Designs: the 2nd ed. (2007, ch. VI.18 Jungnickel-Pott-Smith) predates LMS 2009; no 3rd edition found.
- A 2026 GitHub item (lefttosolve2/open-math-agents PR #1976, merged 2026-11-28) is only a Lean statement of Lander's conjecture, no proof; not evidence.
- Tangential, not about case (i): a September 2026 AI-assisted proof of Ryser's circulant Hadamard conjecture (github.com/openai/math, CONTENTS.md item 179; arXiv 2302.08346v2 links it;
  unrefereed, not opened beyond the abstract, not Lean-checked). Hadamard parameters have v = 4n, so v is divisible by 4 and they are outside LMS (i) and (ii) (v ≡ 2 mod 4);
  a grep of that repo's CONTENTS.md for Lander / difference set / weighing / Sylow finds nothing.
- Follow-up promised but not found: FLSS 2014 (library L42, Remark 5.2): "Let G ... contain a difference set D of order n. Let p be a prime dividing v and n, and suppose the
  Sylow p-subgroup of G is cyclic. Then there is a nontrivial character chi with chi(D) not ≡ 0 (mod 1 - zeta_p). This observation will be used in further publications (in preparation)."
  No such publication appears in Schmidt's list (to 2022 + 2026 preprints), OpenAlex or Semantic Scholar.

## Findings

### F1. Case (i) is a congruence class, equal to "2 || lambda": lambda = 2m, m odd, m | n - 1 (checked, `scratch/refuter/lander-lms/params.py`)
Reading Lemma 3.5 (2^(4t) + 2^(2t+1) λ + λ² = 2^(2t) + 2λ|H|, |H| odd) by 2-adic valuation gives v2(λ) in {1, 2t-1} (re-derived; v2(λ) = 0 is impossible, v2(λ) >= 2 forces 2t = v2(λ)+1).
So (i) = {λ = 2m : m odd, m | n-1, 2m < n}, and v ≡ 2 (mod 4) is then automatic (v = (n/2)(n-1)/m + 2n + 2m). (ii) is λ = n/2 (one set per t, λ ≡ 0 mod 4 for t >= 2): (i) and (ii) are disjoint.
Counts of case (i) parameter sets (assert-checked against the divisor description, t = 2..8): 3, 5, 7, 7, 23, 7, 15; each with k < v/2.
t = 3 (n = 64): (2146,66,2), (806,70,6), (430,78,14), (370,82,18), (266,106,42); (ii): (286,96,32). t = 4: (33154,258,2) ... (1066,426,170); (ii) (1150,384,128).
So (i) is a large infinite family, not a single parameter series like (ii) or (iii)-(v); Remark 3.8 of the paper refers to all of Theorem 1.3's cases.
Hadamard/Menon parameters (v = 4n) are not in (i) or (ii): v ≡ 2 (mod 4) there, and v = 4n is excluded by the paper's Lemma 3.3 for the s >= 2 case.

### F2. What is known on case (i), the best partial results (all pre-2010 or in-house)
1. LMS 2009 itself: a cyclic Sylow 2-subgroup has order 2 (Lemma 3.3), n = 4^t (Schutzenberger), t >= 3, D = A + αB + (1+α)C with A, B ⊂ H, |A| = (n+√n)/2, |B| = (n-√n)/2,
   |C| = λ/2 (Lemma 3.1), so ρ(D) = A - B is a {0,±1} element of Z[H] with (A-B)(A-B)^(-1) = n, i.e. a group-invariant weighing matrix of weight 4^t on the odd-order group H = G/Z_2.
   The proof of Lemma 3.3 needs s >= 2: for s = 1 the order-2 character does not kill P (χ(P) = 0 instead of 2), so the bound λ >= n - √n and v <= 4n is lost; that is exactly where case (i) escapes.
2. Turyn / Ma self-conjugacy: if 2 is self-conjugate modulo exp(H), then every χ(A-B) is divisible by 2^t, hence every entry of A-B is divisible by 2^t (|H| odd), contradicting entries in {0, ±1}.
   I re-derived this in two lines and computed (sc.py) which parameter sets have 2 self-conjugate mod v/2 (then excluded in every abelian group of order v): t = 3: (2146,66,2), (370,82,18); t = 4: (1254,358,102), (1066,426,170);
   t = 5: (176646,1030,6); t = 6: (8394754,4098,2), (39458,4642,546); t = 8: (8487426,66050,514). These are 8 of the 70 sets for t = 3..8 (6 of the 70 are (ii)); the other 62, all (ii) among them, have 2 not self-conjugate mod v/2. (For a non-cyclic H, 2 can still be self-conjugate mod exp(H) although not mod |H|, so the true count of open groups is smaller than this.)
3. Computer eliminations for small parameters (these are what Remark 3.8 means by "standard results"): Baumert-Gordon (arXiv math/0304502) settle cyclic difference sets for k <= 150 except (419,133,42), (465,145,45)
   (from the abstract as summarised by the fetch tool; not read in detail), so t = 3 (all of (i) and (ii): k <= 106, and v/2 squarefree so G is cyclic) is closed; Dickey-Hughes verified lambda = 2 (the m = 1 row of (i)) for all abelian groups with k <= 5000
   (as quoted in Osifodunrin 2012, library L1312, p. 469), covering t <= 6. Osifodunrin's "version of Lander" needs |Sylow 2| >= 16 and does not touch Sylow Z_2.
4. In-house, unpublished: R93/R94 (spike rule S5, K3) close individual rows of the same arithmetic type; no general-t statement.
No technique in the literature I found handles all t. (Known classification input: circulant weighing matrices of weight 16 exist exactly for n >= 21, n a multiple of 14, 21 or 31 (Arasu-Leung-Ma-Nabavi-Ray-Chaudhuri 2006, library L44); weight 2^(2t) general: L98, paywalled, not read.)

### F3. Naming slip in the request
The task text names "Nonexistence of abelian difference sets: Lander's conjecture for prime power orders" (Trans. AMS 356, 2004) as the source of Thm 1.3; Thm 1.3 (i)-(v) is in "On Lander's conjecture for difference sets whose order is a power of 2 or 3", Des. Codes Cryptogr. 56 (2010) 79-84 (preprint lander23.pdf, library L671 = L1521). The 2004 paper is the p > 3 theorem.

## Verdict for the literature question: STILL OPEN
Case (i) (p = 2, v ≡ λ ≡ 2 mod 4, n = 4^t) and case (ii) (v,k,λ,n) = (9*2^(2t-1) - 2, 3*2^(2t-1), 2^(2t-1), 2^(2t)) of LMS 2009 Thm 1.3 are, as far as I can find, unsettled for general t; only finitely many small parameter sets are excluded
(t <= 3 entirely by computation/self-conjugacy; individual larger parameter sets by self-conjugacy, Dickey-Hughes for λ = 2, k <= 5000). Evidence: (1) no citing paper in OpenAlex, Crossref or Semantic Scholar (all 0 citations);
(2) Schmidt's publication list and its own topical line "Lander's conjecture: items 15, 20, 28" has no later Lander paper; (3) FLSS 2014 (reference list checked: LMS 2004 is [8], LMS 2009 is not cited), by two of the same authors, restates only the p > 3 theorem as the known prime-power case and announces "further publications (in preparation)" that never appeared;
(4) Wikipedia ("Difference set") reproduces the 2009 state; (5) 12 web queries found nothing else. Caveats: Google Scholar, MathSciNet, zbMATH and arXiv full-text search were unreachable, so a recent preprint not yet indexed by the three citation services could have been missed;
the absence of citations is evidence, not proof.
