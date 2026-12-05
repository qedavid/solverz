# Cross-tables stage 1: inventory of tables that reduce to SDS (2026-11-28)

Exploration, nothing counts. Written as found; ranking and summary at the end.
SDS convention: `IsSDS k λ D` (Statement.lean): D : G → {−1,0,1}, k nonzero, Σₓ D(x)D(x+g) = λ for g ≠ 0;
so (ΣD)² = k + λ(v−1), DD⁽⁻¹⁾ = (k−λ) + λG.

## A. Gordon's La Jolla tables (already scanned in stage 0; listed for completeness)

Site https://dmgordon.org/ (was dmgordo.github.io), "after thirty years my databases are being retired";
each table is on GitHub (https://github.com/dmgordo) and mirrored on Zenodo, CC BY 4.0. Local clones (2026-11-12)
in main folder `problems/signed-difference-sets/scratch/crosstables/data/`.

| ID | Table | Object → SDS | Groups | Entries / Open | Zenodo |
|---|---|---|---|---|---|
| A1 | difference-sets (e936aab) | DS(v,k,λ) = SDS with no −1; ±1-recoding f = 1 − 2·1_D gives SDS(v,v,v−4n) (k = v) | all abelian, v < 100000 | 1,085,783 / 102,719 | 10.5281/zenodo.10775931 |
| A2 | relative-difference-sets (ed71b70) | RDS(m,n,k,λ), n even, m odd: fold → SDS(m,k,0) | cyclic only, k ≤ 256 | 595 / 22 | 10.5281/zenodo.14735633 |
| A3 | circulant-weighing-matrices (a0b0e52) | CW(n,s²) = SDS(Z_n, s², 0) (proper only) | cyclic only, n < 1000, s ≤ 19 | 15,538 / 2,622 | 10.5281/zenodo.10775927 |
| A4 | signed-difference-sets (0363d5b) | itself | abelian, 5 ≤ v ≤ 883, λ ∈ [−1, 454] | 70,543 / 22,325 (Gordon's labels) | 10.5281/zenodo.7473882 |

Observed in the local data (stage 1): A4 has exactly one λ = 0 row (N982) and no k = v row. So
**group-invariant weighing matrices over non-cyclic abelian groups (SDS with λ = 0, G non-cyclic) are in none of
Gordon's tables**: they live only in paper tables (B1, B2 below). That is the main gap this inventory targets.
CW source paper: Gordon, J. Algebraic Combin. 2026, https://doi.org/10.1007/s10801-026-01515-w (arXiv 1908.08447);
methods Arasu–Gordon–Zhang, Cryptogr. Commun. 2021, https://doi.org/10.1007/s12095-021-00492-0.

## B. Paper tables of group-invariant weighing matrices (λ = 0, all abelian groups)

Bridge (all of B): a G-invariant (G-developed) weighing matrix W(|G|, k) with G abelian is exactly D : G → {0,±1}
with DD⁽⁻¹⁾ = k, i.e. `HasSDS G k 0` (first row = D; k = s² automatically). No folding needed. CW(n,k) is G = Z_n.

### B1. Arasu–Hollon 2013, Table 14 ("Table of G-developed W(n,k)")
- Source: K. T. Arasu, J. R. Hollon, "Group developed weighing matrices", Australas. J. Combin. 55 (2013) 205–233,
  https://ajc.maths.uq.edu.au/pdf/55/ajc_v55_p205.pdf. Local: main folder `scratch/crosstables/data/papers/arasu-hollon-2013-ajc55.pdf`.
- Terms: journal open access (AJC), no data license; facts are free to use, cite the paper.
- Object: every abelian group G of order n < 100 (182 group rows, all abelian groups incl. cyclic), weights
  k = s² ∈ {4,9,…,100}, k < n: 1,022 cases. Labels . (known none), N (none, this paper), + / Y / K (exists), blank = open.
- Open: 98 (paper's count; my count of blank slots in the PDF text: 98). Of them 19 are cyclic (Z32, Z40, Z54, Z60,
  Z63, Z64×2, Z70, Z72, Z76, Z80×2, Z88, Z90×2, Z92, Z95, Z96×2: all inside Gordon's CW table A3, which supersedes
  them), **79 non-cyclic** (e.g. Z2×Z16, Z4×Z8, Z2×Z2×Z11 (3), Z3×Z3×Z5 (2), Z2×Z32 (4), Z4×Z16 (4), Z8×Z8 (4),
  Z2×Z2×Z16 (3), Z2×Z5×Z8 (3), Z4×Z4×Z5 (4), Z2×Z4×Z11 (4), Z2×Z2×Z2×Z11 (4), Z2×Z3×Z3×Z5 (4), Z2×Z2×Z23 (4),
  Z2×Z3×Z16 (3), …). Column positions are lost in the PDF text; the exact (G, k) list needs a careful read of the PDF
  (layout columns) in stage 2.
- Format: paper table (PDF), no machine-readable file.
- Tools used: Arasu–Seberry/Ma-type exponent bound (their Thm 4.2), multiplier (Thm 3.10), Kronecker, patching.
  Not used: field descent, character-value enumeration, exhaustive search. **Expected yield: high** — small v (< 100),
  λ = 0, non-cyclic: exactly where our quotient/coset-search engines (I16, v ≤ 36 in minutes) and the λ = 0 rules
  (C31-type) apply, and nobody seems to have run a computer search on the non-cyclic open cases.

### B2. Tan 2016/2018, Table 3 (updated Strassler table) and Table 4 (non-cyclic)
- Source: M. M. Tan, "Group invariant weighing matrices", Des. Codes Cryptogr. 86 (2018) 2677–2702,
  arXiv 1610.01914 (v4, 2018-03-02). Local: `scratch/crosstables/data/papers/tan-2016-group-invariant-weighing-1610.01914.pdf`.
- Table 3: CW(v, s²), v ≤ 200, s² ≤ 100 (Strassler 1997 updated; labels Y, ·, *, N, ?): cyclic only → fully inside
  Gordon's A3 (n < 1000, s ≤ 19). Nothing new for us.
- Table 4: settles about a dozen of B1's non-cyclic open cases (weights 9, 25, 36, 49, 64, 81; groups such as
  [2,2,11], [2,2,2,11], [2,2,23], [2,4,11], [2,2,19], [3,27], [2,32]; the extracted text garbles the row/column
  pairing). So B1 ∖ Tan Table 4 ≈ 65–70 non-cyclic open cases remain (exact list: stage 2, by hand from both PDFs).
- Terms: arXiv non-exclusive license; cite.

### B1+B2: exact open list (read from the rendered PDF pages 228–232 and Tan p. 35, 2026-11-28)
AH Table 14 open non-cyclic cells (79), minus Tan Table 4 (11: ([2,2,11],9), ([2,2,2,11],9), ([2,2,23],9),
([2,4,11],9), ([2,2,19],25), ([2,2,11],36), ([2,2,23],36), ([2,4,11],36), ([3,27],49), ([2,32],64), ([2,2,23],81);
every one of them is in the AH blank list, a consistency check) = **68 open (G, k), λ = 0**:

| n | G | open k |
|---|---|---|
| 32 | Z2×Z16 | 9, 25 |
| 32 | Z4×Z8 | 25 |
| 44 | Z2×Z2×Z11 | 25 |
| 45 | Z3×Z3×Z5 | 16, 36 |
| 48 | Z2×Z3×Z8 | 36 |
| 54 | Z2×Z3×Z3×Z3 | 49 |
| 54 | Z2×Z3×Z9 | 36, 49 |
| 63 | Z3×Z3×Z7 | 36, 49 |
| 64 | Z2×Z32 | 9, 25, 36 |
| 64 | Z2×Z2×Z16 | 9, 25, 36 |
| 64 | Z4×Z4×Z4 | 25 |
| 64 | Z4×Z16 | 9, 25, 36, 64 |
| 64 | Z2×Z4×Z8 | 25, 64 |
| 64 | Z8×Z8 | 9, 25, 36, 64 |
| 68 | Z2×Z2×Z17 | 36 |
| 72 | Z2×Z4×Z9 | 49 |
| 72 | Z2×Z2×Z2×Z9 | 49 |
| 72 | Z2×Z2×Z2×Z3×Z3 | 49, 64 |
| 72 | Z3×Z3×Z8 | 36, 49 |
| 72 | Z2×Z3×Z3×Z4 | 49 |
| 75 | Z3×Z5×Z5 | 16 |
| 76 | Z2×Z2×Z19 | 49 |
| 80 | Z2×Z5×Z8 | 9, 25, 36 |
| 80 | Z4×Z4×Z5 | 9, 25, 36, 64 |
| 81 | Z3×Z3×Z9 | 49 |
| 81 | Z3×Z3×Z3×Z3 | 49 |
| 81 | Z9×Z9 | 49 |
| 88 | Z2×Z4×Z11 | 25, 81 |
| 88 | Z2×Z2×Z2×Z11 | 25, 36, 81 |
| 90 | Z2×Z3×Z3×Z5 | 16, 36, 49, 64 |
| 92 | Z2×Z2×Z23 | 64 |
| 96 | Z2×Z3×Z16 | 25, 36, 49 |
| 96 | Z3×Z4×Z8 | 25, 64 |
| 98 | Z2×Z7×Z7 | 64 |
| 99 | Z3×Z3×Z11 | 49, 81 |
| 100 | Z2×Z2×Z5×Z5 | 25 |

Cyclic blanks of AH (19; Gordon A3 is authoritative for these): CW(32,25), (40,25), (54,49), (60,36), (63,49),
(64,25), (64,49), (70,36?), (72,49), (76,49), (80,25), (80,49), (88,25), (90,49?), (90,64?), (92,81), (95,49),
(96,25), (96,49) ("?" = column read from text layout, not certain). Only cells k ≤ 100, n < 100 were in scope of AH.
Not yet checked: later papers that may settle some of the 68 (Leung–Schmidt 2018 weight-9 structure, Ang 2003 thesis,
any post-2018 group-invariant paper): next entries.

### B notes
- Gordon's A3 (2026-11-12) already has all 19 AH cyclic blanks as No, and the 8 CWs of Tan's 2026 preprint
  (arXiv 2608.18468: CW(105,36), (140,36), (116,49), (120,49), (192,49), (140,64), (180,64), (196,64)) as No:
  A3 is current for cyclic groups; 14 CW opens remain with n < 200, s ≤ 10 (inside A3, already scanned).
- Leung–Schmidt, "Structure of group invariant weighing matrices of small weight", JCTA 154 (2018),
  https://doi.org/10.1016/j.jcta.2017.08.008 (preprint https://personal.ntu.edu.sg/bernhard/Publications/pub/UniqueDiffWeighing.pdf):
  every abelian G-invariant W of weight n is generated from a subgroup of order ≤ 2^(n−1); lower bound on n from
  invariant factors (Thm 8) needs ∏ v_i > 2^(n−1), so it decides none of the 68 (groups < 100). No table.
- Hollon's thesis (Wright State, "An investigation of group developed weighing matrices") could hold a wider table;
  the repository page returned 403, not seen. Ang's thesis "Group weighing matrices" (NUS 2003) is AH's ref [1];
  not online as far as found. Both are worth asking for only if B1 pays off.

## C. Reductions out of the DS table A1 (no new download)

### C1. Folding a DS over a Z2 direct factor (classical; new as an SDS bridge)
- If G = ⟨u⟩ × H with u of order 2 and D ⊆ G is a (v,k,λ) DS, write D = D0 + u·D1 (D0, D1 ⊆ H). The ring map
  u ↦ −1 sends D to X = D0 − D1 with entries in {−1,0,1} and XX⁽⁻¹⁾ = n + λ·(1−1)H = n. So
  **DS(v,k,λ) in Z2 × H ⇒ HasSDS H (k−λ) 0** (an H-invariant weighing matrix W(v/2, n)). Contrapositive kills the DS.
- Counts in A1 (local, 2026-11-12): 102,719 open; 50,215 with v even; **35,310 with a Z2 direct factor** (an invariant
  factor ≡ 2 mod 4); all have n square (the fold's (ΣX)² = n is the classical condition, so it is already applied).
  Only 121 have |H| = v/2 < 1000 (smallest: (400,190,90) → W(200,100) on H; (416,166,66) → W(208,100);
  (448,150,50) → W(224,100); (576,276,132) → W(288,144); (676,325,156) → W(338,169); (736,196,52) → W(368,144); …).
  No open DS has v < 200.
- Expected yield: low–medium. Gordon's DS exclusions already use the classical λ = 0 exponent bounds (Turyn,
  Lander, Ma, Schmidt field descent) on such quotients; but our engines decide whole SDS(H, n, 0) questions in
  non-cyclic H, which a table built from cyclic-CW knowledge may not. Worth a stage-2 pass over the 121 small ones.
- Also the general projection: DS in G, any quotient G/K, then fold if G/K has a Z2 factor:
  (G/K, image) is a DDS-like element; the fold gives XX⁽⁻¹⁾ = n + λ·|K|·(fold of G/K) = n again (fold kills G/K).
  So the weight-n weighing element lives on H' = (G/K)/⟨u⟩ with coefficients |X| ≤ |K|, not ternary unless K = 1.
  Ternary only for K = 1; the |K| > 1 case is our "SDS-like vector" setting, not an SDS row.

### C2. ±1 recoding (k = v)
- f = 1 − 2·1_D (D ⊆ G a (v,k,λ) DS) has ff⁽⁻¹⁾ = 4n + (v − 4n)G, so **DS(v,k,λ) ⇔ HasSDS G v (v − 4n)**; λ' = v − 4n.
  Exact equivalence (and every binary two-level-autocorrelation array is a DS or trivial). Menon/Hadamard DS
  (v = 4n) ⇔ SDS(v, v, 0) = perfect binary array ⇔ G-invariant Hadamard matrix.
- A4 has no k = v row; the question is the same as A1's, so the yield is that of our rules on k = v rows: low
  (classical DS tools are exactly what our rules generalize, and the support is all of G, so support-based rules
  — coset sums, zero patterns — give nothing extra).

## D. Binary two-level sequences / circulant Hadamard (k = v; all via C2, cyclic)

Bridge: C2 (`DS ⇔ HasSDS G v (v − 4n)`), cyclic G. Same questions as A1 where v < 100000; beyond that, only
these open-case lists exist. All are deep number-theory cases at huge v; our rules there are the same Schmidt /
Turyn / Lander tools (field descent, self-conjugacy) the lists were made with.

### D1. Circulant Hadamard (Ryser) open orders v = 4u²: SDS(Z_v, v, 0)
- Leung–Schmidt, "New restrictions on possible orders of circulant Hadamard matrices", DCC 64 (2012),
  https://doi.org/10.1007/s10623-011-9493-1, preprint https://personal.ntu.edu.sg/bernhard/Publications/pub/chdm.pdf
  (and chdmII.pdf); Borwein–Mossinghoff, "Wieferich pairs and Barker sequences II", LMS J. Comput. Math. 17 (2014),
  arXiv 1306.0045. Open: smallest u = 11715, 82005, 550605, 3854235, …; counts differ by source (1,371 for u ≤ 10¹³
  per Borwein–Mossinghoff, 423 of them later ruled out; 1,576 per a Leung–Schmidt paper). No full open list found
  online; Schmidt's data page https://personal.ntu.edu.sg/bernhard/CW/CW.html has only the u ruled out by
  Thm 3.1/3.5/3.10 (text files, 22 lines for Thm 3.5).
- v ≥ 5.5·10⁸: no search; only the rules apply, and they are the ones used. **Yield ≈ 0.** Not worth a download.

### D2. Perfect binary sequences, d ∈ {1, 2, 3, 4} (Jungnickel–Pott 1999; Schmidt 2016; Niu–Cao–Feng 2018)
- Jungnickel–Pott, "Perfect and almost perfect sequences", Discrete Appl. Math. 95 (1999) 331–359; Schmidt,
  "Sequences with small correlation", DCC 78 (2016) 237–267; Niu–Cao–Feng, arXiv 1804.03808 (2018).
- d = 1 (n ≡ 1 mod 4): none for 13 < n < 20605 (Broughton), Schmidt's conjecture beyond. d = 2 (n ≡ 2 mod 4): none
  for 6 < n < 12545, 4 cases left by Jungnickel–Pott, 3 solved by Niu–Cao–Feng (one left). d = 3, d = 4: partial.
  Each is SDS(Z_n, n, d) = cyclic DS (n, (n ± √(dn+n−d))/2, …). Where n < 100000 they are A1 rows already.
- **Yield ≈ 0** (huge n, classical tools exactly). List only for completeness.

## E. Other sequence/array families checked

- Perfect ternary sequences (Ipatov 1979; Høholdt–Justesen 1983; Ipatov's 2019 retrospective in Izv. VUZov
  Radioelektronika, https://doaj.org/article/afe319deb1f14551ac9c67a14e2d5f13): periodic autocorrelation 0 off the
  origin, entries 0, ±1 ⇔ CW(n, k) = SDS(Z_n, k, 0). Cyclic: inside A3 (n < 1000). No separate open table found.
- Perfect ternary arrays (Antweiler–Bömer–Lüke, IEEE IT 36 (1990) 696–705; Arasu–Dillon, in Difference Sets,
  Sequences and their Correlation Properties, Kluwer 1999, 1–15): PTA on Z_s × Z_t ⇔ HasSDS (Z_s × Z_t) k 0. Small
  sizes inside B1 (AH cite Arasu–Dillon as a source). No newer separate table found.
- Becker–Houghten–Haas, Brock TR CS-03-10 (2003), https://www2.cosc.brocku.ca/archive/node/171: PTA(60,25) over
  solvable (non-abelian) groups; abelian PTA(60,25) is in B1 (decided). Non-abelian: outside SDS.
- Tables of divisible difference sets (DDS): none public found (only families in papers). Bridge exists anyway:
  DDS(m,2,k,λ1,λ2) in Z2 × H with N = Z2: fold gives XX⁽⁻¹⁾ = k − λ1, i.e. HasSDS H (k−λ1) 0 (entries stay
  ternary because a coset of N has 2 elements). Generalizes C1 and the RDS fold (λ1 = 0). No table → no yield now.
- RDS in non-cyclic abelian groups: no public table found (Pott's 1996 survey, Arasu–Jungnickel–Ma–Pott 1995
  "RDS with n = 2", Discrete Math. 147, https://doi.org/10.1016/0012-365X(94)00226-9: theorems, no open list).

## F. Tables found that do NOT reduce to an SDS (the boundary)

| Table / list | Why not |
|---|---|
| Gordon RDS (A2) with n odd: RDS(255,·), (364,5), (465,·) | a fold needs a character of order 2 on N; order-n characters give cyclotomic, not ternary, values |
| Gordon RDS (A2) with m even, e.g. RDS(364, even n) | Z_2m has no Z2 complement: the fold is negacyclic (x^m = −1), a negaperiodic ternary sequence, not an SDS (its lift to Z_2m has autocorrelation −2k at the involution) |
| Odd-perfect / negaperiodic ternary sequences (Lüke–Schotten and successors) | same negacyclic reason |
| Partial difference sets: Ma's survey; De Winter–Neubert–Wang, abelian PDS with k ≤ 100 (arXiv 1703.00345 and sequels); Brouwer's SRG tables | DD⁽⁻¹⁾ contains D itself (λ−μ ≠ 0); only λ = μ (a DS) reduces, and those are in A1 |
| Almost difference sets, almost perfect sequences (Arasu–Ding–Helleseth–Kumar–Martinsen; Jungnickel–Pott 1999 "almost perfect") | two off-peak values; not constant λ (the RDS-equivalent ones are in A2) |
| General weighing matrices W(n,k) (Handbook Table V.2.85; Craigen/Kharaghani lists; Seberry's tables) | no group invariance, so no group ring element |
| Balanced (generalized) weighing matrices BGW(v,k,λ; C2), Kharaghani–Pender–Suda arXiv 2108.12593, Ionin–Kharaghani Handbook ch. | not group-developed in general; the group-developed ones are SDS(v,k,0) with DS support and sit inside A3/B1 |
| Hadamard matrices in general, Williamson / Goethals–Seidel, supplementary difference sets, two-circulant weighing matrices (Arasu–Kotsireas–Koukouvinos–Seberry, AJC 48 (2010)), periodic complementary ternary pairs (Georgiou–Stylianou arXiv 2610.39501) | several sequences jointly; a pair (A, B) is not one SDS (A + uB on G × Z2 needs AB* + BA* = 0 as well) |
| Non-abelian DS (Smith, Handbook), solvable/non-abelian group weighing matrices (Becker–Houghten–Haas 2003; Goldberger et al. arXiv 1903.00471 cohomology-developed) | our SDS lives on an abelian group (AddCommGroup); a cocycle twist is not a group ring element of an abelian group |
| Circulant Butson Hadamard BH(n,h), h > 2 (Schmidt's https://personal.ntu.edu.sg/bernhard/BH/BH.html) | entries are h-th roots of unity, not 0, ±1 |
| Barker sequences (aperiodic) | aperiodic; reduce to circulant Hadamard (Turyn) only for even length, which is D1 |
| "Ternary" sequences with ideal autocorrelation over GF(3) (Helleseth–Kumar–Martinsen 2001; Ludkovski–Gong CORR 2000-59) | "ternary" means values in cube roots of unity, not 0, ±1 |
| Gordon's covering designs | unrelated |

| Symmetric group weighing matrices (D = D⁽⁻¹⁾) | an extra symmetry condition; nonexistence of a symmetric one says nothing about HasSDS |

Addendum to E: Hollon–Rangaswamy–Setlur, "New families of optimal high-energy ternary sequences having good
correlation properties", J. Algebraic Combin. 50 (2019), https://doi.org/10.1007/s10801-018-0835-1: ternary
sequences with one zero and two-level autocorrelation = SDS(Z_v, v−1, λ). Families, no open table; A4 already has
877 such rows (k = v − 1: 199 Open, 624 No, 54 Yes).

## Summary (ranking, bridges, downloads)

| Rank | Table | Open entries | Chance our rules bite | Why |
|---|---|---|---|---|
| 1 | B1 Arasu–Hollon 2013 Table 14 minus B2 Tan Table 4 (non-cyclic, λ = 0) | 68 (G, k), n ≤ 100 | high | small v; non-cyclic groups nobody searched; only Thm 4.2-type bounds and multipliers were applied; our coset search, Z_p² line contractions (Z3×Z3×Z5, Z3×Z5×Z5, Z9×Z9, Z3⁴, Z2×Z7×Z7, Z2²×Z5², …), Ma/field descent all apply; published as open, AH ask for them |
| 2 | A1 DS via C1 fold (Z2 × H, any abelian H) | 35,310 (121 with \|H\| < 1000) | low–medium | one SDS(H, n, 0) decision can kill a DS; Gordon used the cyclic-CW knowledge and classical bounds, not non-cyclic searches |
| 3 | A3 CW (cyclic) | 2,622 | low (done) | stage 0: 1 hit (CW(195,10), C31) |
| 4 | A2 RDS (cyclic, n even, m odd) | 4 relevant of 22 | done | stage 0: 4 hits |
| 5 | D2 perfect binary sequences, D1 circulant Hadamard, C2 k = v recoding | lists of huge v | ≈ 0 | same classical tools, v ≥ 10⁴…10⁸ |

Bridge lemmas (Lean) per family:
1. B: `G`-invariant weighing matrix ↔ `HasSDS G k 0`: M g h = D (h − g), M Mᵀ = k·1 ↔ IsSDS k 0 D. Needs a
   matrix-side statement of "G-developed W(n,k)" that says what AH/Tan mean (their a_{g,h} = a_{g+x,h+x}); one lemma.
2. C1: DS(v,k,λ) in `ZMod 2 × H` → `HasSDS H (k − λ) 0` (needs a DS definition matching A1).
   Generalization (DDS fold): D ⊆ ZMod 2 × H with DD⁽⁻¹⁾ = k + λ1(N − 1) + λ2(G − N) → `HasSDS H (k − λ1) 0`; RDS is λ1 = 0.
3. C2: DS ↔ `HasSDS G v (v − 4n)` (±1 recoding); D1/D2 are its cyclic instances.
4. Stage-0 bridges (CW ↔ HasSDS (ZMod n) k 0; RDS(m,2,k,λ), m odd → SDS(m,k,0); RDS n even → n = 2) stay as listed
   in `crosstables/work/hits/summary.md`.

Downloads for stage 2: none needed for rank 1 (both PDFs are local; the 68-case list above is a manual
transcription and should be re-read once against the PDFs, e.g. by the refuter). Optional, user's call:
Hollon's thesis (OhioLINK ETD `wright1278891484`) in case it has a wider table; a refresh of Gordon's four repos
(site says the databases are being retired; Zenodo DOIs above are the permanent copies). Nothing for ranks 2–5.
