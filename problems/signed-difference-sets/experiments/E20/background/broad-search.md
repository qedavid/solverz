# Cross-tables stage 2: broad web search for open-case tables (2026-11-28)

Exploration, nothing counts. Excludes inventory.md finds (A1–A4, B1, B2, D1, D2, E, F) unless newer/larger.
Format per find: object; source; maintainer/date; entries/open; format; groups; definition.

## G1. Circulant Butson Hadamard BH(Z_n, h), n, h <= 100 (newer/larger than inventory F's mention)
- Source: Tai Do Duc, "Necessary conditions for the existence of group-invariant Butson matrices and a new family
  of perfect arrays", arXiv 1903.07334 (2019; later in DCC?); open list online at
  https://personal.ntu.edu.sg/bernhard/BH/BH_open_cases.txt (page https://personal.ntu.edu.sg/bernhard/BH/BH.html),
  maintainer B. Schmidt (NTU), no date on page.
- Entries: all (n, h) with 1 <= n, h <= 100 (10,000 cells); **open: 2,687** (paper abstract). Format: one plain-text
  list of (row, col) pairs grouped by first coordinate 6..100 (row is presumably h, col n; check).
- Groups: cyclic.
- Object: n×n circulant H with entries h-th roots of unity, HH* = nI; i.e. f: Z_n -> mu_h with
  sum_x f(x) conj f(x+g) = 0 for g != 0. h = 2 is circulant Hadamard; h = 4 relates to ternary? (no: quaternary).
- Bridge note: borderline (entries roots of unity). For h = 2m with ... a fold via mu_h -> {±1} is not a ring map;
  likely out of reach unless a ±1 / 0 reduction exists (e.g. h even and the "real part" trick). Let the checker judge.

## G2. Quaternary Legendre pairs (open even lengths <= 100)
- Sources: Kotsireas–Koutschan–Winterhof (2025 table), Jedwab–Pender (2025 table, "Quaternary Legendre pairs II",
  arXiv 2408.16318); 2026 updates: arXiv 2609.04589 (lengths 42,46,52,58,66,72,80 settled), arXiv 2609.25573 (64).
- Open: 14 even lengths <= 100 per Kotsireas–Koutschan–Winterhof (arXiv 2408.08472 v2, 2025-03): 42, 46, 52, 58, 64,
  66, 70, 72, 76, 80, 88, 92, 94, 100; Lebedev arXiv 2609.04589 settles 42,46,52,58,66,72,80; Verma arXiv 2609.25573
  settles 64 => **open <= 100: 70, 76, 88, 92, 94, 100 (6)**. Jedwab–Pender families (escholarship qt71m2d1sj).
- Groups: cyclic Z_l. Object: two sequences A, B over {±1, ±i} of length l with PAF_A(s) + PAF_B(s) = -2 for s != 0.
- Borderline: a pair (two sequences jointly), quaternary alphabet.

## G3. Binary Legendre pairs (cyclic), open odd lengths < 200
- Sources: Kotsireas–Koutschan–Bulutoglu–Turner, "Legendre pairs of lengths l ≡ 0 (mod 5)", Spec. Matrices 2023,
  https://doi.org/10.1515/spma-2023-0105, arXiv 2111.02105 (open list: 115, 145, 159, 161, 169, 175, 177, 185, 187,
  195; one arXiv version says 11). Earlier: Balonin–Đoković (20 undecided -> 17), Turner et al. arXiv 2101.10918 (77),
  RICAM rep22-05 (85, 87). Later updates possible (check 2024–2026 papers: "new lengths Legendre pairs").
- Open: 10 (or 11) lengths < 200. Groups: cyclic Z_l, l odd. Paper text list.
- Object: A, B in {±1}^l with PAF_A(s) + PAF_B(s) = −2 for all s != 0 (equivalently, a pair of SDS-like ±1
  sequences whose summed autocorrelation is constant). Borderline: a pair, not one sequence.

## G4. Turek–Goyeneche circulant "generalized conference/Hadamard" matrices
- Source: O. Turek, D. Goyeneche, "A generalization of circulant Hadamard and conference matrices", LAA 569 (2019)
  241–265, arXiv 1603.05704. All solutions computed up to n = 50; conjecture n = 2d + 2.
- Object: circulant C with diagonal d >= 0, off-diagonal ±1, CC^T = (d² + n − 1)I. As a group ring element:
  D = d·1 + f, f : Z_n∖{0} → {±1}, DD^(−1) constant. d = 0: SDS(Z_n, n−1, 0) (circulant conference; only n = 2);
  d = 1: SDS(Z_n, n, 0)-type (circulant Hadamard). General d: entry set {d, ±1}, small integers.
- Open: a conjecture (all n with n != 2d+2), no table of open (n,d) seen on the abstract page; PDF may have one.
- Groups: cyclic. Borderline-relevant (single sequence, entries small integers; for d = 0 exactly an SDS).

## G5. Perfect s × t binary arrays summary (Chan–Siu 1991) and the smallest undecided PBA sizes
- Sources: W.-K. Chan, M.-K. Siu, "Summary of perfect s × t arrays, 1 ≤ s ≤ t ≤ 100", Electron. Lett. 27 (1991)
  (https://scilit.com/publications/971f4d22697f659ca78c368764b7090f); Jedwab–Davis, Electron. Lett. 29(1) 1993
  (ruled out 2×2×3×3×9 and 4×3×3×9, the two smallest undecided sizes then).
- Object: PBA(s×t) = ±1 array with zero periodic out-of-phase autocorrelation = Menon DS in Z_s × Z_t =
  SDS(Z_s×Z_t, st, 0). Abelian, 2D. Already inside A1 (Gordon DS table covers all abelian v < 100000) => superseded,
  unless the summary lists sizes A1 has as open. Low value; note only.
- Davis–Jedwab "A summary of Menon difference sets" (Congr. Numer. 1993; https://core.ac.uk/download/232769844.pdf):
  open abelian Menon DS groups (e.g. N = 2·3^6...), no table beyond that; Gordon A1 supersedes for v < 10^5.

## G6. Periodic Golay pairs, undecided lengths
- Sources: Đoković–Kotsireas, "Some new periodic Golay pairs" (arXiv 1310.5773; smallest undecided 68), later note
  (-> 90); Lumsden–Kotsireas–Bright, "New results on periodic Golay pairs", arXiv 2408.15611 (v3 2025-03):
  exhaustive to 72, first length-90 pairs; **smallest undecided now 106**; list of further undecided lengths in the
  paper (to extract). Charm bracelets paper arXiv 1405.7328.
- Object: A, B in {±1}^v with PAF_A(s) + PAF_B(s) = 0 (s != 0). Cyclic. Pair (borderline).

## G7. D-optimal designs / SDS 2-{v; r, s; λ}, open orders
- Sources: Đoković–Kotsireas, "D-optimal matrices of orders 118, 138, 150, 154 and 174" (Springer 2015, arXiv
  1408.6116): all feasible orders < 200 except 198 (v = 99); arXiv 2610.33418 (2026) claims order 198 and new SDS for 170.
- Open: possibly none < 200 now; above 200 open orders listed in Đoković–Kotsireas papers. Pair of circulant
  ±1 sequences with PAF_A + PAF_B = 2 (supplementary DS). Borderline (pair).

## G8. Ternary complementary pairs (aperiodic), Gysin–Seberry table
- Source: M. Gysin, J. Seberry, "On ternary complementary pairs", AJC 23 (2001) 153,
  https://ajc-new.maths.uq.edu.au/pdf/23/ocr-ajc-v23-p153.pdf: all lengths <= 20, weights <= 40 settled (no opens);
  Koukouvinos–Simos AJC 50 (2011) 97–112 extends. Periodic complementary ternary pairs weight 9: complete spectrum,
  arXiv 2610.39501 (already in inventory F).
- Aperiodic pair; out of SDS. Boundary only.

## G9. Gordon, "On difference sets with small λ", J. Algebraic Combin. (2021), arXiv 2007.07292
- Table 4: **6 open (v, k, 3) DS** with k < 10^10 (smallest (4761,120,3)? v = 3²·23² = 4761, k = 120, n = 117), plus
  λ = 2 analysis; via C2 recoding each is SDS(Z or abelian, v, v−4n). Note: paper says the La Jolla DS
  repository covers v up to 10^6 (inventory A1 says v < 100000: the checker should confirm which). Huge v; low yield.
- Baumert–Gordon, "On the existence of cyclic difference sets with small parameters" (arXiv math/0304502):
  cyclic DS k <= 300; open e.g. (419,133,42), (465,145,45), (1561,105,7), (2185,105,5), (1111,111,11): inside A1.

## G10. Gordon, "Cyclic relative difference sets and circulant weighing matrices", JAC 63:24 (2026), arXiv 2501.14924
- This is the source paper of A2/A3 (inventory cites the DOI). Extends Lam 1977 (k <= 50) and Pott 1995 searches.
  Nothing new beyond A2/A3.

## G11. Two-weight codes database (E. Chen, Kristianstad)
- URL http://www.tec.hkr.se/~chen/research/2-weight-codes/ (search.php); connection refused 2026-11-28 (possibly
  retired). Projective two-weight [n,k]_q codes ⇔ PDS/SRG Cayley graphs in elementary abelian groups.
  Lists known codes, not explicitly open cases. PDS: does not reduce to SDS (inventory F). Boundary.

## G12. **He–Wu 2026: nonexistence for SDS, applied to Gordon's SDS database (directly relevant, newer than A4)**
- Source: Zhiwen He, Jiayan Wu, "Nonexistence results and constructions for signed difference sets",
  arXiv 2608.22936 (v1 2026-08-24, v2 2026-09-20). Code + data: GitHub zhiwenhe94/sds-open-case-verification
  (fixed sds.json snapshot of Gordon's site, accessed 2026-08-23; outputs per-case exclusions with witnesses).
- Counts: 67,823 open group-specific entries with 9 <= v <= 499 (non-isomorphic groups counted separately);
  excluded 45,361: self-conjugate prime 44,872 (Thm 3.2: p^j ≡ −1 mod m | exp ⇒ v_p(k−λ) even), C2-quotient 456
  (Thm 4.2: |G| even ⇒ k−λ square), near-full-support parity 29 (Thm 4.4, k = v−1, mod 8), small-defect parity 4
  (Thm 4.7, C_p^m, v−k <= m, mod 8). **Remaining 22,462 open** (repo README confirms; `count_open_cases.py --write-csv`
  writes remaining_open_cases.csv; repo holds sds.json copied unmodified from Gordon, SHA-256 checked). Constructions settle 3: SDS(64,22,6) in C2^6,
  SDS(256,106,42) in C2^8, (125,28,3) in C5^3.
- Earlier: He–Chen–Ge, "New constructions of signed difference sets", arXiv 2306.05631 (2023): PDS/product/
  cyclotomy constructions (existence results; may flip A4 opens to Yes).
- Caution for the checker: compare against A4's "22,325 open (Gordon's labels)"; He–Wu's 67,823 "open" may be
  counted before Gordon's own labels or per group; overlap with our P2 results must be checked (priority/credit).

## G13. Misc DS-side leads (small)
- Kajiura–Matsumoto, arXiv 2512.24597 (2025-12): claims (120,35,10) DS nonexistence (the long-open nonabelian case;
  abelian ruled out long ago). Nonabelian: outside SDS.
- Gordon, "Modular Golomb rulers and almost difference sets", arXiv 2408.16721 (v3): ADS existence questions,
  computations; λ = 0 ADS = modular Golomb rulers; Buratti–Stinson arXiv 2007.01908 settles k <= 11. ADS: two-level,
  inventory F boundary. Nowak survey on ADS arXiv 1409.0114 (open problems section).
- Jungnickel–Schmidt "Difference sets: an update" (1997), https://personal.ntu.edu.sg/bernhard/Publications/pub/update1.pdf
  (password-protected PDF); old, superseded by A1.
- Negacyclic weighing matrices NCW(n,k): student poster with a table, https://colindesmarais.github.io/Math_Poster.pdf
  (open in general; negacyclic = inventory F boundary).
- Complex generalized weighing matrices survey, arXiv 2309.07522 (2023): may have tables of circulant/group-developed
  complex (unit) weighing matrices; not checked in detail (see G15 if found).

## G14. Complex generalized weighing matrices CGW(n, w; k), Egan survey
- Source: R. Egan, "A survey of complex generalized weighing matrices and a construction of quantum error-correcting
  codes", arXiv 2309.07522 (v2 2023-11). Appendix Tables 2–6: all n <= 15, 1 <= w <= n, k ∈ {2,…,6}; E/N/"?".
  Open count not read (e.g. CGW(12,9;3), CGW(13,9;3), CGW(15,7;3) open).
- Object: n×n W over {0} ∪ <ζ_k> with WW* = wI. NOT group-developed (general matrices). Boundary (like general W(n,k)).

## G15. Complex (quaternary) Golay pairs; Hadamard-type open orders (boundary)
- Complex Golay pairs: exhaustive to length 28 (Bright–Kotsireas–Heinle–Ganesh, arXiv 1907.11981, 1805.05488);
  no open list < 28 (aperiodic pairs, boundary). Phased unitary Golay pairs (DCU preprint
  https://doras.dcu.ie/31213/): "smallest undecided length 94".
- Hadamard matrices: open orders <= 2000 were 668, 716, 892, 1132 (status disputed 2026: arXiv 2610.27175 survey
  "Recent progress in the construction of Hadamard matrices"); skew Hadamard first missing 1252 (database paper
  arXiv 2411.18897, "A database of constructions of Hadamard matrices", Sage). Williamson: nonexist 35, 47, 53, 59;
  good matrices exist for odd n <= 51 iff n ∉ {41,47,49,51} (arXiv 2605.08661?); quasi-Williamson order 47 open
  (⇔ NG-pairs length 94). All several-sequence or non-group objects: boundary.
- Cyclic Hadamard DS (4n−1, 2n−1, n−1): open v < 10000 per Baumert–Gordon: 3439, 4355, 8591, 8835, 9135, 9215,
  9423 (inside A1, cyclic v < 10^5).

## G16. Equiangular tight frames, Fickus–Mixon living tables
- Source: M. Fickus, D. Mixon, "Tables of the existence of equiangular tight frames", arXiv 1504.00253 (v2 2016-06;
  "living" document). Real and complex ETF(d, n) existence for small d, n; open pairs marked in end tables.
- Object: n unit vectors in C^d (or R^d), |<φ_i, φ_j>| constant, tight. Harmonic ETFs ⇔ difference sets in abelian
  groups (characters restricted to a DS); real ETFs ⇔ certain SRGs. Not group-ring with ±1 entries in general;
  boundary. Open-case count not read.

## G17. OEIS
- Searches "circulant weighing" (no hits), "difference set" exist (16 hits: A217332 orders of Hadamard cyclic DS,
  A333852/A335865 Singer DS, …). No OEIS entry found that lists open existence cases for these objects.

## G18. Hollon's MS thesis is online (inventory B1 note said 403)
- J. R. Hollon, "An investigation of group developed weighing matrices", MS thesis, Wright State 2010,
  https://corescholar.libraries.wright.edu/etd_all/361 (PDF 362 KB). Abstract: 318 decided, **98 open of 1,022**
  (order, weight < 100): the same table as Arasu–Hollon 2013 (B1). No wider table. Nothing new.

## G19. Integer weighing matrices IW(n,k) (Goldberger–Ben-Av–Dula–Strassler, arXiv 2603.17552, 2026-03)
- Integer orthogonal matrices MM^T = kI; classification of small IW(n,k); solved symmetric W(23,16), W(28,25),
  W(30,17), antisymmetric W(28,25). Not group-developed; boundary. (Group-developed integer version would be
  X ∈ Z[G], XX^(−1) = k: the "SDS-like vector" setting.)

## G20. Generalized bent functions (Z_2^n → Z_q, Z_m^n → Z_m), KSW open case
- Kumar–Scholtz–Welch (1985) open case: n odd, m ≡ 2 mod 4. Nonexistence: Leung–Schmidt (JCTA 2019,
  https://personal.ntu.edu.sg/bernhard/Publications/pub/BentFunctions.pdf), Leung–Wang "(m,n)-generalized bent",
  arXiv 1908.00842; arXiv 1507.06886; 2026: arXiv 2605.14895 (Z_3^n → Z_m), 2605.13558, 2604.01673; Li–Ying–Zhang
  construction claim (https://faculty.hfut.edu.cn/_resources/group1/M00/00/21/rB_zSGp8lFmABl5zAAIR78MT4AU310.pdf).
- Object: f: G → Z_m with |Σ_x ζ_m^{f(x)} χ(x)|² = |G| for all χ ⇔ BH(G, m) group-invariant (G = Z_m^n or Z_2^n).
  Open: infinite families, no finite table. Boundary (roots of unity).
- Related: Hernando? "Generalized partially bent functions, generalized perfect arrays and cocyclic Butson
  matrices" arXiv 2207.05735.

## G21. Golay transversals / (2m,2,2m,m) RDS in Q(H,g) (Schmidt–Tan 2013, appendix table)
- Source: B. Schmidt, M. M. Tan, "Construction of relative difference sets and Hadamard groups" (preprint
  2013-03-12; published DCC 2014?), https://personal.ntu.edu.sg/bernhard/Publications/pub/QuaternionRDS.pdf.
- Appendix: all abelian H of order divisible by 4, up to 400, that do not admit Golay transversals or are open:
  114 group rows, **~44 open ("?")**, e.g. (2)(2)(17), (2)(2)(25), (2)(2)(5)(5), (3)(4)(9), (3)(3)(3)(4), (2)(2)(29),
  (2)(2)(2)(17), (2)(2)(37), (2)(2)(41), (2)(2)(5)(9), (2)(2)(3)(3)(5), …, (7)(7)(8), (2)(2)(2)(7)(7), (3)(3)(4)(11).
  Also a separate text table for m <= 100 in central products of Z4 with abelian groups.
- Object: Golay transversal of abelian H (|H| = 2m) w.r.t. g of order 2: A, B ∈ Z[H] supported on a transversal
  of <g>, coefficients ±1, with |χ(A)|² + |χ(B)|² = |H| for all χ with χ(g) = −1 ⇔ (2m,2,2m,m) RDS in the
  (nonabelian) Q(H,g) ⇔ Hadamard group. Pair + character condition on "odd" characters. Borderline: the fold
  A − g·A … is negacyclic-type (χ(g) = −1), like inventory F's RDS with m even.

## G22. Small boundary notes
- Costas arrays (distinct displacement vectors; aperiodic autocorrelation <= 1): existence open for n = 32, 33
  (smallest); Drakakis et al. enumerations to n = 29. Not group-ring; boundary.
- Schmidt–White conjecture: all two-weight irreducible cyclic codes = known families + 11 sporadic examples
  (FFA 8 (2002) 1–17); open as conjecture, computer-verified ranges. ⇔ cyclotomic SRGs/PDS. Boundary.

## G23. Divisible design graphs (DDG) and divisible design Cayley graphs (= DDS) tables
- Panasenko–Shalaginov, "Classification of divisible design graphs with at most 39 vertices", arXiv 2109.12805
  (JCD 2022): all proper DDGs v <= 39 enumerated except 3 tuples: (32,15,6,7,4,8), (32,17,8,9,4,8),
  (36,24,15,16,4,9); the last later settled (arXiv 2502.12503, 2111.10799) => **2 open (v <= 39)**.
- Crnković–Švob, "New constructions of divisible design Cayley graphs", arXiv 2107.08536: Cayley DDGs classified
  for v <= 27 (any group); Kabanov et al. "On divisible design Cayley graphs" arXiv 1906.12162 (Cayley DDG ⇔ DDS
  relative to a subgroup); Deza survey arXiv 2103.00228 (Kabanov–Shalaginov).
- Object: graph with v = mn vertices, valency k, any two vertices in the same class (n classes of size m... (v,k,λ1,λ2,m,n))
  have λ1 common neighbours, in different classes λ2. Cayley over G with classes = cosets of N ⇔ DDS
  DD^(−1) = k + λ1(N−1) + λ2(G−N). Bridge (inventory E): DDS in Z2 × H with N = Z2 ⇒ SDS(H, k−λ1, 0).
  Open tuples are for general graphs (not necessarily Cayley); small. Low yield, but the DDS fold applies directly.

## G24. Circulant partial Hadamard matrices (CPHM)
- Craigen–Faucher–Low–Wares, "Circulant partial Hadamard matrices", LAA 439 (2013/14), doi 10.1016/j.laa.2013.09.004:
  table of max m (rows) for small n, by row sum r; Lin–Phoa–Kao, Statistica Sinica 27 (2017) 1715–1724,
  doi 10.5705/ss.202016.0254 (new lower bounds, r = 0, 2); Craigen BIRS 2022 slides "Critical CPH"
  (https://www.birs.ca/workshops/2022/22w2245/files/Rob%20Craigen/CriticalCPH.pdf).
- Object: m×n matrix of the first m cyclic shifts of a ±1 sequence a with HH^T = nI_m, i.e. PAF_a(s) = 0 for
  1 <= s < m (cyclic). Open = exact maxima for some n. Partial correlation condition; not an SDS (only some shifts).

## G25. Perfect Lee codes / Golomb–Welch (group ring with 0, ±1 structure; boundary)
- Horak–Kim survey "50 years of the Golomb–Welch conjecture", arXiv 1706.03589 (IEEE IT 2018); radius 2 linear:
  Qureshi arXiv 1804.09290; Leung–Zhou arXiv 2210.03361, 2210.04550 (almost perfect Lee codes); 2026 claim of full
  resolution for arbitrary centre sets: Chen–Huang–Luo arXiv 2610.34291 (unverified).
- Linear perfect Lee code ⇔ abelian G, S = {0, ±g_1, …, ±g_n} with S·T = G type factorization (group ring
  equations, Leung–Schmidt style). Not a correlation condition; boundary.

## G26. Meta-source: Handbook open-instance lists, as used by Rosin (CPro1)
- C. D. Rosin, "Using code generation to solve open instances of combinatorial design problems", arXiv 2501.17725
  (2025-01): 16 design types with Handbook (Colbourn–Dinitz 2nd ed.) open-instance lists; solved some for symmetric
  and skew weighing matrices, equidistant permutation arrays, packing arrays, balanced ternary designs, Florentine
  rectangles. Symmetric/skew weighing matrices W(n,k) (not group-developed): Handbook Table V.2.x open lists. Boundary.
- OD(28) open: OD(28;1,4,9,9), (1,8,8,9), (2,8,9,9), (3,6,8,9), (4,4,4,9) (four-variable designs, AJC paper
  https://ajc-new.maths.uq.edu.au/pdf/13/ocr-ajc-v13-p197.pdf?); OD(32), OD(40) tuples: Tayfeh-Rezaie
  https://math.ipm.ac.ir/~tayfeh-r/papersandpreprints/od32-40.pdf. Orthogonal designs: not group objects. Boundary.

## G27. Two-block supplementary difference sets (v; r, s; λ) (Đoković)
- Đoković, "Cyclic (v; r, s; λ) difference families with two base blocks and v <= 50", arXiv 0707.2173 (Ann. Comb.
  2011): settled for v <= 40; 23 undecided for 40 < v <= 50, several settled (e.g. (45;18,10;9), (45;22,22;21),
  (47;21,12;12)); 2023 follow-up proves 8 of the 23 (difference-families paper, see search). Đoković–Kotsireas
  "Compression of periodic complementary sequences" arXiv 1302.0571: 227 feasible parameter sets, first unknown v = 68.
- Object: X, Y ⊆ Z_v with XX^(−1) + YY^(−1) = (r + s − λ) + λZ_v. Cyclic pair; boundary (a pair) but the ±1
  recoding gives two ±1 sequences with PAF_a + PAF_b constant: periodic complementary-type.

## Summary (2026-11-28)

Ranking by size of the open list (open counts as stated by the sources; ~ = my count/inference):

| # | Find | Object | Groups | Open | Reach (first guess, for the checker) |
|---|---|---|---|---|---|
| 1 | G12 He–Wu 2026 (SDS, v <= 499) | SDS itself | abelian | 22,462 (of 67,823) | direct: it is A4 re-counted after 4 new criteria; compare with our results/P2 |
| 2 | G1 Duc/Schmidt BH(Z_n,h), n,h <= 100 | circulant Butson Hadamard | cyclic | 2,687 | roots of unity; only via a reduction (h even?) |
| 3 | G21 Schmidt–Tan Golay transversals, |H| <= 400 | ±1 pair, odd-character condition (RDS in Q(H,g)) | abelian H (nonabelian RDS) | ~44 | negacyclic-type; borderline |
| 4 | G3 Legendre pairs, l < 200 | ±1 pair, PAF sum −2 | cyclic | 10 (or 11) | pair |
| 5 | G2 quaternary Legendre pairs, l <= 100 | {±1,±i} pair | cyclic | 6 (70,76,88,92,94,100) | pair |
| 6 | G9 Gordon small λ, (v,k,3), k < 10^10 | DS | cyclic/abelian | 6 | via C2 recoding, huge v |
| 7 | G26 OD(28) | orthogonal designs | none | 5 | no |
| 8 | G15 Hadamard / skew / Williamson / good | matrices, quadruples | — | a few orders | no |
| 9 | G23 DDGs v <= 39 | divisible design graphs (DDS when Cayley) | any | 2 | DDS fold if Cayley over Z2 × H |
| 10 | G6 periodic Golay pairs | ±1 pair, PAF sum 0 | cyclic | smallest undecided 106 (list in paper) | pair |
Also: G14 CGW(n,w;k) n <= 15 (count unread), G16 ETF tables (count unread), G24 CPHM maxima, G27 two-block SDS
(v <= 50: <= 15 undecided), G7 D-optimal (order 198 maybe settled 2026), G18 Hollon thesis (= B1, 98 open).
