# Credit checks log (2026-12-01)

Open credit points and unverified bib entries of P2 (completeness-b "Undecided" 4, completeness-a credit checks).
Rule (frame.md): credit at the statement, to whoever was first; ours stays ours; no hedging; no theorem number or
content not seen in the source. Not touched: sections/method.tex (another agent).

## Points

### 1. FLSS theorem number for prop:maedge (characters.tex)

- Source seen: the authors' preprint (personal.ntu.edu.sg/bernhard/Publications/pub/HDS.pdf, dated 2013-09-11, text
  extracted): Section 5 "A Necessary Condition", Theorem 5.1 (2a > 3b for cyclic Sylow 3-subgroup); its proof derives
  D = (1 − w)Y + ZP (eq. 15), the image in G/P is ≡ 0 mod 3, "since D has coefficients 0, 1 only, this implies D = PZ",
  contradiction with Result 2.1; Remark 5.2 extends the step to any prime p with cyclic Sylow p-subgroup.
- Journal version (J. Algebra 403 (2014) 29–47, DOI 10.1016/j.jalgebra.2013.11.027, PII S0021869314000441; Crossref:
  Elsevier open archive since 2018-02-01): ScienceDirect, its PDF link, the NUS repository copy and the Wayback copy all
  refused (403 / blocked). Journal numbering not seen.
- Verdict: number not confirmed for the journal version. Text unchanged ("the G/P step of [flss]", no number).
- For the user: open the ScienceDirect page (free, open archive) and check that the step is in the proof of Theorem 5.1
  and in Remark 5.2 there; then prop:maedge can read "(proof of Theorem 5.1 and Remark 5.2 of [flss])".

### 2. C106, prop:splitsearch (moved-to-appB.tex)

- Sources seen (via the reviews): R96 n07 (2026-11-25; Miller arXiv:2511.10231 Thm 1 opened, Gordon 2007.07292 Lemma 2,
  Schmidt field descent, He–Wu 2608.22936v2, Gordon 2212.10630v1; five searches): the orbit reduction is Arasu–Ma 2001
  Thm 2 (via Miller), "not found anywhere: the q = 2 split W with autocorrelation nδ and its search certificate".
  R105 F7 (2026-11-28; Miller, Tan 2026 arXiv:2608.18468 text, one more search): "C106 (the split W and its
  certificate 'not found in print'): no contrary source". Nearest known: Schmidt–Smith JCTA 120 (2013) Lemmas 6.2–6.3
  (the (1 − g)-part at an involution for CW, R96 n07 under C98) – a different object (no λ, no complement W, no search).
- Verdict: ours (two independent credit checks, no prior source). The cover's credit (multiplier orbits, as
  prop:forced, which cites Arasu–Ma) was already in place.
- Change: "the function W and its search we did not find in print" → "the function W and its search are ours".
  (claims/C106.md's "credit to be confirmed by the refuter" is now confirmed by R105 F7: records, not the paper.)

### 3. Leung–Schmidt "Result 2.5" for thm:kronecker (descent.tex)

- Source seen: Leung–Schmidt, "The field descent method", authors' version (personal.ntu.edu.sg/bernhard/Publications/
  pub/field.pdf, text extracted). Result 2.5: "The following 'multiplier lemma' is from [1, Lemma 1]" ([1] = Arasu–Ma,
  DCC 15 (1998) 223–230): G = ⟨a⟩ × H, o(a) = u, (|H|, n) = 1, |χ(D)|² = n for all χ with χ(a) of order u, σ_t fixes
  every prime ideal above n ⇒ D^(t) = (−1)^ε b D + Σ_i (subgroup of order p_i)·x_i. With G = ⟨a⟩ = Z_p this is
  thm:kronecker's core; the odd order of t removes the sign and gives the fixed translate.
- Verdict: right result, right number (in the authors' version; the journal DCC 36(2) (2005) 171–188 is paywalled, its
  numbering not seen). The header already credits the origin, Arasu–Ma [Lemma 1]. No text change.
- The confusion with C23: C23.md's "Leung–Schmidt Result 2.5" is a different paper, "New restrictions on possible orders
  of circulant Hadamard matrices" (personal.ntu.edu.sg/bernhard/Publications/pub/chdm.pdf, opened now): its Result 2.5
  [Turyn] is AĀ ≡ 0 mod t^(2b), t self-conjugate mod m ⇒ A ≡ 0 mod t^b. So both "Result 2.5" are correct, in two papers.
  P2 does not cite chdm; for C23 it cites Turyn [Lemma 3, Thm 6] (point 8).
- Bib: leung-schmidt gets number 2, pages 171--188 (Crossref).

### 4. He–Wu "Thm 3.2" in thm:turyn's heading (characters.tex)

- Source seen: He–Wu, arXiv:2608.22936v2 (PDF from arxiv.org, text extracted; v1 2026-08-24, v2 2026-09-20). Numbered
  results: Lemma 2.1, 2.2, 3.1; Theorem 3.2; Cor. 3.3; Lemma 4.1; Thm 4.2; Thm 4.4; Cor. 4.5; Thm 4.7; Rem. 4.9;
  Def. 5.1; Prop. 5.2; Lemma 5.5; Thm 5.6; Rem. 5.7, 5.8. Theorem 3.2: m | exp G, p^j ≡ −1 (mod m) ⇒ v_p(n) even (proof
  by prime-ideal valuations of χ(D), one character of order m). This is the odd-valuation test, as C5, R96 s1/n02, R121
  and the Gokanakonda passage say. No theorem of He–Wu states the congruence of coset sums (or coefficients) modulo
  p^j; §3 calls the method "classical ... see Turyn [10]".
- The signed congruence: Lander 1983 Thm 4.17 is stated for integral group matrices (R96 s1, opened in the library), so
  it already covers SDS contractions; the heading cites it. The case H = G, j = 1 for SDS is Gokanakonda Thm 3.1,
  credited in the text below the result.
- Verdict: He–Wu has no signed Turyn congruence; the heading's citation was wrong.
- Changes: thm:turyn heading drops "for signed difference sets [he-wu, Thm. 3.2]" (now "Turyn [turyn]; see [lander,
  Thms. 4.17, 4.33]"). The text's later use, "If v_p(n) is odd, no signed difference set meets these hypotheses
  [he-wu, Thm. 3.2]", is correct and stays. census.tex §9 open-case list: "An odd power is excluded by the argument
  behind Result thm:turyn" → "An odd power is excluded by He and Wu's Theorem 3.2 [he-wu]" (credit at the statement).
- Also checked (frame §4): prop:maedge's "there the coefficients 0 and 1 force D = PZ, which is impossible" matches the
  preprint verbatim in substance ("since D has coefficients 0, 1 only, this implies D = PZ ... impossible by Result 2.1").

### 5. thm:rigid's "ours" wording (characters.tex)

- Sources seen: AGZ arXiv:1908.08447v3 (2021-05-11; PDF, text extracted): Thm 2.2 is Lander's self-conjugacy theorem in
  group-ring form; the remark "If Theorem 2.2 applies with p^a = s, then the trivial solutions are the only ones" follows
  **Lemma 2.5** (intersection numbers), not Thm 2.2. Tan arXiv:1610.01914 (PDF): Thms 4.6 and 4.10 are the λ = 0
  (integer weighing matrix) nonexistence theorems whose proofs use π(E) = ±k (rigid image). Turyn 1965 (msp.org PDF,
  open): Lemma 3 with the remark after it, Thm 6 (coset sums divisible by m); no statement of the image's shape.
  Miller arXiv:2511.10231 (HTML): Lemma 2 is a coefficient bound, not the shape. Via R96 s5 (2026-11-25): λ > 0 form not
  in He–Wu, Gordon, AGZ, Tan, Leung–Schmidt, Turyn.
- Verdict: "for λ = 0 ... AGZ, Tan; the form for every λ is ours" stands. Two wording faults fixed: (a) the AGZ pointer
  was "the remark after [agz, Thm. 2.2]"; it is the remark after Lemma 2.5 (heading and text); (b) the heading called the
  theorem the "signed form of the rigid image for λ = 0", but the λ = 0 result is already signed (weighing matrices);
  what is new is every λ. §4's opening said "the signed forms of rigidity and of halving".
- Changes: heading "rigidity; for λ = 0 cf. the remark after [agz, Lemma 2.5] and [tan, Thms. 4.6, 4.10]"; text "For
  λ = 0 this is the remark after [agz, Lemma 2.5] and ..."; §4 opening "rigidity for every λ and the signed form of
  halving".
- Not seen: Lander 1983 (library book) beyond R96 s1's reading of Thms 4.17, 4.33 and Lemma 4.37; whether Lander states
  the rigid image for difference sets (λ > 0) was not checked by anyone. For the user: Lander, Symmetric Designs,
  §4.4 (pp. 147–174), DOI 10.1017/CBO9780511662164.

### 6. The fold's credit, rem:fold (preliminaries.tex)

- What P2 says: a (v,k,λ) DS in ⟨u⟩ × H, u of order 2, maps under [u] ↦ −1 to X = D₀ − D₁, an SDS (v/2, n, 0) in H;
  no attribution ("proved on paper"; "This is not in Lean", stale: `HasDS.hasSDS_fold`, Fold.lean 66ea309e, cited in
  §9.5 — not a credit point, left for the section pass).
- Sources seen: Turyn 1965 (msp.org, full text): H sets, Lemma 4 (product), Thm 2 (character of order 2 ⇒ n square);
  no fold. Arasu–Hollon, AJC 55 (2013) 205–233 (PDF in the main folder's scratch/crosstables/data/papers): no DS → GW
  statement; its Thm (1 + t)M + (1 − t)N is the converse direction (doubling). Arasu's NATO-ASI survey "Sequences and
  arrays with desirable correlation properties" (arhiva.math.uniri.hr, open): §3 on perfect ternary arrays "drawing
  freely from Arasu and Dillon (1999)", Prop. 3.2–Thm 3.7; the formulas are lost in the text layer, no fold visible.
  R112 F2 proves the fold; R96 z1 credits index-2 transfers ("Dillon's trick") for λ = 0 to Arasu–Dillon 1999 (not
  opened by anyone). Search 2026-12-01 (difference set in H × Z₂, D₀ − D₁, group developed weighing matrix): nothing.
- Verdict: not settled. The most likely first source, Arasu–Dillon 1999, is a paywalled book chapter. Text unchanged
  (it claims no credit either way).
- For the user: K. T. Arasu, J. F. Dillon, "Perfect ternary arrays", in Difference Sets, Sequences and their
  Correlation Properties, NATO Sci. Ser. C 542, Kluwer 1999, pp. 1–15, DOI 10.1007/978-94-011-4459-9_1 (Crossref):
  check whether it states that a DS in Z₂ × H (or a Menon DS) gives a perfect ternary array / GW on H.

### 7. Rule B (R64): folklore or ours? (prop:blockB, technical.tex)

- What P2 says: Theorem thm:block (block structure at n = p^{2a}): "The divisibility is Ma's [ma-thesis, ma-schmidt];
  the block structure is ours"; prop:blockB ("pigeonhole on the owners", rule B) with M1, Z2, blockquot: "The four
  propositions are ours."
- Sources (via the reviews; R64 itself could open neither): R95 Finding 5 (2026-11-25) opened Ma–Schmidt, DCC 6 (1995)
  57–71, in full (personal.ntu.edu.sg/bernhard/Publications/pub/RDS_n_prime.pdf): §3 Lemma 3.1 (Ma's lemma) and Lemma 3.2
  (non-cyclic form) give the divisibility; "the step ΣZ² = p(p − 1) forces Z = η·(coset − p·point) ... and the rules B,
  M1, Z2 built on it were not found". R111 opened Arasu–Ma, JACO 14 (2001) (EMIS PDF): structure theorems for weight p²
  (Props. 2.1–2.3, Thms 3.1, 3.11); R96 n08 checked it for a related spike rule: nothing of this form. R64's own
  searches (Ω₁(B) congruence, blocking-set argument) found nothing.
- Verdict: ours (Ma's divisibility credited, as printed). The R64 risk named Ma–Schmidt 1995 and Arasu–Ma 2001; both
  were since read. Pott's book (LNM 1601) is still unread; R64 named it only as a possible place for folklore.
- Change: none.
- For the user (optional): A. Pott, Finite Geometry and Character Theory, LNM 1601 (1995), DOI 10.1007/BFb0094449, the
  chapter on relative difference sets with forbidden subgroup of order p.

### 8. prop:exp27 against AJMP 1994; C23 against Leung–Schmidt Result 2.5

- prop:exp27 (technical.tex): no SDS (243,242,161) on groups of order 243 with exponent 9 or 27; the text said "This is
  the sporadic case of [ajmp, Thm 1.1]: a PDS (243,22,1,2) exists in Z₃⁵ [ajmp], and we found no source that excludes
  it in the other groups."
- Sources seen: AJMP abstract (corescholar.libraries.wright.edu/math/580, opened): "any such graph is — up to
  complementation — either of Paley type ... or it has parameters (243, 22, 1, 2)". Thm 1.1 as that classification:
  claims/C68.md records the library reading of 2026-11-27 (L128: "Thm 1.1 ... Paley type or (243, 22, 1, 2)"; "D3 ...
  excluded nowhere we found, ours"). Full text (JCTA open archive at ScienceDirect) refused to the fetcher. The PDS in
  Z₃⁵ is Berlekamp–van Lint–Seidel's graph (bvls73, cited for the same object in §8, ex:skewpds); that AJMP states its
  existence was not seen.
- Verdict: Thm 1.1 right (library + abstract). Existence credited to its first source; "ours" made explicit.
- Changes: "exists in Z₃⁵ [ajmp]" → "[bvls73]"; "and we found no source that excludes it in the other groups" → "; the
  proposition, which excludes this case in the groups of exponent 9 and 27, is ours".
- Also: refs.bib had the same paper twice (ajmp and ajmp94, same DOI), so it printed twice. census.tex's two
  \cite{ajmp94} → \cite{ajmp}; ajmp94 removed from refs.bib (census.py mentions it only in a comment).
- C23 (characters.tex, after thm:turyn): P2 cites Turyn [Lemma 3, Thm 6] for the composite modulus, not Leung–Schmidt.
  Turyn 1965 (msp.org PDF, opened now): the remark after Lemma 3 ("if d² | n and d is self-conjugate mod m then d | η")
  and Thm 6's proof (coset sums divisible by m via inversion) — as printed. The "Leung–Schmidt Result 2.5" of C23.md is
  chdm.pdf's Result 2.5 [Turyn] (point 3), a restatement; it adds nothing first. No change. (Records: C23.md could name
  the chdm paper to avoid the clash with the field descent Result 2.5.)

### 9. The four unread sources stated in print (constructions.tex)

- **Davis–Jedwab 1997.** P2 (thm:transfer heading and the paragraph after its proof): cross-constancy "is the property of
  the building sets of Davis and Jedwab, which give difference sets in every group that contains a given subgroup with a
  given index; part (c)(ii) is its signed form"; "We did not open these two papers and state their content from
  secondary sources." Tried: Richmond repository (scholarship.richmond.edu/mathcs-faculty-publications/144, PDF link
  viewcontent.cgi?article=1137) 403 for both WebFetch and curl; core.ac.uk 403; ScienceDirect (JCTA open archive) 403.
  Abstract (Richmond page) only: "recursive construction for difference sets which unifies the Hadamard, McFarland, and
  Spence parameter families". Not read; text's honesty kept. Crossref: DOI 10.1006/jcta.1997.2796, "A Unifying
  Construction for Difference Sets", JCTA 80(1) (1997) 13–78 (bib matches).
- **Dillon 1985.** P2: "for index 2 the passage between two such groups is Dillon's"; transfers of order 2 "which is
  Dillon's trick [dillon85]". No open copy found (search 2026-12-01; JCTA open archive refused). Not read; the
  "not opened" sentence covers the first use; the second (§8.6, "Dillon's trick") has no such note but names only the
  trick. Crossref: DOI 10.1016/0097-3165(85)90043-3, "Variations on a scheme of McFarland for noncyclic difference
  sets", JCTA 40(1) (1985) 9–21 (bib matches).
- **ALMNR 2006.** P2 (thm:doubling heading, text): "the doubling of weighing matrices [almnr06, Thm. 2.3], [akks10,
  Thm. 4]; we quote the first from the second, not having opened it." Opened now: AKKS, AJC 48 (2010) 43–51
  (ajc.maths.uq.edu.au, open PDF): "An extension of Theorem 3 is Theorem 2.3 in Arasu, Leung, Ma, Nabavi,
  Ray-Chaudhuri [2]. Theorem 4: G with central u of order 2, B a W(G, k), C with ρ(C) a W(G/⟨u⟩, k), B, B·u, C, C·u
  pairwise disjoint ⇒ A = (1 − u)B + (1 + u)C is a W(G, 4k)." So the citation of AKKS Thm 4 and its attribution to
  ALMNR Thm 2.3 are confirmed second-hand, as the text says. ALMNR itself (Springer) not opened. Crossref: DOI
  10.1007/s10623-006-0026-2, "Circulant weighing matrices of weight 2^{2t}", DCC 41(1) (2006) 111–123 (bib matches;
  number 1 added). Its bib `note` ("Thm. 2.3; not opened (paywalled), stated in akks10 and arXiv:1711.02502") prints in
  the bibliography under amsplain; left as is (the text says the same), the user may prefer to drop it.
- **Ebert 1985.** P2 (ex:twins): "the characters of Z₃⁴ are divided among the pieces along a partition of PG(3,3) into
  four ovoids [ebert85]". Opened: Cambridge Core PDF (free; text extracted). Theorem 3 (n even): PG(2n − 1, q) is
  partitioned into N disjoint (qⁿ + 1)-caps; §5: for n = 2, q > 2, "PG(3, q) partitioned into q + 1 disjoint
  (q² + 1)-caps. With q > 2 these caps are necessarily ovoids". q = 3: four ovoids of 10 points. Confirmed. Change:
  \cite{ebert85} → \cite[Thm.~3 and \S5]{ebert85}. Crossref: DOI 10.4153/CJM-1985-063-1, CJM 37(6) (1985) 1163–1175
  (bib matches; doi added).

### 10. Unverified bibliography entries (refs.bib)

Every entry with a DOI was checked against Crossref (api.crossref.org, 2026-12-01); entries without one by a Crossref
bibliographic query or the publisher's page. Title, authors, journal, volume and year agree everywhere unless listed.
- ebert85: Crossref 10.4153/CJM-1985-063-1, CJM 37(6) 1163–1175 (1985); fields right; doi added. Opened (point 9).
- polhill08: title verified verbatim (Crossref 10.1007/s10623-007-9165-3: "New negative Latin square type partial
  difference sets in nonelementary abelian 2-groups and 3-groups", DCC 46(3) 365–377, 2008; Jedwab–Li cite it the
  same way as their [82]); number and doi added.
- jedwab-li: the article number is #18: the journal PDF (escholarship.org, qt67b401k0) prints "combinatorial theory 1
  (2021), #18"; Crossref 10.5070/C61055384 (no article number there). pages = {Paper No.~18} and doi added.
- lms10: Crossref 10.1007/s10623-009-9344-5, DCC 56(1) 79–84, print 2010 (online 2009-11-19); fields right; number,
  doi added.
- gordon-ds-db, gordon-cw-db (and gordon-db, gordon-db-0363d5b): GitHub API (gh): dmgordo/difference-sets commit e936aab
  2026-11-12 "Final update to difference set database, code.", ds.json present; dmgordo/circulant-weighing-matrices
  commit a0b0e52 2026-11-12, cwm.json present, README title "The La Jolla Circulant Weighing Matrices Repository" (=
  bib); dmgordo/signed-difference-sets e3bf810 2026-04-24 and 0363d5b 2026-11-12 (message "Add files via upload /
  Final update to SDS dataset, code."), sds.json present, README "The La Jolla Signed Difference Set Repository" (=
  bib). The DS repository has no name: its README has no title, its description is "Dataset of abelian difference sets
  and existence results", and dmgordon.org calls the page "Difference Sets - LJCR". gordon-ds-db's title "La Jolla
  Difference Set Repository" was not seen anywhere → title = the repository description, howpublished = "La Jolla
  Combinatorics Repository, <url>". gordon-db-0363d5b's quoted message completed ("..., code."). "Version 1.2" in
  gordon-db: no version label in the repository at e3bf810 (not part of this check; P2's own naming).
- gordon: Crossref DCC 91(5) (2023) 2107–2115; number, pages added.
- christian-shader: not added to refs.bib or the text yet (completeness-decisions WP1.18 plans it). Verified data for
  when it is: Christian, Justin D. and Shader, Bryan L., "Nonexistence results for Hadamard-like matrices", Electron. J.
  Combin. 11(1) (2004), #N1, DOI 10.37236/1842 (Crossref; the EJC PDF opened). Caution for the credit: the condition it
  would be cited for ("If n > 1 is odd, then necessarily w is a perfect square and n ≥ w + √w + 1 with equality only
  if there exists a projective plane of order √w", p. 1–2) is stated there as known ("Several necessary conditions ...
  are known", citing Craigen's Handbook chapter, 1996). It is not the first source; Christian–Shader may be cited as
  "see", the first source is still to find.
- Also fixed from Crossref (pages, issue, full author names; not on the list but "21 entries lack pages"): mcfarland-rice
  (PAMS 68(3) 375–379; "Rice, Bart F."), mcfarland90 (54(1) 112–122), ma-schmidt (6(1) 57–71), arasu-xiang (3(4)
  257–268), arasu-ma98 (15(3) 223–230), leung-schmidt (36(2) 171–188), leung-ma-schmidt14 (124, 228–243), ils (157–168;
  Iiams, Joel E.; Liebler, Robert A.; Smith, Kenneth W.), iiams (239–257; title ends "!" as Crossref), schmidt-smith
  (JCTA 120(1) 275–287; Smith, Ken W.), wilbrink (38(1) 94–95; H. A.), arasu-wilbrink (44(1) 156–158), hall47 (14(4)
  1079–1090), wallis-whiteman (12(3) 433–447; Jennifer Seberry Wallis, Albert Leon Whiteman), hcg (DCC 92(8) 2323–2340;
  Zhiwen He, Tingting Chen, Gennian Ge), almnr (FFA 12(4) 498–538), arasu-dillon (pp. 1–15), almnr06 (number 1),
  arasu-hollon (AJC 55 (2013) 205–233 from the journal PDF's header; Hollon, Jeffrey R.), mcfarland-ma90 (54(6),
  doi 10.1007/BF01188691), arasu-ma-jspi01 (95(1–2) 67–73, doi 10.1016/S0378-3758(00)00278-0).
- gordon20 was wrong: bib said vol. 53, 2021; Crossref: J. Algebraic Combin. 55(1) (2022) 109–115 (online 2020-11-21).
  Fixed.
- abn: its DOI 10.22108/toc.2015.7387 does not resolve (doi.org handle API 404, Crossref 404); DOAJ: Trans. Comb. 4(3)
  (2015) 43–52, no DOI. DOI removed; other fields agree with DOAJ.
- ajmp/ajmp94: duplicate entry merged (point 8).
- Not checked (no DOI, not in Crossref, not on the list): arasu98, arasu-seberry, mcfarland89, dissett ("Title to
  verify" note still prints), ipatov.
- After the first build (bibtex warnings): arasu-seberry pages 21–37 (AJC volume 17 contents page, ajc.maths.uq.edu.au);
  arasu98's AJC 18, 111–114 confirmed there; iiams gets the book's series, volume 542 and publisher Kluwer (same book as
  arasu-dillon, DOI prefix 10.1007/978-94-011-4459-9). mcfarland89 (Mitt. Math. Sem. Giessen 192) still lacks pages:
  not verified.

## Other observations (not changed)

- rem:fold still says "This is not in Lean" (Fold.lean `HasDS.hasSDS_fold` exists); a Lean-status fix, not credit.
- thm:selfconjvalue's heading cites [tan, Result 2.3]; in Tan's arXiv version Result 2.3 is Kronecker's theorem and
  Turyn's lemma is Result 2.6; the statement uses both. Not on the list; journal numbering not seen.
- descent.tex and technical.tex cite [gordon20, Lemma 1]. arXiv:2007.07292 (opened now) numbers with one counter:
  Thm 1, Lemma 2 (the orbits (O, h) under m^s), Thm 3-6; it has no Lemma 1. The journal version (JACO 55, 2022) was not
  seen; if it numbers lemmas separately, its Lemma 1 is this lemma. For the user: check in the journal version.
- frame.md's "Open credit points" (FLSS number, C106) can be updated from this log; frame.md was not edited.

## Build

`latexmk -outdir=build/credits` (2026-12-01): exit 0, build/credits/main.pdf, 82 pages; BibTeX: one warning (missing
pages in mcfarland89), 86 entries.
