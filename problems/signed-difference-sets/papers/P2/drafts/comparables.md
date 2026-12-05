# Comparable publications for P2 (length and structure survey)

Survey date 2026-12-01; open sources only. Page counts: **V** = verified (source given), **E** = estimated.

## Venue policies

**ALCO (Algebraic Combinatorics).** No stated page limit in the instructions for authors or the journal policy
(https://alco.centre-mersenne.org/page/instructions-for-authors/, /page/journal-policy_en/). The policy allows
auxiliary files "allowing for the publication of data or computer code"; papers with "results based on experimental
data and/or computer-assisted proofs" are encouraged to include code/data for reproducibility. AI use must be
disclosed in the paper unless clerical; if AI helps find a proof, the authors must check it and give enough detail
for a human to check it. Referee time 2–3 months, "possibly more depending on the length". Does not usually publish
new proofs of known results. Single .tex file required (no `\input` split).
- Lengths, vol. 7 (2024), all 75 articles from the volume page (V): median 26 pp, max 58, 6 articles > 40 pp, 0 > 60.
- Spot checks (V, issue pages): 8(3) 2025 max 40, median 22.5; 9(2) 2026 max 29, median 19; 8(6) 2025 max 61
  ("Hyperoctahedral group characters and a type-BC analog of graph coloring"), median 20.
- So in ALCO's format a P2 of 80 pages total would be longer than every 2024 article; ~50 pp would sit at the top.

**EJC (Electronic Journal of Combinatorics).** Author guidelines: "There is no page limit, so include all relevant
details"; manuscripts "original and self-contained"; separate appendices may be uploaded at submission; all source
files are uploaded as supplementary files on acceptance. No specific guidance on computer proofs or data; AI: "If you
obtained any proof using AI, do not proceed unless you rewrote the proof in your own words and can vouch for every
step"; "Papers mostly written by AI without thorough checking by humans will not be accepted."
(https://www.combinatorics.org/ojs/index.php/eljc/about/submissions, fetched 2026-12-01.)
- Lengths, vol. 32 (2025), issues 1–2 complete and 3 partly: 122 articles, PDF page counts by pdfinfo (V):
  median 19.5 pp, p90 39, max 81; 8 > 40 pp, 2 > 50, 2 > 60. Longest: "The Norton-balanced condition for
  Q-polynomial distance-regular graphs" (v32i1p49, 81 pp, 29,290 words); "A random coloring process … Erdős–Gyárfás"
  (v32i2p21, 67 pp, 24,826 words); then 48, 47, 46, 45, 43, 42.
- EJC has published long theory papers (60–80 pp) every year, but they are ~2 % of articles.

**JACO, DCC, JCD, JCTA.** Author guidelines not retrievable (Springer and Elsevier pages refuse automated fetches);
no stated limit found in search snippets. Lengths from Crossref page ranges, articles published 2024–2025 (V,
api.crossref.org, `journals/{ISSN}/works`, computed 2026-12-01; only items with a page range counted):
- JACO (J. Algebraic Combin.): 82 articles, median 21 pp, 90th percentile 40, max 70; 8 > 40 pp, 3 > 60 pp.
  Relevant long one: Goldberger, "Cohomology-developed matrices: constructing families of weighing matrices and
  automorphism actions", JACO 60 (2024) 603–665, **63 pp** (V): a new general theory (H¹/H²-developed matrices)
  recovering old families of weighing matrices and building new ones; 7 sections + 2 background appendices (group
  cohomology), no tables.
- DCC: 387 articles, median 20 pp, p90 36, max 81; 23 > 40 pp, 4 > 60 pp (the longest are mostly cryptography; the
  design-theory one is "Association schemes arising from non-weakly regular bent functions", 70 pp).
- JCD: 103 articles, median 11 pp, p90 21, max 37: short-paper venue.
- JCTA: Crossref gives article numbers, not ranges; known lengths in the field: 33–66 pp (Section 1).

## Page density: P2's pages are not journal pages

Words per page from `pdftotext | wc -w` (counts math tokens and table cells too, so a rough measure; same tool for
all). P2 build of 2026-12-01: amsart 11pt, 2.5 cm margins, letter, 85 pp, **59,918 words**; main text (pp. 1–54,
Sections 1–11) mostly 550–900 words/page, appendices (pp. 59–85) similar.
- EJC 2025 sample (5 papers, median words per inner page): 319, 339, 402, 473, 594 → typical ~400.
- ALCO 2024 sample (3 papers): 486, 566, 570 → ~540.
- Field comparables, whole paper: anti-field-descent 15,556 words / 43 pp (361/pp); field descent 7,199 / 22;
  multiplier survey 7,098 / 24; He–Wu 7,874 / 20; Gordon SDS 3,630 / 10; Arasu–Gordon–Zhang 6,432 / 12;
  Baumert–Gordon 3,109 / 8. An ALCO 53-pp article: 29,287 words.
- So **P2 today ≈ 150 EJC pages or ≈ 110 ALCO pages**; its main text alone ≈ 95–100 EJC / 70–75 ALCO pages.
  A "50 + 30" target in the current layout would be ≈ 90 + 55 EJC pages. Targets should be set in the venue's
  class (or in words: 50 EJC pp ≈ 20,000 words), not in the current amsart layout.

## 1. Unifying / carry-a-theory papers and surveys

Page ranges for Schmidt's papers are from his publication list (personal.ntu.edu.sg/bernhard/Publications/
publications.html); preprint page counts and headings from the author PDFs there (pdfinfo, pdftotext).

**Davis–Jedwab, "A unifying construction for difference sets", JCTA 80 (1997) 13–78.** 66 pp (V, Richmond
repository record, DOI 10.1006/jcta.1997.2796). One recursive construction unifying the Hadamard, McFarland and
Spence families plus a second one for semi-regular relative difference sets; also nonabelian extensions. Headings
not verified (full text 403 to automated fetches). Shows JCTA took a 66-page single-idea, theory-only paper.

**Leung–Schmidt, "The anti-field-descent method", JCTA 139 (2016) 87–131.** 45 pp published (V); author PDF 43 pp
A4 (V). Sections: 1 Introduction; 2 Preliminaries (2.1 group rings, characters, DS; 2.2 number-theoretic
background; 2.3 a bound on character sums; 2.4 notation); 3 twisted cyclotomic integers from circulant matrices;
4 cyclotomic integers of prescribed modulus; 5 necessary conditions (twisted); 6 necessary conditions for circulant
Hadamard matrices and Barker sequences. Application at the end of the last section: of 237,807 open Barker cases
(≤ 10^100) it rules out 229,682, of 1,371 open circulant Hadamard cases it rules out 423; two short tables (the 19
smallest / 20 smallest cases with the numerical witnesses); "the computational data … are available from the
authors upon request". No appendix. **Closest structural analogue to P2's "theory then apply to an open-case list"**,
but the application is ~2 pages of a 45-page paper.

**Leung–Schmidt, "The field descent method", DCC 36 (2005) 171–188.** 18 pp (V); preprint 22 pp A4 (V).
Introduction; Preliminaries; the descent theorem; Applications (circulant weighing matrices, Barker, etc.).

**Schmidt, "Cyclotomic integers and finite geometry", JAMS 12 (1999) 929–952.** 24 pp (V). The field-descent
precursor (exponent bounds); theory paper applied to circulant Hadamard, Barker, DS.

**Leung–Ma–Schmidt, "Nonexistence of abelian difference sets: Lander's conjecture for prime power orders", TAMS 356
(2004) 4343–4358.** 16 pp (V).

**Leung–Ma–Schmidt, "A multiplier theorem", JCTA 124 (2014) 228–243.** 16 pp (V).

**Leung–Schmidt, "Nonexistence results on generalized bent functions …", JCTA 163 (2019) 1–33.** 33 pp (V).
**Leung–Schmidt–Zhang, "On the nonexistence of semi-regular relative difference sets", JCTA (to appear),** 30 pp (V,
author's list). **Leung–Ma–Schmidt, "Proper partial geometries with Singer groups …", JCTA 115 (2008) 147–177,**
31 pp (V). Typical long research papers of this school: 30–45 pp, theory first, tables of residual cases short.

**Gordon–Schmidt, "A survey of the multiplier conjecture", DCC 78 (2016) 221–236.** 16 pp (V); preprint 24 pp
A4 (V). Sections: 1 Introduction; 2 Preliminaries (2.1 number-theoretic background, 2.2 group rings and characters,
2.3 group ring equations); 3 the multiplier theorem of Leung, Ma and Schmidt; 4 finding multipliers of higher
order; 5 Computational results (two tables, Sage cited). A survey carrying a theorem through to a computed census
in 16 pages.

**Jungnickel–Schmidt, "Difference sets: an update", in Geometry, Combinatorial Designs and Related Structures
(CUP 1997) 89–112** (24 pp, V) and **"Difference sets: a second update", Rend. Circ. Mat. Palermo Suppl. 53 (1998)
89–118** (30 pp, V). Surveys of the classical theory (multipliers, characters, self-conjugacy, field descent,
constructions).

**Davis–Polhill–Smith–Swartz, "Nonabelian partial difference sets constructed using abelian techniques", ALCO 8(2)
(2025) 399–419.** 21 pp (V, ALCO citation export); arXiv 2307.15648 26 pp (V). Carries abelian PDS constructions
(product theorems, Paley type) to nonabelian groups. A "transfer" paper in ALCO at ordinary length.

**Nelson–Swartz, "Character theoretic techniques for nonabelian partial difference sets", arXiv 2507.23039.**
44 pp letter amsart, 24,570 words (V, pdfinfo/pdftotext). Sections: 1 Introduction (pp. 1–2); 2 Preliminaries
(pp. 2–5); 3 The character approach (pp. 5–19); 4 Computational methods (pp. 19–26: algorithm, pseudocode, GAP);
References (pp. 26–29); Appendix A parameters already ruled out by earlier work (pp. 29–33); Appendix B parameters
ruled out by the new algorithm (pp. 33–36); Appendix C parameter sets with a valid output (pp. 36–44). **The closest
structural model for P2**: character theory carried to a new setting, a computational section, and the
per-parameter tables (what was known, what the new criterion kills, what survives) as ~15 pp of appendices, about
1/3 of the paper. Venue not yet listed.

**Jungnickel, "Difference sets", in Contemporary Design Theory (Dinitz–Stinson eds., Wiley 1992) 241–324.** 84 pp
(V via two reference lists, not the publisher). The standard survey chapter of the classical theory.

**Pott, "A survey on relative difference sets", in Groups, Difference Sets and the Monster (de Gruyter 1996)
195–232** (38 pp, V via reference list). **Davis–Jedwab, "A survey of Hadamard difference sets"**, same volume
(short; pages not verified).

**Schmidt, "Characters and Cyclotomic Fields in Finite Geometry", LNM 1797 (Springer 2002), viii+108 pp** (V,
Springer listing). **Pott, "Finite Geometry and Character Theory", LNM 1601 (Springer 1995), viii+188 pp** (V,
Springer listing). Monographs covering exactly P2's toolset (characters, self-conjugacy, multipliers, field descent,
exponent bounds) for DS, RDS, CW, Barker. Historically, the whole toolkit has been carried to a new class of objects
in a book or an 80-page survey chapter, not in one research paper.

## 2. Table and census papers

**Gordon, "Signed difference sets", DCC 91 (2023) 2107–2115.** 9 pp published (V, Crossref); arXiv 2212.10630 PDF 10 pp (V, pdfinfo). Sections: Introduction; Simple
Examples; Residue SDS; Prime Pair SDS; Computer Searches. One table (sporadic cyclic SDS) in the body; the full
existence table lives in the La Jolla Combinatorics Repository (dmgordon.org), not in the paper.

**He–Wu, "Nonexistence results and constructions for signed difference sets", arXiv 2608.22936 v2 (2026-09).**
20 pp letter (V, pdfinfo). Sections: 1 Introduction (with a contributions table: result, idea, cases ruled out);
2 Preliminaries (group rings, characters, cyclotomic facts); 3 self-conjugate prime obstruction; 4 support-refined
quotient method (4.1–4.3); 5 Constructions of SDSs (5.1–5.2); 6 Conclusion. Applies to 67,823 open cases of Gordon's
database (snapshot fixed with the code); the per-case exclusion list and witnesses are only in a GitHub repository
(Python), counts only in the paper. No appendix.

**He–Chen–Ge, "New constructions of signed difference sets", DCC 92(8) (2024) 2323–2340.** 18 pp (V, Crossref). Constructions only (PDS, products, cyclotomic classes).

**Tan, "Group invariant weighing matrices", DCC 86 (2018) 2677–2702.** 26 pp (V, citation). Sections (ar5iv):
1 Introduction; 2 Preliminaries (a recap: Results 2.1–2.12, inversion formula, Kronecker, Turyn, Ma, F-bound,
roughly 1/5–1/4 of the text, E); 3 Multiplier theorems (recap of McFarland then generalization); 4 Results
(4.1 field descent, 4.2 generalized multipliers, 4.3 Weil numbers); Appendix A: the updated Strassler table
(orders to 200, weights to 100; several pages; cells Y / . / * / N / ?). Computations (Magma, PARI) in prose only,
no code; details deferred to the author's thesis. Closest model for "methods + settle a table, table in appendix".

**Arasu–Gordon–Zhang, "New nonexistence results on circulant weighing matrices", Cryptogr. Commun. 13 (2021)
775–789.** 15 pp (V, citation); arXiv 1908.08447 12 pp (V). Sections: Introduction; Group rings and multipliers;
Nonexistence results; Contracted CWs; Strassler's table and beyond. About ten tables in the body. Settles 12 of
34 open cases in Strassler's table.

**Baumert–Gordon, "On the existence of cyclic difference sets with small parameters", in High Primes and
Misdemeanours (Fields Inst. Commun. 41, 2004) 61–68.** 8 pp (V, Crossref; arXiv 8 pp). Sections: Introduction; Necessary conditions; Constructing the tables; Cyclic
Hadamard DS; Cyclic projective planes. Five tables; the full tables (k ≤ 300) on the author's web page.

**Gordon, "On difference sets with small λ", JACO 55 (2022) 109–115.** 7 pp (V, Crossref); arXiv 2007.07292 8 pp. Sections: Introduction; Extending the
method; Prime power conjecture; Biplanes; General parameters. Four tables; data at dmgordon.org/diffsets.

Pattern: the table papers of this field are short (8–26 pp). The big table either goes to an appendix (Tan) or
stays in an external repository (Gordon, He–Wu); the paper reports counts and representative cases.

## 3. Long computational / formally verified combinatorics

**Brakensiek–Heule–Mackey–Narváez, "The resolution of Keller's conjecture", J. Automated Reasoning 66(3) (2022)
277–300.** 24 pp (V, Crossref). Extended IJCAR 2020 paper. Sections: 1 Intro; 2 Preliminaries (SAT, DRAT proofs);
3 From Keller's conjecture to Keller graphs (3.1–3.4, the mathematical reduction); 4 encoding; 5–6 symmetry breaking
(6.4 SAT solving); 7 Experiments (a few paragraphs, one table, cactus plots; proofs ~224 GB checked by a formally
verified checker); 8 Conclusions; Appendix A (details of Sec. 3, "a foundation for a fully formalized proof").
Code on GitHub, logs on Zenodo. Verification is described in ~2–3 pages; the artifact carries the bulk.

**Heule–Kullmann–Marek, "Solving and verifying the Boolean Pythagorean triples problem via cube-and-conquer", SAT
2016, LNCS 9710, 228–245.** 18 pp (V, Swansea repository record). Proof (200 TB) as an external certificate.

**Hales et al., "A formal proof of the Kepler conjecture", Forum Math. Pi 5 (2017) e2.** arXiv 1501.02155 21 pp
(V, arXiv comment); published length not in Crossref (E ~ 29 pp). The official account of Flyspeck: the paper
describes the architecture and trust base; the proof itself (HOL Light, Isabelle) lives in the repository.

**bbchallenge Collaboration, "Determination of the fifth Busy Beaver value", arXiv 2509.12337 (v2 2026-03).**
48 pp, 17 figures (V, arXiv comment). Sections: 1 Introduction (main result, discussion, future work); 2 Turing
machines; 3 enumeration (TNF); 4 Deciders (4.1–4.7); 5 sporadic machines; 6 Results; 7 Zoology; Appendices A author
contributions, B winners and champions, C cryptids, D exact Coq pipelines, E use of AI. A Coq-verified census of
181,385,789 machines: the paper gives counts per decider (two tables); the per-machine list is extracted from the
proof and published in a repository. Verification statistics (27,274 lines Coq, 638 lemmas, 121-line statement file,
axioms used, run time) are a few paragraphs in the introduction. **Closest model for P2's "census + verification"
part**: counts in the paper, data in the repo, a short trust-base paragraph naming the statement file and axioms,
an AI-use appendix.

**Bolan, Breitner, …, Tao et al., "The Equational Theories Project", arXiv 2512.07087 (v2 2025-12).** 74 pp
(V, arXiv). 14 sections (math, formal foundations, project management, constructions, automation, finite magmas,
AI/ML contributions, user interfaces, data management) plus appendices (numbering system, author contributions).
22,028,942 implications settled in Lean; the paper shows only Hasse-diagram fragments, all data on GitHub. One
section on formal foundations (what exactly was formalized: a generating set of 10,657 positive and 586,925 negative
implications, the rest derived outside Lean).

**Subercaseaux, Nawrocki, Gallicchio, Codel, Carneiro, Heule, "Formal verification of the empty hexagon number",
ITP 2024, LIPIcs 309, 35:1–35:19.** 19 pp (V). Lean (~4.7k lines) verifies the SAT encoding; artifact on GitHub.

**Wang–Uskuplu, "Formalizing the Bruck–Ryser–Chowla theorem: combinatorial design theory in Lean", ITP 2026, LIPIcs
382, 19:1–19:19.** 19 pp (V). First BRC formalization (also Fisher, Kramer–Mesner); artifact on GitHub. Formalization
of design theory is currently published at ITP-type venues as its own paper.

**Akiyama, "Nonexistence of a strongly regular graph with parameters (266,45,0,9): a certificate-free Lean proof",
arXiv 2609.08319.** 25 pp (V, arXiv comment); Lean 4 + Mathlib, only the three standard axioms, checked
independently with nanoda; formalization archived on Zenodo. A single nonexistence result with its Lean proof in
one paper; not yet published in a journal.

Pattern: verification sections are short (a few paragraphs to ~3 pp): what is formalized, the trust base (statement
file, axioms, checker), size and run time; the code and per-case data are in a repository/Zenodo; long appendices,
when present, hold mathematical details or exact pipelines, never the raw case list.

## Summary

### Table (V = verified page count, E = estimated; "pp" = published pages unless noted)

| Paper | Venue, year | Pages | Structure notes |
|---|---|---|---|
| Davis–Jedwab, unifying construction for DS | JCTA 1997 | 66 V | one construction unifying three families + RDS; theory only |
| Leung–Schmidt, anti-field-descent | JCTA 2016 | 45 V (43 A4 preprint, 15.6k words) | prelims 2.1–2.4; theory; applied to 237,807 Barker / 1,371 CHM open cases in ~2 pp; 2 short tables; data "on request" |
| Leung–Schmidt, field descent | DCC 2005 | 18 V | intro, prelims, method, applications |
| Schmidt, cyclotomic integers and finite geometry | JAMS 1999 | 24 V | theory + applications |
| Leung–Ma–Schmidt, Lander for prime powers | TAMS 2004 | 16 V | theory |
| Leung–Schmidt(–Zhang/Ma), JCTA papers | JCTA 2008–2026 | 30–33 V | theory first, short residual tables |
| Gordon–Schmidt, multiplier conjecture survey | DCC 2016 | 16 V | survey + 4 pp computational census (2 tables) |
| Goldberger, cohomology-developed matrices | JACO 2024 | 63 V | new general theory for weighing matrices; 7 sections + 2 background appendices |
| Davis–Polhill–Smith–Swartz, nonabelian PDS via abelian techniques | ALCO 2025 | 21 V | transfer of constructions to a new setting |
| Nelson–Swartz, character techniques for nonabelian PDS | arXiv 2025 | 44 V (letter amsart, 24.6k words) | §2 prelims, §3 theory 14 pp, §4 computation 7 pp, App. A–C parameter tables 15 pp |
| Jungnickel, "Difference sets" | Contemp. Design Theory 1992 | 84 V (ref. lists) | survey chapter |
| Jungnickel–Schmidt, updates | 1997 / 1998 | 24 / 30 V | surveys |
| Pott, survey on RDS | de Gruyter 1996 | 38 V (ref. list) | survey |
| Schmidt / Pott, LNM 1797 / 1601 | Springer 2002 / 1995 | 108 / 188 V | monographs on the same toolset |
| Gordon, signed difference sets | DCC 2023 | 9 V | 5 sections, 1 table; full table in the La Jolla repository |
| He–Wu, SDS nonexistence and constructions | arXiv 2026 | 20 V (letter preprint) | contributions table in intro; counts only; per-case list in GitHub |
| He–Chen–Ge, new constructions of SDS | DCC 2024 | 18 V | constructions |
| Tan, group invariant weighing matrices | DCC 2018 | 26 V | prelims recap ~1/5–1/4; Strassler table as Appendix A |
| Arasu–Gordon–Zhang, CW nonexistence | Cryptogr. Commun. 2021 | 15 V | one proposition per case; open table at the end |
| Baumert–Gordon, small cyclic DS | Fields Inst. Commun. 2004 | 8 V | open-case tables; full tables on the web |
| Gordon, DS with small λ | JACO 2022 | 7 V | counts in prose, survivors tabulated |
| Brakensiek–Heule–Mackey–Narváez, Keller | J. Autom. Reasoning 2022 | 24 V | math reduction + SAT; verification ~2–3 pp; code GitHub, logs Zenodo; App. A math details |
| Heule–Kullmann–Marek, Pythagorean triples | SAT 2016 | 18 V | proof certificate external |
| Hales et al., formal Kepler | Forum Math. Pi 2017 | 21 V (arXiv); ~29 E published | architecture and trust base; proof in repositories |
| bbchallenge, BB(5) | arXiv 2025/26 | 48 V | Coq-verified census of 181M machines; counts in 2 tables, per-machine data in repo; trust base a few paragraphs; App. on pipelines and AI use |
| Equational Theories Project | arXiv 2025 | 74 V | 22M implications in Lean; 14 sections; all data on GitHub; one section on formal foundations |
| Subercaseaux et al., empty hexagon in Lean | ITP 2024 | 19 V | Lean verification of a SAT encoding |
| Wang–Uskuplu, BRC in Lean | ITP 2026 | 19 V | design theory formalization |
| Akiyama, SRG(266,45,0,9) in Lean | arXiv 2026 | 25 V | one nonexistence result + Lean proof (Zenodo) |

### Observed ranges

- **Unifying / transfer papers (research):** 16–66 pp; typical 20–45. Only Davis–Jedwab (66, JCTA) and Goldberger (63,
  JACO) exceed 50. Each carries *one* idea (a construction, a descent method, a cohomology theory) to the new setting;
  none transfers the whole classical toolkit. Whole-toolkit transfers are surveys (24–84 pp) or monographs (108–188 pp).
- **Table / census papers in this field:** 7–26 pp. Big tables go to one appendix (Tan; Nelson–Swartz, ~1/3 of the
  paper) or to an external database/repository (Gordon, Baumert–Gordon, He–Wu, AGZ); the paper prints counts,
  survivors and a few worked cases. None has a section on priority between sources.
- **Computational / formally verified:** 18–74 pp. Verification is described in a few paragraphs to ~3 pp (what is
  formalized, statement file, axioms/trust base, checker, size, run time); the artifact (GitHub/Zenodo) carries code and
  per-case data. Formalization reports of design theory appear at ITP (19 pp) as papers of their own.
- **Venues (2024–2025):** EJC median 19.5 pp, max 81 (2 of 122 > 60); ALCO median 26, max 58–61; JACO median 21, max 70;
  DCC median 20, max 81 (mostly crypto); JCD median 11, max 37. None states a page limit (EJC explicitly: none).

### Is one paper of ~50 + 30 pages within norms for EJC and ALCO?

- **In journal pages, yes but at the edge.** 50 main + 30 appendix EJC pages (~32k words) is the length of EJC's
  longest 2025 paper (81 pp) and above every ALCO 2024 article (max 58 pp; ALCO pages hold ~35 % more text, so 80 EJC
  pp ≈ 60 ALCO pp). EJC is the more natural home for that length; ALCO would make it its longest paper of a year.
  JACO (max 70) and JCTA (historically up to 66) also take such lengths; DCC rarely, JCD not.
- **In P2's current layout, no.** P2 is amsart 11pt with 2.5 cm margins: ~700 words per page against ~400 (EJC) and
  ~540 (ALCO). Today's 85 pp (59.9k words) ≈ 150 EJC pages, about twice the longest EJC 2025 paper; "50 + 30" in this
  layout would still be ≈ 90 + 55 EJC pages. Set the target in the venue's class or in words: ~20k words main text +
  ~12k appendix ≈ 50 + 30 EJC pages. That means roughly halving the present text, not trimming 5 pages.
- **What comparables did with tables, data and verification:**
  - the full table and per-case records in a repository or database with a fixed snapshot (He–Wu, Gordon, BB(5),
    ETP); the paper gives counts (He–Wu's contributions table in the introduction is the field's current model),
    survivors/open cases, and one worked case;
  - at most one appendix of parameter tables (Tan; Nelson–Swartz ~15 pp of 44), never a priority ledger;
  - verification as a short section or paragraph (trust base: statement file, axioms, checker; size; run time;
    what is not checked), with the Lean index and code in the artifact (Keller, BB(5), Akiyama, ETP);
  - recaps of classical theory kept to a "Preliminaries"/"Results 2.x" section of ~1/5 of the paper (Tan, Leung–
    Schmidt, Gordon–Schmidt), not a survey inside the paper.
- So the "three papers in one" reading matches the comparables: each of P2's three parts has its own published
  genre and length (theory 20–45 pp; table/census 8–26 pp; formalization report ~19 pp at ITP). A single EJC paper
  is defensible only if the table and formalization parts shrink to what the comparables print (counts, open cases,
  a trust-base paragraph) and the rest moves to the repository.
