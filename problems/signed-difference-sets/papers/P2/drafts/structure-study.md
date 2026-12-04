# Structure study (2026-11-29)

## P2 now (read)
- main.tex: intro, prelims, results (§3, 1112 src lines, ~31 statements + remarks/examples, pp. 7-25 of 46),
  method, constructions, tables (counts per criterion, corrections, CW(195,100)), open, ai; App A statement->Lean name;
  App B technical (731 lines, ~30 more criteria).
- intro: Thm main (headline counts), three illustrative criteria, "What is verified", organization. No table in intro;
  fig:open referenced.
- sec3-structure.md: proposal to demote 4 strong + 3 weak statements to App B (saves 1.4-2.8 pp).
- bib: he-wu = He, Wu, arXiv:2608.22936 (2026); tan26 arXiv:2608.18468; agz = Arasu, Gordon, Zhang, Cryptogr. Commun. 13 (2021) 775-789.

## References (filled as read)

### He, Wu, Nonexistence results and constructions for signed difference sets, arXiv:2608.22936 (v1 2026-08-24, v2 2026-09-20). READ (arXiv HTML v2, via fetch summary)
- ~18-22 pp est. Sections: 1 Intro; 2 Prelims (group rings/characters, cyclotomic); 3 self-conjugate obstruction;
  4 support-refined intersection numbers (4.1-4.3); 5 constructions (5.1 PCP/Desarguesian spread, 5.2 (125,28,3) in C5^3); 6 Conclusion. No appendix.
- Main results: Thm 3.2, Cor 3.3, Thm 4.2, Thm 4.4, Cor 4.5, Thm 4.7, Thm 5.3, Thm 5.6 (~8); lemmas 2.1,2.2,3.1,4.1,5.5 tools; examples 3.4,4.3,4.6,4.8,5.4.
- Only table: Table 1 in INTRO: Type | Result | Main idea | Consequence (cases each excludes). No per-case table printed;
  counts cumulative in fixed order: 44,872 (3.2), 456 (4.2), 29 (4.4), 4 (4.7) = 45,361 of 67,823.
- Per-case list + witnesses output by program in repo github.com/zhiwenhe94/sds-open-case-verification (cited as a reference).

### Arasu, Gordon, Zhang, New nonexistence results on circulant weighing matrices, Cryptogr. Commun. 13(5) (2021) 775-789; arXiv:1908.08447. READ (ar5iv HTML, fetch summary; PDF 12 pp)
- Sections: 1 Intro (no table/fig; 12 of Tan's 34 open cases); 2 Group rings and multipliers (known tools 2.2, 2.4, Lemma 2.5 folding; orbit-table method with worked Tables 1-3);
  3 Nonexistence results: one Proposition per case (3.1 CW(110,81), 3.2 family, 3.3, 3.4, 3.5, 3.6); 4 contracted CW (Prop 4.2 CW(132,81));
  5 Strassler's table and beyond: Algorithm 1 exhaustive search, 5 cases eliminated by computer (prose, runtimes: 15 days for CW(144,49)), Table 9-10 remaining open (no reason column);
  6 Proper CW (classification + constructions, Table 11 with bold/underline marks).
- No appendices, no code link; database link only. Each case its own proposition, reason in proof text.

### Tan, Group invariant weighing matrices, DCC 86(12) (2018) 2677-2702; arXiv:1610.01914 (v4 2018-03-02). READ (arXiv HTML v4, fetch summary; truncated in App table)
- ~26 pp journal. 1 Intro; 2 Prelims; 3 Multiplier theorems; 4 Results (4.1 field descent, 4.2 generalized multiplier, 4.3 Weil numbers); App A Updated Strassler's table.
- Convention: known results numbered "Result 2.x" (stated in intro), new ones Theorem/Corollary.
- Main new: Thm 3.4 (generalized multiplier), 4.2, 4.3, 4.6, 4.10, 4.14, 4.16, 4.20 (~8); then ~12 case-specific corollaries/theorems
  (Cor 4.5 settles (105,81), Thm 4.23 CW(60,36) etc.) right after the general theorem they follow from.
- Tables 1-2 (families violating Cor 4.1) in main text; App A Table 3 = whole Strassler table v x s, cell codes Y / . / * (computer) / N (this paper) / ?,
  with letter labels (A)-(J) in cells keyed to the theorem that settles it -> the "reason" link. Table 4 abelian non-cyclic.
- Computer: Magma, PARI named in 4.3; no code repo.
- Intro: claims 19 open circulant cases < 200 settled; points to Tables 3, 4.

### Hales et al. (22 authors), A formal proof of the Kepler conjecture, arXiv:1501.02155 (21 pp). READ (ar5iv, fetch summary). Venue Forum Math. Pi 5 (2017) e2 -- to confirm
- No numbered theorems at all; ~10 displayed formal statements. Sections by verification component (statement, text formalization,
  nonlinear ineqs, tame classification, LPs, auditing), App on definitions (sanity checks that defs behave as expected).
- Computations given as counts/run times in prose (23,000 inequalities, 43,078 LPs, 5,000 CPU-h). Explicit list of what is NOT checked.
- Informal -> formal names mapped inline (`the_kepler_conjecture` ...). Code repo URLs, no versions.
- Section 3 "The statement": the formal main statement displayed and explained -- the trust anchor.

### Brakensiek, Heule, Mackey, Narvaez, The resolution of Keller's conjecture, arXiv:1910.03740 (v5 2023-04-17; 25 pp, 9 figs, 3 tables; IJCAR 2020). READ (ar5iv, truncated in 7.2). JAR version to confirm
- 1 Intro (history, reduction, outline); 2 Prelims; 3 reduction to Keller graphs; 4 encoding; 5-6 symmetry breaking; 7 experiments; (8, App A unseen).
- 4 theorems: Thm 1 main; Thms 2-3 cited; Thm 4 + Lemmas supporting. Few numbered items.
- Trust base stated explicitly: what is mechanically checked (DRAT -> verified checker ACL2check), what is not (initial unit clauses).
- Artifacts: GitHub code + Zenodo DOI for logs; proof sizes (224 GB). Table 3 statistics (times per case).

### Heule, Scheucher, Happy ending: an empty hexagon in every set of 30 points, TACAS 2024, LNCS (Springer) ch. 5, doi 10.1007/978-3-031-57246-3_5; arXiv:2403.00737. VERIFIED bibliographic only (search results), structure not read.

### Subercaseaux, Nawrocki, Gallicchio, Codel, Carneiro, Heule, Formal verification of the empty hexagon number, ITP 2024, LIPIcs 309, 35:1-35:19; arXiv:2403.17370. READ (arXiv HTML v1, fetch summary)
- 1 Intro; 2 Outline of the proof; 3 geometric prelims; 4 triple orientations; 5 symmetry breaking; 6 encoding and its correctness; 7 related; 8 concluding.
- No numbered theorems; results cited by Lean names (`hole_6_theorem`, `symmetry_breaking`); Lean definitions displayed and paired with prose.
- Trust: SAT result enters Lean as an AXIOM (CaDiCaL + cake_lpr outside Lean) -- contrast P2 (no custom axioms).
- Artifact: GitHub repo at named branch `itp2024`; ~4.7k Lean lines. Found an error in the original reduction (verification payoff reported in intro).

### Baumert, Cyclic Difference Sets, LNM 182, Springer 1971, doi 10.1007/BFb0061260. Bibliographic VERIFIED via catalog/search (vi+166 pp per one catalog; chapters: existence questions; multipliers and constructive existence tests; difference sets of special type; families; miscellany). Book NOT read (Springer paywall/403). Its k<=100 table: content per Baumert-Gordon 2003 only.

### Baumert, Gordon, On the existence of cyclic difference sets with small parameters, arXiv:math/0304502. READ (ar5iv). Venue (Fields Inst. Commun. 41, 2004?) to confirm.
- ~8 pp. 1 Intro (contains Table 1!), 2 Necessary conditions (known thms 2.1-2.4, cited), 3 Constructing the tables (3.1-3.4 tests), 4 Hadamard, 5 projective planes.
- 10 numbered theorems, only ONE new (Thm 3.3, no (429,108,27)); all others are cited tests.
- Table 1 open cases k<=150: v,k,lambda,n,Status,Reference -- Reference column names the test ("Theorem 3.3", "Thm 4.20 of [Lander]", "Schmidt test").
- Cases killed by standard conditions NOT listed, not even counted; only survivors listed. Nonexistence proofs on Gordon's web site (ccrwest.org/diffsets.html).

### Gordon, On difference sets with small lambda, arXiv:2007.07292 (v1 2020-07-14, 8 pp); J. Algebraic Combin. 53 (2021) per our bib. READ (arXiv HTML)
- 1 Intro; 2 Extending the method; 3 PPC; 4 Biplanes; 5 General parameters. No appendix.
- 6 numbered items (5 thms, 1 lemma), 3 new: one main criterion (Thm 3) + Thm 5 + Lemma 2.
- Bulk: "~1.44M parameters ... 180,000 open; Thms 3 and 5 resolved over 50,000" -- one sentence, no per-criterion breakdown; only survivors tabulated (Tables 2-4: k,n,v). Database La Jolla = record of per-case results. No code.

### Gordon, Schmidt, A survey of the multiplier conjecture, DCC 78(1) (2016) 221-236. Bibliographic VERIFIED (cited so in arXiv:2511.10231); NOT read (no open copy found; Schmidt's NTU site 403).
### Arasu, Gutman, Circulant weighing matrices, Cryptogr. Commun. 2(2) (2010) 155-171, doi 10.1007/s12095-010-0025-z. Abstract only (fills 52 entries of Strassler's table).
### Lander 1983 LMS LN 74: bibliographic per our bib (DOI 10.1017/CBO9780511662164); not read. Has a "Table 6-1" of abelian DS params k<=50 with numbered entries (#98, #99 cited in a note on intersection numbers).
### Schmidt LNM 1797 (2002), doi 10.1007/b84213: per our bib; not read.

### Venues confirmed (search): Kepler = Forum Math. Pi 5 (2017) e2, 29 pp, doi 10.1017/fmp.2017.1. Keller = J. Autom. Reason. 66(3) (2022) 277-300, doi 10.1007/s10817-022-09623-5 (extends IJCAR 2020). Baumert-Gordon = Fields Inst. Commun. (header; volume not confirmed).

### Bolan, Breitner, Carlini, Tao, et al. (34 authors), The Equational Theories Project: advancing collaborative mathematical research at scale, arXiv:2512.07087 (v2 Dec 2025). READ (arXiv HTML v2, first ~45%)
- 14 sections, by TECHNIQUE (5 counterexample constructions, 6 syntactic arguments, 7 automation, 8 finite magmas ...) plus project/AI/data sections; App A numbering, B contributions.
- No numbered theorems; techniques described as methods with worked Examples; full details deferred to the online BLUEPRINT.
- Headline numbers + figures in the intro (1.3 Outcomes bullet list). Lean: kernel trust, no native_decide, lean4checker; explicitly says Lean can't check statement = intent.
- Scope statement: 10,657 + 586,925 formalized explicitly, rest by transitivity/duality via external programs.

### Lander VERIFIED (catalogs): CUP 1983, LMS LNS 74, 320 pp; chapters Symmetric designs, An algebraic approach, Automorphisms, Difference sets, Multiplier theorems, Open questions, Appendices.
### Schmidt LNM 1797 VERIFIED (Springer/catalog): 2002, viii+108 pp; ch. 1 Intro, 2 Field descent, 3 Exponent bounds, 4 Two-weight irreducible cyclic codes.
### He-Wu repo README READ: sds.json snapshot (SHA-256 checked), count_open_cases.py, --write-csv -> cumulative_exclusions.csv (case, stage, witness), remaining_open_cases.csv; prints PASS/FAIL per count; expected 67,823 / 45,361 / 22,462.

## Conclusions (draft)
1. Main-text new numbered results in every comparable paper: 1 (Baumert-Gordon), 3 (Gordon 2021), ~7 one-per-case (AGZ), ~8 (He-Wu), ~8 general + ~12 case corollaries (Tan). P2 §3: 31 (24 after the full demotion list). Tan is the only one near P2's breadth.
2. No paper prints the per-case list of settled cases; they print survivors (open) and counts; per-case = database / repo CSV.
3. Criterion<->case links: Baumert-Gordon "Reference" column; Tan cell codes (A)-(J); He-Wu one summary table in intro with counts per theorem (cumulative order). P2 has two per-criterion count tables (tab:overview §3, tab:settled §6) -> merge candidate.
4. Formal papers: no numbered theorems, results cited by formal names, explicit "what is not checked", pinned branch/DOI (Keller Zenodo, hexagon branch).
5. EJC: no page limit, separate appendices allowed, single-file LaTeX + e-jc.sty at acceptance, AI-proof policy.

### EJC submission page (READ, combinatorics.org/ojs/index.php/eljc/about/submissions)
- "There is no page limit, so include all relevant details."
- separate appendices may be uploaded at submission; final: all sources as "supplementary files", LaTeX in a SINGLE file incl. bibliography; must use e-jc.sty (P2 uses amsart + \input -> must change at acceptance).
- AI policy: "If you obtained any proof using AI, do not proceed unless you rewrote the proof in your own words and can vouch for every step." "Papers mostly written by AI without thorough checking by humans will not be accepted." -> matters for P2 sec ai.tex.
