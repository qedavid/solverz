# Item 5: fetching the cited sources (2026-12-03)

Sources of `item5-sources.md` (groups A and B), three method references, and the other cited `refs.bib` keys not
yet on disk. PDFs in `scratch/lit-p2/<bibkey>.pdf` (git-ignored, never committed). Each file was checked with
`pdfinfo` and its first page (`pdftotext -l 1`; `schmidt-jaco` has no text layer, its first page was rendered and
read): title and authors match, page count fits. Keys `kirkpatrick83`, `elser07`, `huangfu-hall18` are provisional
(not yet in `refs.bib`). Only legal open routes were used; sites that refused automated access got at most one
alternative route.

Totals: 31 fetched (7 of group A); 27 for the user (9 of group A; 2 of the 27 are not online at all), plus the
journal versions of 5 fetched preprints and of `leung-ma-schmidt14` if a numbered result is quoted from them.
Already on disk and not refetched: see the end.

## tan26

Found: M. M. Tan, "Character and Multiplier Obstructions for Circulant Weighing Matrices", arXiv:2608.18468 [math.CO],
v1 2026-08-19, v2 2026-09-01; author at the School of Computer and Cyber Sciences, Augusta University. No journal
reference or DOI on arXiv (checked 2026-12-03). `refs.bib` already carries "Preprint, arXiv:2608.18468", so
`item5-sources.md` row 17 ("no venue or DOI in our bibliography") is out of date: the identifier is the arXiv number.
The abstract proves the nonexistence of CW(105,36), CW(140,36), CW(116,49), CW(120,49), CW(192,49), CW(140,64),
CW(180,64), CW(196,64). Fetched as `tan26.pdf` (v2). Whether its Lemma 2.5, Thm 3.1, Thm 4.3 match our citations is
not checked here (first page only).

## 1. Fetched

| bibkey | title | source URL | file | checked |
|---|---|---|---|---|
| turyn | Character sums and difference sets (PJM 15, 1965) [A1] | https://msp.org/pjm/1965/15-1/pjm-v15-n1-p32-s.pdf | turyn.pdf (31 pp.) | yes |
| leung-schmidt | The field descent method (DCC 36, 2005) [A4]; author's copy | https://personal.ntu.edu.sg/bernhard/Publications/pub/field.pdf | leung-schmidt.pdf (22 pp.) | yes |
| johnsen64 | The inverse multiplier for abelian group difference sets (CJM 16, 1964) [A8] | Cambridge Core, free access (DOI 10.4153/CJM-1964-076-5) | johnsen64.pdf (10 pp.) | yes |
| ma-schmidt | On (p^a,p,p^a,p^(a-1))-relative difference sets (DCC 6, 1995) [A9]; journal scan on the author's page | https://personal.ntu.edu.sg/bernhard/Publications/pub/RDS_n_prime.pdf | ma-schmidt.pdf (15 pp.) | yes |
| dgs71 | Orthogonal matrices with zero diagonal. II (CJM 23, 1971) [A13] | Cambridge Core, free access (DOI 10.4153/CJM-1971-091-X) | dgs71.pdf (17 pp.) | yes |
| lms10 | On Lander's conjecture for difference sets whose order is a power of 2 or 3 (DCC 56, 2010) [A14]; author's copy | https://personal.ntu.edu.sg/bernhard/Publications/pub/lander23.pdf | lms10.pdf (10 pp.) | yes |
| tan26 | Character and multiplier obstructions for circulant weighing matrices [A17] | https://arxiv.org/pdf/2608.18468 (v2) | tan26.pdf (20 pp.) | yes |
| wallis-whiteman | Some results on weighing matrices (BAMS 12, 1975) | Cambridge Core, free access (DOI 10.1017/S0004972700024096) | wallis-whiteman.pdf (15 pp.) | yes |
| arasu-seberry | On circulant weighing matrices (AJC 17, 1998) | https://ajc.maths.uq.edu.au/download/17/ocr-ajc-v17-p21.pdf | arasu-seberry.pdf (18 pp.) | yes |
| arasu98 | A reduction theorem for circulant weighing matrices (AJC 18, 1998) | https://ajc.maths.uq.edu.au/download/18/ocr-ajc-v18-p111.pdf | arasu98.pdf (4 pp.) | yes |
| arasu-hollon | Group developed weighing matrices (AJC 55, 2013) | https://ajc.maths.uq.edu.au/download/55/ajc_v55_p205.pdf | arasu-hollon.pdf (29 pp.) | yes |
| akks10 | On circulant and two-circulant weighing matrices (AJC 48, 2010) | https://ajc.maths.uq.edu.au/download/48/ajc_v48_p043.pdf | akks10.pdf (9 pp.) | yes |
| agz | New nonexistence results on circulant weighing matrices; arXiv v3, not the journal version | https://arxiv.org/pdf/1908.08447v3 | agz.pdf (12 pp.) | yes |
| abn | Nonexistence of two circulant weighing matrices of weight 81 (Trans. Comb. 4, 2015; DOI 10.22108/toc.2015.6225, not in `refs.bib`) | https://toc.ui.ac.ir/article_6225_af3067b9d7efcee63f730ffc3790c91d.pdf | abn.pdf (10 pp.) | yes |
| hall-ryser51 | Cyclic incidence matrices (CJM 3, 1951) | Cambridge Core, free access (DOI 10.4153/CJM-1951-050-8) | hall-ryser51.pdf (8 pp.) | yes |
| calderbank-kantor | The geometry of two-weight codes (BLMS 18, 1986); author's page, OCR partly garbled | https://darkwing.uoregon.edu/~kantor/PAPERS/2-WeightCodes.pdf | calderbank-kantor.pdf (26 pp.) | yes |
| malandro-smith | Partial difference sets in C_(2^n) x C_(2^n); arXiv v1 | https://arxiv.org/pdf/1811.11223 | malandro-smith.pdf (29 pp.) | yes |
| bvls73 | A strongly regular graph derived from the perfect ternary Golay code (1973); publisher's PDF in the TU/e repository | https://pure.tue.nl/ws/files/2157517/593575.pdf | bvls73.pdf (7 pp.) | yes |
| hcg | New constructions of signed difference sets; arXiv v1 | https://arxiv.org/pdf/2306.05631 | hcg.pdf (18 pp.) | yes |
| ebert85 | Partitioning projective geometries into caps (CJM 37, 1985) | Cambridge Core, free access (DOI 10.4153/CJM-1985-063-1) | ebert85.pdf (13 pp.) | yes |
| lehmer53 | On residue difference sets (CJM 5, 1953) | Cambridge Core, free access (DOI 10.4153/CJM-1953-047-3) | lehmer53.pdf (8 pp.) | yes |
| li-momihara | Cyclotomic construction of lambda-fold near-factorizations of cyclic groups | https://arxiv.org/pdf/2507.18045 | li-momihara.pdf (11 pp.) | yes |
| huczynska-kalayci | Cyclotomic skew partial difference sets and partial difference families | https://arxiv.org/pdf/2605.19596 | huczynska-kalayci.pdf (27 pp.) | yes |
| singer38 | A theorem in finite projective geometry and some applications to number theory (TAMS 43, 1938) | https://www.ams.org/journals/tran/1938-043-03/S0002-9947-1938-1501951-4/S0002-9947-1938-1501951-4.pdf | singer38.pdf (9 pp.) | yes |
| goryainov-shalaginov | Cayley-Deza graphs with fewer than 60 vertices (SEMR 11, 2014) | http://semr.math.nsc.ru/v11/p268-310.pdf | goryainov-shalaginov.pdf (43 pp.) | yes |
| panasenko-shalaginov | Classification of divisible design graphs with at most 39 vertices; arXiv v3 | https://arxiv.org/pdf/2109.12805 | panasenko-shalaginov.pdf (13 pp.) | yes |
| huangfu-hall18 | Parallelizing the dual revised simplex method (method reference); arXiv v1, not the journal version | https://arxiv.org/pdf/1503.01889 | huangfu-hall18.pdf (27 pp.) | yes |
| mcfarland-rice | Translates and multipliers of abelian difference sets (PAMS 68, 1978); cited, not in item 5 | https://www.ams.org/journals/proc/1978-068-03/S0002-9939-1978-0462976-4/S0002-9939-1978-0462976-4.pdf | mcfarland-rice.pdf (5 pp.) | yes |
| schmidt-jaco | On (p^a,p^b,p^a,p^(a-b))-relative difference sets (JAC 6, 1997); author's preprint of 1996-06-05; cited, not in item 5 | https://personal.ntu.edu.sg/bernhard/Publications/pub/relp%5Ea.pdf | schmidt-jaco.pdf (22 pp.) | yes (rendered) |
| ma-schmidt-jcta | The structure of the abelian groups containing McFarland difference sets (JCTA 70, 1995); journal scan on the author's page; cited, not in item 5 | https://personal.ntu.edu.sg/bernhard/Publications/pub/McFarland.pdf | ma-schmidt-jcta.pdf (10 pp.) | yes |
| kohnert | Constructing two-weight codes with prescribed groups of automorphisms (DAM 155, 2007); author's updated version, August 2007; cited, not in item 5 | https://www.mathe2.uni-bayreuth.de/axel/twoweight07.pdf | kohnert.pdf (13 pp.) | yes |

Author's copies and arXiv versions can differ from the published text in numbering and wording; compare numbered
results against the journal version before quoting them.

## 2. For the user

Group A first. "Refused" means the site served a bot challenge to plain downloads; these are free in a normal browser.

| bibkey | full reference | DOI | why not fetched | hint |
|---|---|---|---|---|
| mcfarland90 [A2] | R. L. McFarland, Sub-difference sets of Hadamard difference sets, J. Combin. Theory Ser. A 54 (1990) 112-122 | 10.1016/0097-3165(90)90009-L | refused (ScienceDirect captcha); CORE has no full text | Elsevier open archive: free PDF on ScienceDirect in a browser |
| ma-thesis [A3] | S. L. Ma, Polynomial addition sets, PhD thesis, University of Hong Kong, 1985 | 10.5353/th_b3123054 | refused (HKU Scholars Hub Cloudflare challenge, page and bitstream) | free in a browser: https://hub.hku.hk/handle/10722/34236 |
| arasu-ma98 [A5] | K. T. Arasu, S. L. Ma, Abelian difference sets without self-conjugacy, Des. Codes Cryptogr. 15 (1998) 223-230 | 10.1023/A:1008323907194 | paywall; no author copy found (Wright State CoreScholar has metadata only) | Springer Link via a library; or ask Ma or Arasu |
| schmidt-lnm [A6] | B. Schmidt, Characters and Cyclotomic Fields in Finite Geometry, Lecture Notes in Math. 1797, Springer, 2002 | 10.1007/b84213 | paywall (book); not on the author's page | university library (print or SpringerLink) |
| leung-ma-schmidt14 [A7] | K. H. Leung, S. L. Ma, B. Schmidt, A multiplier theorem, J. Combin. Theory Ser. A 124 (2014) 228-243 | 10.1016/j.jcta.2014.02.001 | not needed now: the author's copy is on disk as `scratch/r-mcfarland/lit/schmidt-multipliers.pdf` (item 5 calls it "Schmidt's notes on multipliers"; its first page is this paper) | journal version: Elsevier open archive on ScienceDirect, in a browser |
| ils [A10] | J. E. Iiams, R. A. Liebler, K. W. Smith, Difference sets in nilpotent groups with large Frattini quotient: geometric methods and (375,34,3), in Groups, Difference Sets, and the Monster, de Gruyter, 1996, 157-168 | 10.1515/9783110893106.157 | paywall | de Gruyter via a library |
| iiams [A11] | J. E. Iiams, Lander's tables are complete!, in Difference Sets, Sequences and their Correlation Properties, NATO Sci. Ser. C 542, Kluwer, 1999, 239-257 | 10.1007/978-94-011-4459-9_10 | paywall; no free copy found | SpringerLink via a library (same volume as `arasu-dillon`) |
| ajmp [A12] | K. T. Arasu, D. Jungnickel, S. L. Ma, A. Pott, Strongly regular Cayley graphs with lambda - mu = -1, J. Combin. Theory Ser. A 67 (1994) 116-125 | 10.1016/0097-3165(94)90007-8 | refused (ScienceDirect captcha) | Elsevier open archive: free on ScienceDirect in a browser |
| wilbrink [A15] | H. A. Wilbrink, A note on planar difference sets, J. Combin. Theory Ser. A 38 (1985) 94-95 | 10.1016/0097-3165(85)90028-7 | refused (ScienceDirect captcha) | Elsevier open archive: free on ScienceDirect in a browser |
| arasu-wilbrink [A16] | K. T. Arasu, On Wilbrink's theorem, J. Combin. Theory Ser. A 44 (1987) 156-158 | 10.1016/0097-3165(87)90068-9 | refused (ScienceDirect captcha) | Elsevier open archive: free on ScienceDirect in a browser |
| elser07 | V. Elser, I. Rankenburg, P. Thibault, Searching with iterated maps, Proc. Natl. Acad. Sci. USA 104 (2007) 418-423 | 10.1073/pnas.0606359104 | refused (PNAS and Europe PMC both serve a bot challenge) | free in a browser at pnas.org or PubMed Central PMC1766399 |
| kirkpatrick83 | S. Kirkpatrick, C. D. Gelatt, M. P. Vecchi, Optimization by simulated annealing, Science 220 (1983) 671-680 | 10.1126/science.220.4598.671 | paywall (Science archive needs a login) | science.org with a free AAAS account, or a library |
| adj95 | K. T. Arasu, J. A. Davis, J. Jedwab, A nonexistence result for abelian Menon difference sets using perfect binary arrays, Combinatorica 15 (1995) 311-317 | 10.1007/BF01299738 | refused (University of Richmond repository and CORE serve 403 to scripts) | free in a browser: https://scholarship.richmond.edu/mathcs-faculty-publications/139 |
| whiteman62 | A. L. Whiteman, A family of difference sets, Illinois J. Math. 6 (1962) 107-121 | 10.1215/ijm/1255631810 | refused (Project Euclid bot protection) | free on Project Euclid in a browser |
| ding-helleseth98 | C. Ding, T. Helleseth, New generalized cyclotomy and its applications, Finite Fields Appl. 4 (1998) 140-166 | 10.1006/ffta.1998.0207 | ScienceDirect refuses scripts | likely Elsevier open archive: try ScienceDirect in a browser |
| arasu-ma-jspi01 | K. T. Arasu, S. L. Ma, A nonexistence result on difference sets, partial difference sets and divisible difference sets, J. Statist. Plann. Inference 95 (2001) 67-73; cited, not in item 5 | 10.1016/S0378-3758(00)00278-0 | ScienceDirect refuses scripts | likely Elsevier open archive: try ScienceDirect in a browser |
| arasu-dillon | K. T. Arasu, J. F. Dillon, Perfect ternary arrays, in Difference Sets, Sequences and their Correlation Properties, NATO Sci. Ser. C 542, Kluwer, 1999, 1-15 | 10.1007/978-94-011-4459-9_1 | paywall | SpringerLink via a library |
| baumert | L. D. Baumert, Cyclic Difference Sets, Lecture Notes in Math. 182, Springer, 1971 | 10.1007/BFb0061260 | paywall (book) | library |
| lander | E. S. Lander, Symmetric Designs: An Algebraic Approach, LMS Lecture Note Ser. 74, Cambridge Univ. Press, 1983 (chapters not on disk) | 10.1017/CBO9780511662164 | paywall (book) | library |
| ma94 | S. L. Ma, A survey of partial difference sets, Des. Codes Cryptogr. 4 (1994) 221-261 | 10.1007/BF01388454 | paywall; no free copy found | SpringerLink via a library |
| hrs | J. R. Hollon, M. Rangaswamy, P. Setlur, New families of optimal high-energy ternary sequences having good correlation properties, J. Algebraic Combin. 50 (2019) 1-38 | 10.1007/s10801-018-0835-1 | paywall; no preprint found | SpringerLink via a library |
| paley33 | R. E. A. C. Paley, On orthogonal matrices, J. Math. Phys. 12 (1933) 311-320 | 10.1002/sapm1933121311 | paywall (Wiley) | Wiley via a library |
| ipatov | V. P. Ipatov, Ternary sequences with ideal periodic autocorrelation properties, Radio Eng. Electron. Phys. 24 (1979) 75-79 | none | not online | library (interlibrary loan); cited through `arasu-dillon` |
| mcfarland-thesis | R. L. McFarland, On multipliers of abelian difference sets, PhD thesis, Ohio State University, 1970 | none | not online | ProQuest Dissertations via a library, or OSU interlibrary loan |
| arasu-xiang | K. T. Arasu, Q. Xiang, Multiplier theorems, J. Combin. Des. 3 (1995) 257-268; cited, not in item 5 | 10.1002/jcd.3180030403 | paywall; no free copy found | Wiley via a library |
| bjl | T. Beth, D. Jungnickel, H. Lenz, Design Theory, 2nd ed., Cambridge Univ. Press, 1999; cited, not in item 5 | 10.1017/CBO9780511549533 | paywall (book) | library |
| bhatia-davis | R. Bhatia, C. Davis, A better bound on the variance, Amer. Math. Monthly 107 (2000) 353-357; cited, not in item 5 | 10.2307/2589180 | paywall (JSTOR, Taylor & Francis) | JSTOR via a library |
| arasu89 | K. T. Arasu, Singer groups of biplanes of order 25, Arch. Math. 53 (1989) 622-624; cited, not in item 5 | 10.1007/BF01199823 | paywall | SpringerLink via a library |
| agz, hcg, malandro-smith, panasenko-shalaginov, huangfu-hall18 | journal versions of the preprints fetched above | 10.1007/s12095-021-00492-0; 10.1007/s10623-024-01389-8; 10.1016/j.disc.2019.111744; (J. Combin. Des. 2022, DOI not in `refs.bib`); 10.1007/s12532-017-0130-5 | paywall | needed only if a numbered result is quoted from the journal version |
| lean4, mathlib, datasets | `lean4`, `mathlib`, `gordon-db`, `gordon-db-0363d5b`, `gordon-ds-db`, `gordon-cw-db`, `gordon-rds-db`, `proofxiv-a`, `proofxiv-b`, `johnson-sds`, `masselot`, `gokanakonda`, `4ndrxxs` | see `refs.bib` | out of scope (software, datasets, repositories, deposits) | none needed |

## Already on disk (not refetched)

`pott`, `davis-jedwab`, `dillon85`, `almnr06` (`lit-p2/almnr-2006.pdf` is the DCC 41 weight-2^(2t) paper), `flss`,
`fmx`, `gordon20` (`lit-p2/gordon-2022.pdf`), part of `lander`, `ang-ma05`, `hagita-schmidt`, `polhill09`
(`r-credits3/pdf/{am,hs,po}.pdf`), `miller`, `leung-ma-schmidt14` (`r-mcfarland/lit/`), `arasu-ma01` (`c88-full/lit/`),
`he-wu`, `schmidt-smith` (`refuter/c37/lit/`), `gordon-schmidt` (`r-theoremA/lit/`), `tan` (`reviews/R56/tan2018.txt`),
`gordon`, `christian-shader` (`reviews/R66/lit/`).
