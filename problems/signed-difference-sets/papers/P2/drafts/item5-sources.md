# Item 5: sources cited but not read by us (2026-12-02)

The fix pass kept the frozen wording and "see" where a source is not on disk. The user fetches; PDFs go to
`scratch/lit-p2/` (git-ignored, never committed). DOIs are those of `refs.bib`, checked against Crossref on
2026-12-01 (`drafts/credit-checks-log.md`), except Lehmer 1953 (Crossref, 2026-12-02). After a fetch: compare the
statement we print with the published one, fix heading, numbers and wording, and note it here.

On disk already (read): Pott 1995, Davis-Jedwab 1997, Dillon 1985, ALMNR 2006, FLSS 2014, FMX 2016, Gordon 2022 (small
lambda), Gordon (signed difference sets), Gordon-Schmidt's survey, Tan 2018, Christian-Shader 2004, Miller 2025, Schmidt's
notes on multipliers, Arasu-Ma 2001, He-Wu, Schmidt-Smith 2013, Hagita-Schmidt 2001, Polhill 2009, Ang-Ma; Lander 1983 in
part.

## A. We restate their statement or build a proof on it (fetch these first)

| # | Source | DOI | What the paper takes from it |
|---|---|---|---|
| 1 | Turyn, Character sums and difference sets, Pacific J. Math. 15 (1965) | 10.2140/pjm.1965.15.319 (open access) | Result `res:turyn`; Lemma 3, Thm 6, Lemma 5, Lemma 8, Thm 12 |
| 2 | McFarland, Sub-difference sets of Hadamard difference sets, JCTA 54 (1990) | 10.1016/0097-3165(90)90009-L | Result `res:descent` |
| 3 | Ma, Polynomial addition sets, thesis, Hong Kong 1985 | 10.5353/th_b3123054 (open access) | Result `res:ma` |
| 4 | Leung, Schmidt, The field descent method, DCC 36 (2005) | 10.1007/s10623-004-1703-7 | Thms A, B (Remark `rem:leungschmidtAB`); Result 2.5 and Thm 4.1 |
| 5 | Arasu, Ma, Abelian difference sets without self-conjugacy, DCC 15 (1998) | 10.1023/A:1008323907194 | Lemma 1 (Result `thm:kronecker`) |
| 6 | Schmidt, Characters and Cyclotomic Fields in Finite Geometry, LNM 1797 (2002) | 10.1007/b84213 | Thms 2.2.8, 2.3.2 (Result `res:fbound`) |
| 7 | Leung, Ma, Schmidt, A multiplier theorem, JCTA 124 (2014) | 10.1016/j.jcta.2014.02.001 | Thm 1.4, Result 1.3 (Section 7) |
| 8 | Johnsen, The inverse multiplier for abelian group difference sets, Canad. J. Math. 16 (1964) | 10.4153/CJM-1964-076-5 | his theorem, at Proposition `ex:johnsen` |
| 9 | Ma, Schmidt, On (p^a,p,p^a,p^(a-1))-relative difference sets, DCC 6 (1995) | 10.1007/BF01390771 | Lemma 3.2 (Example `ex:ma-noncyclic`, Problem `prob:ma`, Theorem `thm:rulee`) |
| 10 | Iiams, Liebler, Smith, in Groups, Difference Sets, and the Monster (1996) | 10.1515/9783110893106.157 | Section 2: the inversion formula (Lemma `thm:ils`) |
| 11 | Iiams, Lander's tables are complete!, in Difference Sets, Sequences and their Correlation Properties (1999) | 10.1007/978-94-011-4459-9_10 | Section 2, Thm 4.8 (Lemma `thm:ils`, Proposition `prop:klein`) |
| 12 | Arasu, Jungnickel, Ma, Pott, Strongly regular Cayley graphs with lambda - mu = -1, JCTA 67 (1994) | 10.1016/0097-3165(94)90007-8 | Thm 1.1 (Proposition `res:onezero`, Appendix A.1) |
| 13 | Delsarte, Goethals, Seidel, Orthogonal matrices with zero diagonal II, Canad. J. Math. 23 (1971) | 10.4153/CJM-1971-091-X | the symmetry in Proposition `res:onezero` |
| 14 | Leung, Ma, Schmidt, On Lander's conjecture ..., DCC 56 (2010) | 10.1007/s10623-009-9344-5 | Thm 1.3 (Problem `prob:lander`, the (4606,1536,512) paragraph) |
| 15 | Wilbrink, A note on planar difference sets, JCTA 38 (1985) | 10.1016/0097-3165(85)90028-7 | Theorem `thm:wilbrink` |
| 16 | Arasu, On Wilbrink's theorem, JCTA 44 (1987) | 10.1016/0097-3165(87)90068-9 | Theorem `thm:wilbrink` |
| 17 | Tan, Character and multiplier obstructions for circulant weighing matrices (2026, `tan26`: no venue or DOI in our bibliography) | - | Lemma 2.5, Thm 3.1, Thm 4.3: the entry itself needs its source |

## B. Cited for a credit, a parameter set or a construction (a "see" citation is defensible; fetch if easy)

| Source | DOI |
|---|---|
| Wallis, Whiteman, Some results on weighing matrices, Bull. Austral. Math. Soc. 12 (1975) | 10.1017/S0004972700024096 (open access) |
| Arasu, Seberry, On circulant weighing matrices, Australas. J. Combin. 17 (1998) 21-37 | no DOI; free at ajc.maths.uq.edu.au |
| Arasu, A reduction theorem for circulant weighing matrices, Australas. J. Combin. 18 (1998) 111-114 | no DOI; free at ajc.maths.uq.edu.au |
| Arasu, Hollon, Group developed weighing matrices, Australas. J. Combin. 55 (2013) 205-233 | no DOI; free at ajc.maths.uq.edu.au |
| Arasu, Kotsireas, Koukouvinos, Seberry, Australas. J. Combin. 48 (2010) 43-51 | no DOI; free at ajc.maths.uq.edu.au |
| Arasu, Gordon, Zhang, New nonexistence results on circulant weighing matrices, Cryptogr. Commun. 13 (2021) | 10.1007/s12095-021-00492-0 |
| Arasu, Bayes, Nabavi, Trans. Comb. 4 (2015) 43-52 | no DOI; open access at the journal |
| Arasu, Davis, Jedwab, Combinatorica 15 (1995) | 10.1007/BF01299738 |
| Arasu, Dillon, Perfect ternary arrays (1999) | 10.1007/978-94-011-4459-9_1 |
| Hall, Ryser, Cyclic incidence matrices, Canad. J. Math. 3 (1951) | 10.4153/CJM-1951-050-8 |
| Baumert, Cyclic Difference Sets, LNM 182 (1971) | 10.1007/BFb0061260 |
| Lander, Symmetric Designs (1983), the chapters not on disk | 10.1017/CBO9780511662164 |
| Calderbank, Kantor, The geometry of two-weight codes, Bull. London Math. Soc. 18 (1986) | 10.1112/blms/18.2.97 |
| Ma, A survey of partial difference sets, DCC 4 (1994) | 10.1007/BF01388454 |
| Malandro, Smith, Partial difference sets in C_(2^n) x C_(2^n), Discrete Math. 343 (2020) | 10.1016/j.disc.2019.111744 |
| Berlekamp, van Lint, Seidel (1973) | 10.1016/B978-0-7204-2262-7.50008-9 |
| He, Chen, Ge, New constructions of signed difference sets, DCC 92 (2024) | 10.1007/s10623-024-01389-8 |
| Hollon, Rangaswamy, Setlur, J. Algebraic Combin. 50 (2019) | 10.1007/s10801-018-0835-1 |
| Ebert, Partitioning projective geometries into caps, Canad. J. Math. 37 (1985) | 10.4153/CJM-1985-063-1 |
| Lehmer, On residue difference sets, Canad. J. Math. 5 (1953) | 10.4153/CJM-1953-047-3 |
| Li, Momihara (2025) | arXiv:2507.18045 |
| Huczynska, Kalayci (2026) | arXiv:2605.19596 (read only through a summarizer, review R126) |
| Paley 1933; Singer 1938; Whiteman 1962; Ding, Helleseth 1998; Ipatov 1979 | classics cited for a name; no statement of theirs is restated |
| Goryainov, Shalaginov 2014; Panasenko, Shalaginov 2022 | added by the Section 10 writer; no record that they were read |
| McFarland's thesis (Ohio State 1970) | not online; cited through Leung-Ma-Schmidt and Miller |
