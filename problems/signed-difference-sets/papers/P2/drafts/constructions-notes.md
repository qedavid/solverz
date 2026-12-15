# Draft notes: Section 5 "Constructions" (2026-11-28)

Decisions 12, 14 (a)–(c), 15 of [revision.md](../revision.md). Nothing outside `drafts/` and `data/existence/` was edited.

## Files

- `constructions.tex`: the draft, to replace `sections/constructions.tex`.
- `constructions-existence.patch` (apply from the repository root with `git apply`): adds `existence.py`, runs it in
  `latexmkrc`, inputs `build/existence` in `main.tex`, and makes `appendix.py` input the parameter table. Then run
  `python appendix.py` once.
- `../data/existence/`: `methods.tsv`, `triples.tsv`, `structure.tsv`, `prime_detail.tsv` copied unchanged from
  `scratch/p2-work/a8/` (working-tree `instances.csv`, N2996 already out: 477 sets); `credits.tsv` is new, curated
  from R9, R34, R96, R100, R101, `solutions.md` (provenance column, not printed).

Tested in a scratch copy: `existence.py` runs; the paper builds with lualatex, no undefined references.

## Outline

5 Constructions: intro (construction = Lean theorem; two paper-only remarks; the three tables).
5.1 General constructions: Ex. pds (the PDS sources); Thm rdsminus, Thm rdscomb, kept, hypotheses worded as in Lean
(`|R| = q`, `|G| = n(q+1)`; semiregular `|R| = n²`, `|G| = n³`, `λ = n`), plus Gordon's sporadic sets they explain;
Remark doubling (general and twisted form, proof, credit); Remark skewpds (skew Hadamard DS minus a PDS with
λ − μ = −1, proof; gives the (243,121,40) set).
5.2 Sets found by search: Table methods; one paragraph per search method, with Dillon's trick and Hagita–Schmidt.
5.3 Credits: Table credits; the six (64,22,6) sets (label of decision 5d / A12b); Gordon's update (to appear; N2996
his, not counted).
5.4 The parameters (counts; Table triples in the appendix). 5.5 Example (25,12,1), kept.
5.6 Structure of our sets: for the discussion section (marked in the file), all computed.

## Generated (existence.py → build/)

Tables: `tab:methods` (sets per method, found, Gordon-decided), `tab:credits` (19 rows, 48 sets, † Gordon),
`tab:triples` (162 triples, ∗ known elsewhere, † Gordon), `tab:nonmult` (12 sets).
Macros: `\exSets` 477, `\exSetsCyclic` 25, `\exGordonDecided` 18, `\exGordonSinger` 2, `\exMethods` 19,
`\excount{<key>}` and `\excount{<key>Found}` per method (pds 7, rds 20, doubling 8, hcg 2, fmx 7, cyclotomy 9,
singeripatov 2, transfer 142, orbit 133, join 38, norm 36, block 31, exhaustive 13, annealing 13, multorbit 8, rrr 3,
weighprod 3, inertia 1, fibre 1), `\excount{transferTwo|Three|Four|Noncyclic|Seven}` 109/24/1/6/2,
`\excount{rdsMinus|rdsComb}` 1/19, `\excount{group<lean|known|search>}` 27/28/422, `\exCredited` 48,
`\exCreditRows` 19, `\exHeWuOther` 6, `\exTriples` 162, `\exTriplesNew` 156, `\exTriplesNewGordon` 9,
`\exTriplesElsewhere` 6 (+ `List`), `\exTriplesCyclic` 25, `\exTriplesNegLam` 0, `\exTriplesAdmitDS` 0, `\exStored` 475,
`\exSigned` 475, `\exMTrivial` 348, `\exMNontrivial` 127, `\exMinusOne` 60, `\exMinusOneIdentity` 16, `\exJohnsenParity` 60, `\exJohnsenGcd` 49,
`\exJohnsenRank` 10, `\exCoprime` 19, `\exMcFarlandHolds` 19, `\exNoFeature` 319, `\exMultPop` 40, `\exMultTests` 43,
`\exMultFail` 12, `\exMultPopCoprime` 18, `\exMultFailCoprime` 2 (+ `List`), `\exFMTPop` 4, `\exFMTFail` 1 (+ `List`),
`\exMultTwoTests` 17, `\exMultTwoFail` 12, `\exMultTwoSupport` 3, `\exMultOddTests` 26, `\exMultOddFail` 1.
The generator asserts what the text words as "all" or "none".

## Missing references (`\citeM` in the draft; replace by `\cite` once added)

```bibtex
@article{almnr06,
  author  = {Arasu, K. T. and Leung, Ka Hin and Ma, Siu Lun and Nabavi, Ali and Ray-Chaudhuri, D. K.},
  title   = {Circulant weighing matrices of weight $2^{2t}$},
  journal = {Designs, Codes and Cryptography}, volume = {41}, pages = {111--123}, year = {2006},
  doi     = {10.1007/s10623-006-0026-2}, note = {Thm. 2.3; not opened (paywalled), stated in akks10 and arXiv:1711.02502},
}
@article{akks10,
  author  = {Arasu, K. T. and Kotsireas, Ilias S. and Koukouvinos, Christos and Seberry, Jennifer},
  title   = {On circulant and two-circulant weighing matrices},
  journal = {Australasian Journal of Combinatorics}, volume = {48}, pages = {43--51}, year = {2010},
}
@incollection{bvls73,
  author    = {Berlekamp, E. R. and van Lint, J. H. and Seidel, J. J.},
  title     = {A strongly regular graph derived from the perfect ternary {G}olay code},
  booktitle = {A Survey of Combinatorial Theory}, editor = {Srivastava, J. N.},
  publisher = {North-Holland}, address = {Amsterdam}, pages = {25--30}, year = {1973},
  doi       = {10.1016/B978-0-7204-2262-7.50008-9},
}
@article{paley33,
  author  = {Paley, R. E. A. C.}, title = {On orthogonal matrices},
  journal = {Journal of Mathematics and Physics}, volume = {12}, pages = {311--320}, year = {1933},
  doi     = {10.1002/sapm1933121311},
}
@article{singer38,
  author  = {Singer, James},
  title   = {A theorem in finite projective geometry and some applications to number theory},
  journal = {Transactions of the American Mathematical Society}, volume = {43}, pages = {377--385}, year = {1938},
  doi     = {10.1090/S0002-9947-1938-1501951-4},
}
@article{whiteman62,
  author  = {Whiteman, Albert Leon}, title = {A family of difference sets},
  journal = {Illinois Journal of Mathematics}, volume = {6}, pages = {107--121}, year = {1962},
  doi     = {10.1215/ijm/1255631810},
}
@article{ding-helleseth98,
  author  = {Ding, Cunsheng and Helleseth, Tor}, title = {New generalized cyclotomy and its applications},
  journal = {Finite Fields and Their Applications}, volume = {4}, pages = {140--166}, year = {1998},
  doi     = {10.1006/ffta.1998.0207},
}
@article{malandro-smith,
  author  = {Malandro, Martin E. and Smith, Ken W.},
  title   = {Partial difference sets in {$C_{2^n}\times C_{2^n}$}},
  journal = {Discrete Mathematics}, volume = {343}, number = {4}, pages = {111744}, year = {2020},
  doi     = {10.1016/j.disc.2019.111744}, note = {arXiv:1811.11223},
}
@article{ma94,
  author  = {Ma, Siu Lun}, title = {A survey of partial difference sets},
  journal = {Designs, Codes and Cryptography}, volume = {4}, pages = {221--261}, year = {1994},
  doi     = {10.1007/BF01388454},
}
@article{dillon85,
  author  = {Dillon, J. F.}, title = {Variations on a scheme of {M}c{F}arland for noncyclic difference sets},
  journal = {Journal of Combinatorial Theory, Series A}, volume = {40}, pages = {9--21}, year = {1985},
  doi     = {10.1016/0097-3165(85)90043-3},
}
@article{johnsen64,
  author  = {Johnsen, E. C.}, title = {The inverse multiplier for abelian group difference sets},
  journal = {Canadian Journal of Mathematics}, volume = {16}, pages = {787--796}, year = {1964},
  doi     = {10.4153/CJM-1964-076-5},
}
@misc{gordon-db-0363d5b,
  author = {Gordon, Daniel M.}, title = {La {J}olla Signed Difference Set Repository},
  howpublished = {\url{https://github.com/dmgordo/signed-difference-sets}},
  note   = {File \texttt{sds.json} at commit \texttt{0363d5b} (2026-11-12, ``Final update to SDS dataset'')},
}
@misc{gordon-26,
  author = {Gordon, Daniel M.}, title = {[title unknown]}, note = {To appear},
}
```

To verify before adding: Malandro–Smith journal data (the library lists only arXiv:1811.11223); the BvLS DOI;
gordon-26's title (ask Gordon, B in plan.md). Ma 1994 Thm 5.6(b) is quoted from R101 (snippet only).

## Credits added (Table credits, with our part)

He–Chen–Ge Thm 4.1 at m = 1 (27,10,1); transported to C3³ × C9 (243,82,1); with Z11 and Paley's set, parameters of
(363,122,1) (equality not tested); the block family (cq², q² + c − 2, c − 2) behind seven sets (c ≠ 3: no source).
FMX Gauss periods (7 sets). Paley minus Berlekamp–van Lint–Seidel (243,121,40). Semilinear and generalized
cyclotomy (Whiteman, Ding–Helleseth frameworks), order-16 / octic classes. PDS sources: PCP (Ma 1994), hyperoval and
semiprimitive cyclotomy (Calderbank–Kantor), NL₈(5) and L₁₆(7) (Malandro–Smith), rook graph (36,11,2). Doubling
(ALMNR 2006 Thm 2.3 / AKKS 2010 Thm 4; λ ≠ 0 and the twisted T ours). Hagita–Schmidt folding (two C7³ sets).
Singer + Ipatov + Legendre (two sets). Singer projections (two sets, Gordon's update). In the text: Dillon's trick
(index-2 transfers), Gordon §5 (orbit search), Bose via Pott, Gordon's sporadic sets explained by Thms rdsminus,
rdscomb, He–Wu Thm 5.6, the (120,51,2) set is Gordon's, Gordon's update credited as to appear.

## Open points

1. **Doubling has no Lean theorem** in the forward direction (Lean: only each of the 8 sets, and the converse
   `halves_of_isSDS` in `lean/SignedDifferenceSets/Doubling.lean`). Decision 12 asks for a statement matched to its
   Lean theorem, so it is printed as a Remark proved on paper (decision 26). Formalizing it is small (the same algebra as
   `halves_of_isSDS`); then it becomes a Theorem with an appendix row. Same for Remark skewpds, which is new (no source,
   R34 F5) and has had no refuter pass as a general statement.
2. **Appendix scope may understate Theorem halving**: `data/scope.tsv` says the (Z, T) split is in Lean "only via the
   C37 pair check", but `halves_of_isSDS` proves it for `ZMod 2 × K` (2 self-conjugate as `2^i • x = -x`, `4 ∣ k − λ`).
   Add it to `CLOSER["thm:halving"]` in `appendix.py` and recheck the verdict.
3. **refs.bib `almnr` is a different paper** (FFA 12 (2006), weight 16), not the DCC 41 Thm 2.3 of the doubling. Check
   its other use in results.tex (odd-fibre split) against R96 n08.
4. Count drift: `\exSets` = 477 (working tree, N2996 out, decision 2) while `\ourExists` = 478 at `p2-baseline`; they
   agree once A13 moves the baseline. `data/existence/` is a snapshot of A8's output; A8's scripts stay in scratch and
   read main-folder scratch files, so the data cannot be regenerated from the repository (commit them, or say so).
5. Pending: the non-multiplier facts (`\leanpending` in 5.6, Lean check running). When done, name the Lean theorems
   and drop `\leanpending`; the rest of 5.6 stays "computed".
6. 5.6 counts only our 475 stored sets (the two folded C7³ sets have no object file); A8's `structure.md` counts all
   524 stored sets, so its numbers differ (356 vs 348 trivial M, 47 vs 44 with −1, population 78 vs 40).
7. (363,122,1): whether our set is the He–Chen–Ge-type set was never tested (R96 z3); the text says so.
8. Hand-typed numbers left: parameters of named objects and examples ((300,55,6), Gordon's sporadic sets, (125,28,3),
   (243,22,1,2), (64,21,8,6), (120,51,2), the (25,12,1) example), dates, and the cells of `credits.tsv`. Counts are
   all macros.
9. Method descriptions in 5.2 for spectral annealing, inertia descent, the weighing product and fibre transfer are
   from the method labels in `methods.tsv` only; check against the round reports. The "Found" column ignores the
   unmapped class "Fourier-side tower" (15 sets, none credited to it).
10. Not added: N130, N132, N137, N139 "also from a (4,4,4,1) relative difference set" (R6 remark, completeness point 10):
    no theorem of the paper covers (32, ·); confirm the construction before crediting.
11. Decision 12 also wants a pointer near Thm halving; suggested sentence after its proof: "Conversely, every such pair
    $Z$, $T$ gives a signed difference set (Remark~\ref{rem:doubling})."
12. The six rows where Gordon's update was first and we also have Lean sets (N319, N320, N29863, N44062, N44153,
    N62263) are not mentioned here; they belong to the introduction's flow table (decision 4).
13. Decision 14d (transfer theorem) is not in the draft; the transfer paragraph is where it would go.
