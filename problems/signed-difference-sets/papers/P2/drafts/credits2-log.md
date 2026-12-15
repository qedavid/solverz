# Credits 2: the release credits and the author's text decisions in P2 (2026-12-05)

Brief: the researcher's of 2026-12-05 evening. Sources: `drafts/review-decisions.md` (the user's eight points, the
agenda of the afternoon, the release decisions), `zenodo/methods.tsv` (credit per method, `paper_label`),
`zenodo/README.template.md` (section "Use of AI"), `reviews/R150.md`, `scratch/prob-ma/notes.md`. Not touched:
`sections/census.tex`, `sections/tables.tex`, the census and number generators, `zenodo/` (another session rebases the
census). Scratch: `scratch/credits2/` (not committed).

## 1. Credits (methods.tsv against P2)

Method: for each of the 87 rows, `scratch/credits2/show.py` prints the statement at `paper_label`, its proof's end and
the paragraph after it; the text before a statement was read where the credit names a source not found after it
(`block`, `fullweight`, `contracted`, `mcfarland`, `johnsonA`). At the statements P2 already said what methods.tsv says for 83 rows (changed: `ruleP`, `ruleW`; differing and kept: `lineblocks`, `defectmult`, below); in the credits table the methods `pds` and `sets` needed changes.
Changes:

- `ruleP` (methods.tsv: "4ndrxxs 2026 (in their bound p < w); independently Schneider, in preparation"),
  `sections/primeonce.tex` after Cor 5.7: "this contains Corollary 5.7, which was found independently, and the cases
  w = 2 and w = p - 1" (P2 had 4ndrxxs but not "independently").
- `ruleW` ("part of the slice lemma it uses is also in 4ndrxxs 2026"), proof of Cor 5.9: "Theorem 5.6 with i = j, a
  case that is also in [4ndrxxs], gives the congruence modulo p" (the credit was only at Theorem 5.6).
- Checker function names dropped from the citations of Johnson's dataset (release decision 3, settles 3c); now plain
  `\cite{johnson-sds}`: `characters.tex` after Thm 4.8 (`square_pulse`) and after Thm 4.19 (`exponent_zero_count`);
  `counting.tex` after Thm 3.4 (`involution_packing`); `multipliers.tex` after Cor 7.3 (`first_multiplier_theorem`);
  `primeonce.tex` after Thm 5.10 (`coprime_part_multipliers`); `technical.tex` after Thm A.29 (`nine_point_plane`),
  after Thm A.32 and after Prop A.33 (`coprime_part_multipliers`). No other `function` citation is left in
  `sections/`, `data/existence/` or the generators.
- `data/existence/credits.tsv` (Table 13, Appendix C), rows of the methods `pds` ("He and Wu 2026") and `sets` ("per case:
  column first_public"; the first public records checked against the release's `cases.csv` and
  `data/existence/first_public.tsv`, which agree for all 56 credited sets):
  - `pds-hyperoval`, `pds-cyclo5`, `pds-nl8`, `pds-l16`: "$P-[0]$ (Result 2.7)" like the other `pds` rows, so each
    row carries He and Wu's step.
  - New here, where another source was first: `hcg-m1` "...; we found the set by exhaustive search, and it was public
    first in Masselot's dataset"; `hcg-paley` "the set was public first in Johnson's dataset; we found it by an orbit
    search and ..."; `hcg-blocks` "the family for c != 3 (...); the sets were public first in Johnson's dataset" (was
    "the sets; ..."); `fmx-79` "its reading as a signed difference set; we found the set by a search on multiplier
    orbits" (was "the set, ..."; FMX Table 1 has it, as the row `fmx` says); `pds-hyperoval` "the set was public first
    in Gokanakonda's preprint" (was "the set"); `rds-hyperoval` "Theorem 9.7(a) for every semiregular R; the set was
    public first in Gokanakonda's preprint" (was "..., and the set"); `pds-rook` "the set was public first in
    Masselot's dataset; we found it by exhaustive search"; `folding` adds "the sets on Z7^3 were public first in
    Johnson's dataset"; `singer-projection` "we found the sets by an orbit search under a multiplier group; they were
    public first in the series of [fmx, 4.3]" (was "the sets, ...").
  - Kept: `pds-koval`, `building-sets` (already name Johnson's dataset), the others (ours first).
  - A first edit dropped the tab before the provenance column in seven rows; restored by
    `scratch/credits2/fixtabs.py` before the commit (24 rows of 5 columns, as before).
- Kept although methods.tsv does not have them: the Johnson credits approved on 2026-12-04
  (`drafts/johnson-credits-log.md`); methods.tsv was derived from P2 at p2-baseline-6 (c4440e23), before them.

Rows where methods.tsv and P2 differ and P2 stays (for the release, not changed here):
- `lineblocks`: methods.tsv "the method of Turyn and Ma in the form of Ma and Schmidt 1995b"; P2 cites the JCTA paper
  (1995a, `ma-schmidt-jcta`, Thm 3.2) since R142 W2 (88936513), after the release's snapshot.
- `defectmult`: methods.tsv "(see Leung, Ma and Schmidt 2014)"; P2 cites Gordon and Schmidt, Result 1.3, since R138
  O3/M7 (618ec493), which found both numbers right and asked for one.

Commit 9d4b31ce.

## 2 and 4. Introduction, abstract, index; Gordon's table

- Lead paragraph: "Of the cases in the table of signed difference sets that Gordon maintains [gordon-db],
  \openAfterHeWu{} were open after the work of He and Wu. We settle \ourRows{} of them (\ourShare%): we give a set in
  \ourExists{} of them and prove that the other \ourNone{} have none. Each case is settled by a theorem that the proof
  assistant Lean 4 has checked, in the library described in Section 11." It carries the count of the former
  Theorem 1.1 (its share and its pointer to Section 11 included), and is the one full mention of the table (item 4).
- Section 1.1: "His table [gordon-db] records" -> "Gordon's table records".
- Theorem 1.1 (`thm:main`) deleted (no theorem environment); the next paragraph "Of the cases that Theorem 1.1 leaves"
  -> "Of the cases we do not settle". No other reference to `thm:main` in the paper.
- Section 1.3: "Four results show their kind" -> "Five"; new second item, after CW(195,100): Sylow divisibility
  (Theorem 4.22), parts (a) and (b) as printed in Section 4 (for p = 2 and w < t the power of 2 in s is exactly
  2^w), "No self-conjugacy is assumed; the proof extends Turyn's argument [turyn, Lemma 3] to the ramified prime p"
  (the credit of methods.tsv `sylow`: "extends Turyn 1965"). Corollary 5.7 had already left the list (b9d5dc64).
- Section 1.3, last sentence: "most were found by searches that the theory guides (Section 10.3, Appendix B.2)" ->
  "the sets come from searches and constructions (Section 9, Appendix B)".
- Abstract: not changed. It does not name Corollary 5.7 (removed in b9d5dc64), and it names the table as "Gordon's
  table of signed difference sets in abelian groups", which stands alone as the abstract must.
- `appendix.py`: the row of `thm:main` (a NOTE keyed by the label, which the script's check requires to exist) is now
  the constant `CASES_ROW`, printed first as "The settled cases (Section 1)" with the same text; the lead paragraph
  says "The first row is the count of settled cases in Section 1, and the last rows are the two searches of
  Appendix B; none of these is a numbered statement." `python appendix.py` run: 141 rows, the diff is these two places.
- Item 4 elsewhere: `sections/census.tex` l. 11 still names the table in full ("Gordon's La Jolla Signed Difference
  Set Repository [gordon-db], which we call Gordon's table") and is left to the census session (listed for the
  researcher). The other mentions outside the Introduction already say "Gordon's table"; the caption of Figure 1
  (`figures/open.tex`) says "Gordon's table [gordon-db]", kept.

Commit f27a5dfe.

## 3. End matter (`sections/ai.tex`)

- Use of AI: replaced by the section "Use of AI" of `zenodo/README.template.md`, word for word; the only change is
  "Lean 4" -> "Lean~4" (a tie, as elsewhere in the paper). "Every case here" kept; no sentence added. Gone with the
  old text: "The author takes responsibility for the content." (not in the README wording; release decision 4
  replaces 2c).
- Acknowledgement: "We thank D. M. Gordon for maintaining the table and its data, and for helpful correspondence."
  (was "I thank Daniel Gordon ... and for confirming (email, 19 November 2026) that he knew of no earlier proof that
  no CW(195,100) exists"). No other mention of the email in the printed paper (the bib entry `gordon-26` with
  "personal communication" is not cited).
- The file's comment now says where the wording comes from and that the two texts are kept in step.
- For the author: the README's "under my direction" (first person singular) now stands before the acknowledgement's
  "We thank" (the paper's "we"); kept as instructed.

Commit 7939f533.

## 5. Proposition 'levels' (`technical.tex`, Prop A.22, `prop:levels`)

- Statement and proof unchanged (as Lean has them). New paragraph after the proof (running text, so no numbering
  changes and no index row; marked "(not formalized)" as the paper does elsewhere): under gcd(n, w) = 1 all y_g are
  equal by Leung and Schmidt's Theorem A, so p(p-1)n <= (u/p)(p^2-1) holds without that condition. The argument is
  R150 F1 in three sentences: the hypothesis on t gives p^2 not dividing F(p^2 w, n) [leung-schmidt, Def. 2.6];
  Theorem A of Result A.20 with <x_0> = Z_{p^2}, H = Z_w gives D = [g_0]D_A + PX with D_A on pZ_u; t fixes pZ_u
  pointwise, so y_g = (t-1)g_0 for every g.
- Not changed: the sentence after Result A.20 ("For G = Z_{p^2 w} with p^2 not dividing F(p^2 w, n), Theorem A makes a
  translate of D constant ...") and the index row (`General.exists_level`, `General.mul_le_of_levels`, ...), which
  still describes the formalized, conditional form.

Commit adeb1f59.

## 6. Open problem 3 (`problems.tex`, `prob:ma`)

- One sentence at the end of the item: "Computations on all our stored sets and on small groups find no
  counterexample; the question is open for groups whose Sylow p-subgroup has two cyclic factors of order p^2 or
  more." No theorem claimed; the proof sketch of `scratch/prob-ma/notes.md` is not mentioned (unreviewed). The facts:
  469 (object, prime) pairs with the hypothesis among the stored sets, all decompose; exhaustive enumeration of the
  small groups listed there (some cases of order 48 capped, all classes found decompose).

Commit 6c6bc75c.

## Build and changed pages

- Built 2026-12-05 17:05 with `latexmk` in this folder (no other latexmk, lualatex or generator was running; checked
  with Get-Process). No errors; no undefined references or citations (none before either); bibtex: the old warning on
  panasenko-shalaginov only. 125 pages, as before. The only label that changed is `thm:main` (gone); every other
  statement keeps its number.
- `build/P2-credits2-changed-pages.pdf` (20 pages; pdfpages with pdflatex, `build/credits2-changed.tex`, from a copy
  `build/credits2-main.pdf`): pages 3-6 (Introduction), 13 (after Thm 3.4), 17 (after Thm 4.8), 23 (after Thm 4.19),
  30 (Cor 5.7, Cor 5.9), 32 (after Thm 5.10), 38 (after Cor 7.3), 75 (open problem 3, Use of AI,
  Acknowledgements), 85-86 (after Prop A.22), 90 (after Thm A.29), 92-93 (after Thm A.32, Prop A.33), 109-111
  (Table 13), 114 (Appendix D, first row). Found by the text of each change (`scratch/credits2/changed_pages.py`).

## For the author

1. `sections/census.tex` l. 11 names the table in full a second time ("Gordon's La Jolla Signed Difference Set
   Repository [gordon-db], which we call Gordon's table"); for point 1 it would read "Gordon's table records ...".
   Left to the census session.
2. If baseline 7 moves the ten FMX sets out of our sets (agenda 3a), the rows `fmx`, `fmx-79` and
   `singer-projection` of `data/existence/credits.tsv` must go with them (`existence.py` asserts that every credited
   set is ours).
3. For a later version of the release (methods.tsv not changed here): `lineblocks` should cite Ma and Schmidt 1995a
   (P2 since R142 W2), `defectmult` may point to Gordon and Schmidt 2016 (P2 since R138); the Johnson credits of
   2026-12-04 are in P2 but not in methods.tsv (e.g. `rigid`, `block`, `partial`, `z3z3`, `dichotomy`, `ruleT`,
   `complement`'s special case).
4. Use of AI: "under my direction" (the README's first person) next to "We thank" in the acknowledgement.
