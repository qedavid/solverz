# Credits 2: the release credits and the author's text decisions in P2 (2026-12-05)

Brief: the researcher's of 2026-12-05 evening. Sources: `drafts/review-decisions.md` (the user's eight points, the
agenda of the afternoon, the release decisions), `zenodo/methods.tsv` (credit per method, `paper_label`),
`zenodo/README.template.md` (section "Use of AI"), `reviews/R150.md`, `scratch/prob-ma/notes.md`. Not touched:
`sections/census.tex`, `sections/tables.tex`, the census and number generators, `zenodo/` (another session rebases the
census). Scratch: `scratch/credits2/` (not committed).

## 1. Credits (methods.tsv against P2)

Method: for each of the 87 rows, `scratch/credits2/show.py` prints the statement at `paper_label`, its proof's end and
the paragraph after it; the text before a statement was read where the credit names a source not found after it
(`block`, `fullweight`, `contracted`, `mcfarland`, `johnsonA`). P2 already says what methods.tsv says for 82 rows.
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
