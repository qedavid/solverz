# §3 structure: demotion proposal (decision 41), 2026-11-29

A proposal only; the user decides each item. Line numbers are `sections/results.tex` after the opening paragraphs
(`intros-log.md`). Counts are those of `build/overview.tex` (Settled / Reach / Only it).

## What §3 holds

52 numbered items: 31 statements (theorem, proposition, corollary, lemma), 12 remarks, 9 examples. §3 runs pp. 7–25 of
46, the overview table about 2 of them; about 68 source lines per page.

## Constraint: a Lean-proved statement cannot become a Remark

`appendix.py` lists Lean names only for `theorem`, `lemma`, `proposition`, `corollary` (and `example`) environments
(`ENVS`). A remark drops its row from Appendix A, which changes the statement's Lean citation. Every one of the 31 statements
is Lean-proved, so the open demotions are: move to Appendix B (label, text and Lean row unchanged; only the number becomes
B.x), or change the heading to Corollary or Lemma. Remarks can move freely.

## Strong candidates: move to Appendix B

They meet the rule §3 already states for Appendix B (a hypothesis checked case by case, or a narrow family) or are lemmas
used once.

| Label | What it is | Why demote | Goes to | Referenced by | Overview table |
| --- | --- | --- | --- | --- | --- |
| `thm:planar` (+ `rem:planar`) | $d(d-1) = v-1$: the zero set is planar, and $x\mapsto 2^jx$ of order 3 excludes it | One exact family, 3 cases; a variant of parity; its proof rests on a remark proved on paper | B.1 Counting on the support | appendix.tex:33, tables.tex:20, results.tex:92 (own count), overview.py:65; `rem:planar` none | Leaves CRITERIA; it has a reach test (`Planar zero sets`), so it reappears by itself in the lower block: 3 / 12 / 3. Table length unchanged |
| `thm:pdsconverse` (+ `rem:pdsconverse`) | $k = v-1$, $\lambda\equiv v-2 \pmod 4$: the minus set is a partial difference set | A lemma used only by `cor:fullweight` and `prop:exp27` (already in B.1) | B.1, before `prop:exp27` | appendix.tex:35, preliminaries.tex:232, technical.tex:48, results.tex (inside the unit), appendix.py (CLOSER, REPLACED) | none (no row) |
| `cor:fullweight` | the parity count on $E$ for $k = v-1$, $v$ odd | One family ($k = v-1$), 6 cases, no example, no reach test | B.1, with the above | appendix.tex:36, tables.tex:21, technical.tex:50, appendix.py, overview.py:70 | Row "Full weight" (6 / — / —) leaves CRITERIA; with no reach test it vanishes unless overview.py gets rows for Appendix B (see below) |
| `thm:confinement` (+ eq. `pcount` and its paragraph) | $p(p-1)n\le(u/p)(p^2-1)$ when a translate is fixed modulo $P$ | Its hypothesis is checked case by case, by `prop:levels`, which is already in B (Field descent) | B Field descent, before `prop:levels` | appendix.tex:46, tables.tex:46, technical.tex:393, results.tex:464 (3.4 intro), 555, 557 (`rem:leungschmidt`), appendix.py:64, overview.py:91; `eq:pcount` by technical.tex:417 | Leaves CRITERIA; reach test `Confinement` puts it in the lower block by itself: 32 / 2,217 / 22 |

Saving in §3: planar about 25 lines, the full-weight unit about 43 (a 2-line pointer stays), confinement about 28:
**about 96 lines, 1.4 pages**. Appendix B grows by about as much.

## Weaker candidates: move to Appendix B

General theorems, but they settle few cases, all through a search, with no example and no reach test. Moving them needs
§3's rule for Appendix B (opening paragraph) and Appendix B's intro to say so.

| Label | What it is | Why demote | Goes to | Referenced by | Overview table |
| --- | --- | --- | --- | --- | --- |
| `thm:block` (+ `rem:defect`, the whole unit "Coset types and blocks") | at $n = p^{2a}$ one coset of $P$ carries the defect, in a fixed shape | Every criterion built on it is in B (`prop:blockB`–`prop:blockquot`, `cor:edgeblocks`, `thm:lineblocks`); 26 cases, only through them; `rem:defect` is also used by `thm:defect` (B) | B, Coset types / Arguments on the block structure | appendix.tex:53, method.tex:39, tables.tex:36, results.tex:996 (lines), technical.tex:128, 185, 446, appendix.py:69, 102, overview.py:105; `rem:defect`: results.tex (proof of block), technical.tex:178 | Row "Block structure" (26 / — / —) vanishes unless overview.py gets Appendix-B rows |
| `thm:signedam` (+ `rem:arasuma`) | signed Arasu–Ma: on $\mathbb{Z}_{pw}$, $n = p^e$, $D = \mathbb{Z}_p\otimes A+[0]\otimes X_0$ | 6 cases, closed by a search over $X_0$; a condition on $\mathbb{Z}_w$ checked per group | B Channels and joins | appendix.tex:61, method.tex:44, tables.tex:52, appendix.py:76, overview.py:119 | Row (6 / — / —) vanishes unless Appendix-B rows |
| `thm:dichotomy` | centre dichotomy on $\mathbb{Z}_p\times\mathbb{Z}_r$ | 6 cases, closed by a search or the box | B Channels and joins | appendix.tex:62, tables.tex:52, appendix.py:77, overview.py:121 | Row (6 / — / —) vanishes unless Appendix-B rows |

Saving: blocks about 44 lines, signed Arasu–Ma about 33, dichotomy about 18: **about 95 lines, 1.4 pages**. If both
channel theorems go, §3.8 keeps only Tan's theorem (cited) and pointers; it could then merge into §3.7 or stay as a short
subsection.

## Remarks that could move or shrink (optional)

| Label | What it is | Proposal | Referenced by | Saving |
| --- | --- | --- | --- | --- |
| `rem:sliceh` | the slice lemma over $\mathbb{Z}[\zeta_h]$, Butson matrices; not in Lean | move to Appendix B or the open questions | none | about 13 lines |
| `rem:leungschmidt` | Leung and Schmidt's Theorems A and B, restated | shrink to the two sentences on how inertia and confinement relate to them; the full statement to Appendix B | results.tex:525, 586, technical.tex:424 | about 20 lines |

## Heading changes only (Corollary, Lemma)

- `thm:pdsconverse` → Lemma, if it stays in §3: it is a step for `cor:fullweight`. No reference changes (`\ref` prints the
  number; tables.tex and appendix.tex write "Thm." by hand at lines 21, 35 and would need "Lemma").
- No other: `cor:ruleP`, `cor:ruleW`, `cor:macomb`, `cor:mod8` are corollaries already; `thm:tomosq` and `thm:ramified`
  need more than the statement they build on.

## Must stay numbered in §3 (24)

| Label | Why |
| --- | --- |
| `thm:parity`, `thm:complement` | headline counting criteria with examples; complement is cited by §2's carry-over remark |
| `thm:slice`, `cor:ruleP`, `cor:ruleW`, `thm:ruleR` | the main new theorem and its three rules; examples; cited by the introduction and §4 |
| `thm:sylow`, `thm:cube` | headline results with examples, named in the introduction |
| `thm:smallexp` | 654 cases; exponent 3 is the largest reach a §3 row has that no other test covers |
| `thm:unram` | 259 cases, reach 2,859; strengthens Schmidt's bound |
| `thm:inertia` | headline (every integer function); example |
| `prop:box` | 1,387 cases, the most of any §3 criterion; used by `prop:marked` |
| `cor:macomb` | the argument behind CW(195,100) (`thm:cw195`) |
| `thm:rigid` | used 11 times in Appendix B |
| `thm:halving`, `prop:divided` | 303 and 135 cases; example; used by B and §4 |
| `cor:mod8` | Lean-proved, part of the halving count, cited in tables.tex; a remark would drop its Lean row |
| `lem:pointmass` | the positivity step, used by three theorems and by §2 |
| `thm:defectmult`, `thm:ramified` | the multiplier theorems on $G-D$, a headline idea; cited by §2 and §4 |
| `prop:ruleq` | 148 cases, reach 4,279 |
| `thm:ils` | the identity behind tomography and the joins; used in §3, §4, B |
| `thm:tomosq` | example; no search |
| `thm:tan` | used by every channel criterion in §3 and B |

## Effect on the overview table (overview.py)

- `CRITERIA` lists §3's rows; the lower block ("Other criteria") is built only from reach tests in `data/reach.tsv` that no
  criterion uses. A moved criterion with a reach test (planar, confinement) moves there by itself: same length.
- A moved criterion with no reach test (full weight, block, signed Arasu–Ma, dichotomy) would vanish from the table, with
  its Settled count. Either accept that (−1 to −4 rows; their counts stay in §6, `tables.tex`) or add an `APPENDIX` tuple
  of `Criterion` rows printed in the lower block with "—" for reach; `lean_ok` then needs `technical.tex` in the text it
  searches.
- The caption "The criteria of this section" stays right for the upper block.

## Page saving in §3

| Option | Statements moved | §3 saving |
| --- | --- | --- |
| Strong only | 4 (+2 remarks) | about 1.4 pages |
| Strong + weaker | 7 (+4 remarks) | about 2.8 pages |
| Both + optional remarks | 7 (+5 remarks, one shrunk) | about 3.3 pages |

Total paper length changes little: Appendix B takes what §3 gives up, less the pointers left behind. The 2-page overview
table changes by at most four rows.

## If items move

- The new opening paragraphs name them: 3.1 (`thm:pdsconverse`), 3.4 (`thm:confinement`), 3.5 (the coset-counting unit),
  3.8 (`thm:signedam`, `thm:dichotomy`). Each needs a one-line change.
- tables.tex and appendix.tex write the kind by hand ("Thm.~\ref"); it stays right for a move, wrong only for a heading
  change.
- Appendix B's intro says its subsections follow §3's; the moved units go into the matching ones.
