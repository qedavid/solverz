# Review of the drafted Solution proposals B1–B44 (signed-difference-sets)

Refuter, 2026-11-26. Target: `scratch/solutions-draft/` (`proposals.md` Part B, `rows-*.tsv` other than `rows-Z*.tsv`,
`unplaced.tsv`, `known-upstream.tsv`, `issues.md`, `CHANGES.md`) against `instances.csv` (HEAD 3bcf1c8), the Lean library under
`lean/`, `claims/C*.md`, `reviews/R*.md` (R95, R96 for credit), `scratch/gordon-diff-0363d5b.tsv` and the local clone of Gordon's
table at e3bf810 (`scratch/data/gordon/sds.json`). Paths are relative to `problems/signed-difference-sets/`. Scripts:
`scratch/refuter/solutions-review/*.py`.

What "the statement" is here: 44 proposed `solutions.md` entries. Each says (a) a list of rows of Gordon's SDS table, Open at
e3bf810, is settled by a named Lean theorem; (b) a refuter review survived it; (c) who had the method first. I tested each part
separately; nothing below re-proves any mathematics, and nothing was built in Lean (the row theorems were read as text).

## 1. Checks by script (items 1, 2, 6)

**S1. Coverage (item 2): passes.** `check1.py`: `instances.csv` has 1,947 rows with status `none`/`exists`, non-empty `lean`
and empty `solution`. Each is in exactly one of the 44 B row files or in `unplaced.tsv`; no row is in two files; no file lists a
row that is tagged, open or without Lean. B files hold 1,913 rows, `unplaced.tsv` 34. `rows-Z34…Z50.tsv` equal the `solution`
column (969 rows).

**S2. Open at e3bf810 (item 1): passes, checked independently of `instances.csv`.** `check_e3.py` looks every one of the 1,913
keys up in the local clone of Gordon's repository at commit e3bf810 (`scratch/data/gordon/sds.json`, 70,543 keys): all 1,913 are
`Open` there.

**S3. Rows decided upstream first (item 1): passes for the row files.** `gordon-diff-0363d5b.tsv` lists 45,506 changed rows.
None of the 1,913 proposal rows is in it. The 22 changed rows that are settled, Lean-backed and untagged are all in
`unplaced.tsv` (13 nonexistence rows, N319, N320, the four known sets, N67, N73, N63320); N385 (Z44), N3867 (Z47), N2996 (Z50)
are tagged rows and out of scope. Limit: the 0363d5b side rests on the diff file alone; commit 0363d5b is not in either local
clone (both stop at e3bf810), so I could not recompute the diff.

**S4. Lean names (item 1): passes.** `check_lean.py` parses all 4,621 Lean modules (2,816 reachable from the root
`lean/SignedDifferenceSets.lean` through `import`). For each of the 1,913 rows the name in the `lean` column is declared exactly
once, in a module the root imports, and its statement is literally `¬ HasSDS G k λ` (status `none`) or `HasSDS G k λ` (status
`exists`) with G, k, λ equal to the row's key (`ZMod a × ZMod b × …` in the key's order, or `Grp [a, b, …]` with an arbitrary
`Fintype` instance, 195 rows). No mismatch. Not checked: that the modules compile and their axioms (that is Lean's job, not a
text scan).

**S5. `proposals.md` is stale against its own row files (item 6): six proposals and all totals are wrong.** The row files and
`unplaced.tsv` were rewritten at 23:26 on 2026-11-25, after `proposals.md` (23:22), `issues.md` and `CHANGES.md`. The text still
counts the 15 rows that moved to `unplaced.tsv`:

| Proposal | text says | rows file has | moved to `unplaced.tsv` |
|---|---|---|---|
| B9 | 89 (C55 44, C62 45) | 86 (C55 41, C62 45) | N51459, N51489, N51497 (all `QuotSplitRows.Part29`, C55) |
| B10 | 45 | 44 | N491 |
| B19 | 357 (C67 160, C78 197) | 350 (C67 159, C78 191) | N7156 (`OrbitFibreRows`), N32504, N32514, N32521, N32530, N32537, N32571 (`OrbitImageRows`) |
| B30 | 7 | 6 | N207 |
| B34 | 149 | 148 | N6435 (`RuleQ2Rows`) |
| B40 | 237 | 235 | N319, N320 (O109, O110) |

So: the header ("44 proposals cover 1,928 rows; 19 rows are not Solutions"), the Part B title ("1,928 rows"), the line "Row
counts: B 1,928 (B1–B39 1,642 … B40 237 …) + unplaced 19" (now 1,913 = 1,629 + 235 + 49, unplaced 34), each of the six
"Answers" cells ("0363d5b: n now No/Yes …, m Open": after the move every remaining row is Open upstream), all of Part C (its
table lists rows no longer proposed; "1,913 are still Open" is now the whole set) and B40's category counts (they sum to 237) need
rewriting. `issues.md` I16 and I18 are resolved by the move, and its last section still says "`unplaced.tsv`, 19". The other 38
proposals' counts equal their row files.

**S6. Sub-counts that do match.** `check_235.py`: commit 6bc1c23 settled 235 rows; their split over the row files is exactly the
"(n of the 235)" of B5 3, B18 10, B19 27, B20 18, B23 31, B24 7, B25 7, B27 2, B28 2, B33 4, B34 92, B35 1, B36 11, B37 3,
B38 17, and none of the 235 is among the 15 moved rows. Splits by claim inside a proposal equal the Lean modules of the rows
(B1 53 + 11, B5 10 + 21, B6 9 + 11, B7 23 + 2, B11 13 + 13, B18 99 + 18, B20 45 + 6, B21 1 + 13 + 1, B22 11 + 1, B23 41 + 55 + 36,
B25 32 + 3, B26 23 + 23, B28 32 + 16 + 4, B33 25 + 23, B38 26 + 10). `objs.py`: every row of B40 and B44 has exactly one object
in `objects/_objects.md`; B44's rounds are as stated (join 4, constructions 6, ant 1, transfer-a 1); B40's are as stated except
join, which is 16 after O109, O110 left (text: 18).

**S7. `unplaced.tsv` reasons (item 2): valid.** The 11 rows said to be in `corrections.md` are there; N14604, N31832, N63319
are the pending corrections of `state.md` (plan item P5, R7); N63320 is in `corrections.md` and is `Yes → No` upstream; the 6
sets and 13 nonexistence rows are `Open → Yes/No` in the diff file with the comments quoted. One slip in
`known-upstream.tsv`: it pairs N319 with "O110?" and N320 with "O109?"; `objects/_objects.md` has O109 = N319, O110 = N320.

## 2. Lean cells against the rows (item 1, second half)

`check_heads.py` reads, for every row theorem, which general theorem its proof calls, and checks that every theorem a proposal
names exists. All named theorems exist. The cells are incomplete or off in these places (none changes a row's status):

- **B5.** 9 of C87's 21 rows are proved by `MFG.not_hasSDS_of_mfgFixedRow` (C66's fixed-subgroup congruences under the
  partial multiplier), 12 by `not_hasSDS_of_mfgOrbitRow`. The cell and the sentence name only the orbit exhaust.
- **B7.** N6802, N10805 (`ChannelJoinRows`) are proved by `ChannelJoin.not_hasSDS_of_join1Row`, a join of the contraction list
  with the order-2 channel list. No claim file names this theorem or `ChannelJoin.lean` (grep over `claims/`); the cell lists the
  module but not the theorem, and the sentence counts both rows under "order 2 (C53; 23)". C82's two rows call
  `ChannelPowSearch.not_hasSDS_of_chanRow`, also not named; `claims/C82.md` Status still says "no rows yet".
- **B11.** 3 rows (N67177, N67178, N67180) call `not_hasSDS_of_parity243`, not named (rule Z2 by parity).
- **B20.** 37 of the 45 edge rows call `EdgeCert.not_hasSDS_sq`, the four D3 rows `not_hasSDS_of_d3_row`; neither is named.
- **B37.** Only N44565, N44566 call `not_hasSDS_of_descRow`. N44080, N44099 call `not_hasSDS_of_inertiaDescRow` (D, then
  C56's inertia rule); N43534, N52049 call `HalfCert.not_hasSDS` (C26's halving onto a halved row that another rule kills:
  N9512, a B34 row, and N11278, a B19 row). See G2.
- **Module lists.** B16: rows are in `LineBlockRows` Part00–05, not "Part00". B18: `CrossLinkRows` Part01–02. B24:
  `LineBudgetRows` Part00–01. B29: `TwoAdicJoinRows` Part01–04. B30: the 6 remaining rows are in `DichotomyRows` Part01 and
  Part03 (N207 was Part02). B41's "26 modules" is the number of imported modules; the 23 row theorems sit in 16 of them.

## 3. Refuter cells against the reviews (item 4)

Method (`cover.py`, `cover2.py`): for each proposal, which of its rows the cited reviews name, in `reviews/R<n>.md` or in a
file under `reviews/R<n>/` (by id, key or parameters); then the verdict lines and, where a review keeps a per-row table
(`R53/checked.tsv`, `R54/checked.tsv`, `R27/rowsearch0.out`), the row's entry. A review that reports counts without ids
("164 kills reproduced") cannot be matched row by row; there I compare sizes only. The Lean row theorems (S4) cover every row
in any case; this section is only about what the Refuter cell may claim.

**F1. B9: 45 of its 86 rows (C62, `OrbitLatticeRows`) have no review.** No review names any of them; `claims/C62.md`
says the orbit form's independent check "is not recorded: for the refuter". R57, the only review cited, is about the quotient
form (C55): its folder lists all 41 `QuotSplitRows` rows of B9 and its verdict covers them. `solutions.md` lists a Solution
"once the refuter SURVIVES it": that holds for 41 rows of B9, not for the 45. The draft says so itself (I10); it stays the one
proposal that cannot be approved whole. Split B9, or review C62 first.

**F2. Cells that understate what the reviews did.**
- B1: "these rows not re-run by a refuter" is false. R27 reviewed the whole A7 batch of 2026-11-06 (829 rows);
  `R27/batchids.txt` contains all 64 rows of B1 and `R27/rowsearch0.out` has each as `killed` by R27's independent search
  (e.g. `N3270 Part24 killed 9780`). Issue I13 is closed by this.
- B2: `R53/checked.tsv` has all 18 rows, the refuter's own verdict `none (no contraction)`. Issue I8 is closed for B2.
- B3: `R54/checked.tsv` has all 35 rows with verdict `EQUAL` (the refuter's exact list is empty). I8 is closed for B3.
- B7: `R53/checked.tsv` has all 25 rows as `none`, among them C82's N4503 and N4527 (`none (no channel of order 4)`) and the
  two join rows (`none (join empty)`). So C82's rows have an independent row check; what is still missing is a review of
  C82's Lean statement (I9, as the cell says).
- B31: R85's surviving kills are N12604, N12605, N12704, N12705 (D), N7302 (weave), N12632, N12633 (corrected argument); R89
  SURVIVES the joined-column argument for N12632, N12633 and N7302 and says the rest is C85. All 7 rows are covered; I11's
  question about N7302 is answered by R89.

**F3. Cells that overstate, or cite the wrong review.**
- B10: R65 reviewed the inertia descent on 14 rows; 11 of B10's 44 are among them. `R54/checked.tsv` (not cited) has 10 more
  with `EQUAL`. 23 rows have no row-level refuter check; they rest on R65's re-derivation of the rule and on Lean (and
  `claims/C56.md` notes the Lean proof takes a different route from the one R65 read).
- B16: R72 re-derived S8 and "all 50 rows"; B16 has 75 (`claims/C64.md`: 44 of S8's own, 31 more from family G1e). R72 names no
  row id, and it is the ideator round's own refuter (O4's), recorded from the main folder. R55 (not cited) re-ran 50 S8 rows on
  a second engine; its folder names 54 of the 75.
- B26: the 6 plain-halving rows N752, N3609, N18642, N18648, N18702, N23550 were reviewed in R91 (Angle 4, "all 13
  reproduced"), not in R80; their evidence text says R91. Of the 23 Klein-join rows R80 names 12 and R74 names 7 (R74's
  verdict on that angle: the kills hold but come from a translation join, FLAWED as derived from its lemmas); the other 8
  (N24764, N24766, N24784, N24786, N24814, N24816, N24839, N24841) are in neither text but are `none (join empty)` in
  `R53/checked.tsv`. The cell should read R80 (17 halving rows, 12 join rows), R91 (6), R74/R53 (join).
- B29: R83 reproduced 32 kills of this angle; B29 has 48 rows, 24 of them named in R83.
- B33: R87 names 47 of the 48 rows; N34061 is not in R87 (it is `none` in `R53/checked.tsv`).
- B12: R68 does not name N18749; the row is covered by R61 (not among R61's six UNCLEAR rows). R68 is the review of the value
  model only.
- Count-only reviews, sizes consistent, rows not matchable: B18 (R75 names 13 of C66's 99; R83 all 18 of C81), B19 (R73, R81
  name 12 of 350; R73's three capped rows N22027, N52661, N52664 are not in B19 and are still `open`), B23 (R77 names 5 of
  132), B25 (R78 names 25 of 35), B28 (R82 checks rule T by its 16 dead triples, no row ids; R84 names all 16 of C83, R86 all 4
  of C86), B30 (R84 names 2 of 6), B34 (R88 names 24 of 148), B35 (R89 names 1 of 10).

**F4. Cells that are right as written.** B4 (R52 names N60164), B5 (C50's 10 rows are all among R59's 20 decided end to
end; R86 names all 21 of C87), B6 (all 20 `EQUAL` in `R54/checked.tsv`), B8, B11 (R64 13 + R62 17 name all 26; R62's two
UNCLEAR rows are not in B11), B13, B14, B15, B17 (angles A, B only, as said), B20 (R76 names all 51, N15236 inside a range),
B21, B22, B24, B27, B32, B36, B37 (R90 names all 6 and SURVIVES D with the C56 and C26 reruns; its FLAWED part is rule R),
B38, B39, B41, B42, B43, and the sets B40, B44 (R53 and R54 hold the 16 join and 13 ant sets of B40 and 5 of B44's; N27085 is
`exists` on the join side but the refuter's own join timed out there; Lean has the set).

**F5. C63 is still `proved` (B15).** `claims/C63.md` Status: "proved (2026-11-20: built `--wfail`, axioms standard per
the agent's check)", while its rows are settled and `MaTowerRows.Part01` is imported by the root (S4). A Solution needs a
verified claim; the status line has to be settled first (I2, unchanged).

## 4. Solution sentences and Origins against the claims and R95/R96 (items 3, 5)

I compared each Origin cell with the verdict and credit line of `reviews/R96/summary.md` (table 1) and of R95 ("Verdicts
per item"), and each Solution sentence with the claim's statement and with what the rows' proofs call (section 2).

**G1. The Origins follow R95/R96.** For every claim behind B1–B42 the Origin gives R96's or R95's verdict and names the
sources of that line; I found no "ours" on a part R95/R96 assigned to a source, and no source that is not in R95, R96 or the
claim. Details taken from the long reports check out where I looked: "first written proof … stated without proof in Miller"
(B35) is R95 Finding 1; the FMX five, O504 and family S (B40) are R96 §4; the C68 D1/D2/D3 split (B20) is R95 Finding 4.
Not traced to a review: B1's "the search is Gordon 2023 §5 (after AGZ Algorithm 1)"; I opened both (library texts L1, L14):
Gordon 2023 §5 does build the orbit array "as in Algorithm 1 of [AGZ]", so the line is accurate.

**G2. B37: the sentence and the Origin describe 2 of its 6 rows.** "Descent D, McFarland's sub-difference-set descent" is
the proof of N44565, N44566 only. N44080, N44099 are D followed by C56's inertia rule (R96 n03: Leung–Schmidt 2005 Thm B);
N43534, N52049 are C26's halving (R96 s2: Arasu 1998 Thm 4(ii), Schmidt–Smith 2013 Lemma 6.2) applied to a halved row whose
nonexistence is another pending proposal's (N9512 in B34, N11278 in B19). The Origin credits none of this, and B37 cannot be
approved before B19 and B34 without saying so.

**G3. B5: 9 of C87's 21 rows use C66's fixed-subgroup congruences**, not the orbit exhaust the sentence names; the Origin
should carry C66's credit for them (R96 n03/n05: Jennings 2007 Thm 9; Arasu 1989, Gordon 2020).

**G4. B20: the k = v − 1 part.** (a) R96 n08 found Hollon–Rangaswamy–Setlur 2019 Thm 4 earlier than He–Chen–Ge Lemma 3.1
for the PDS (λ − μ = −1) → SDS direction (`R96/n08.md`; `summary.md` §5 item 3); B20 credits only He–Chen–Ge. (b) The
sentence presents all six `FullWeightRows` rows as settled by "the minus set as a PDS (He–Chen–Ge's equivalence)"; by R95
Finding 4 the two D2 rows N1333, N24529 follow from Arasu–Jungnickel–Ma–Pott 1994 with that equivalence (SDS form of known),
and for the four D3 rows N15235–N15237, N15239 the verdict is "UNCLEAR, likely KNOWN: read AJMP before claiming them as
new". The Origin says this; the sentence does not name AJMP, against the draft's own rule (CHANGES item 3). Until AJMP is
read these six rows are the least safe in Part B after C62's; they could be held back without touching the 45 edge rows.

**G5. B43's Origin overstates** ("the residue rule and its search: not found in print: ours"); see section 5.

**G6. B40.** Beyond the stale counts (S5): R96 z1's caveat on O120–O125, (64, 22, 6) on C₂⁴×C₄, C₂³×C₈, C₂²×C₁₆, C₂×C₄×C₈,
C₄³, C₄×C₁₆ ("open: whether regular Latin-square-type (64, 21, 8, 6) PDS exist there, which would make them database lags"
through the PDS lemma C11 / He–Wu Thm 5.3) is in neither the Origin nor `issues.md` I14. A small check of my own: three
pairwise trivially meeting subgroups of order 8 force G ≅ A × A, and none of the six groups is of that form (the two that
are, N672 and N678, are Z14), so the PCP construction that gives N669 does not give these six. Other Latin-square-type
constructions in 2-groups I did not check. The rest of the Origin matches R96 §4: O449, O454, O506, O517, O524 (FMX) are B40
rows, O272, O282, O293, O294, O297–O300 and the S6 blocks are Z50 rows, O504 and O505/O513 are B40 rows.

**G7. "Ours" that rests on a named unread source** (disclosed in the Origins and in I14, so no error, but each is
provisional): B23 (C69, C71, C73; 132 rows: Lander 1983 ch. 4, Arasu–Xiang 1995, Arasu–Ma 1998; Lander's book is in the
project library as text and could be read before approval), B38 (C96; 26 rows: Arasu 1986 / Lander's table for (81, 16, 3)),
B27 (C75; 8 rows: Mann–McFarland 1973, McFarland 1989).

**G8. Claim files that do not carry the corrected credit** (the proposals are right; the claims they cite are not, so
"Origin as in the claim" fails on the claim side). R96 appended a corrected line only where it marked "W". Still saying "Not
found in print" against an R96 verdict of PARTLY KNOWN or SDS FORM OF KNOWN: `claims/C62.md`, `C70.md`, `C75.md`, `C81.md`,
`C91.md`, `C93.md`, `C94.md`, `C98.md`. Still pre-R95/R96 in other ways: `C60.md` ("O2 and ours"), `C57.md` ("credit
unclear"), `C68.md` ("to check"), `C97.md` ("Mann 1952 (not read)"), `C99.md`–`C101.md` ("credit check pending"; R96 n08 did
OddFibre and SpikeRule). `claims/C34.md` line 32, the corrected line, is garbled ("batch W is Ma's lemma (…").

**G9. Sentences otherwise.** Every sentence whose rule R95/R96 call KNOWN or the SDS form of known names the original
(B1–B7, B10, B12–B15, B17–B19, B21, B22, B25, B26, B28, B32, B35, B37, B38), apart from G2–G5. The sentences of the
PARTLY KNOWN proposals B24 (C70), B27 (C75), B36 (C93) name no source; their Origins do.

## 5. C101 (B43), credit: PARTLY KNOWN (item 7)

**The statement** (`claims/C101.md`; `lean/SignedDifferenceSets/FibreResidue.lean`, `dvd_contract_sub`, `false_of_varCheck`;
`FibreResidueSearch.lean`). Let D be an SDS fixed by x ↦ t·x, φ : G → H onto with cyclic kernel ι(Z_q), such that every
fibre has a t-fixed point u and t moves the rest of the kernel in cycles of one length f. Then (S2) each fibre sum is
≡ D(u) (mod f), so it lies in {−1, 0, 1} + fℤ. With Σ_h A_h = ±s and Σ_h A_h² = k + λ(q − 1), a variance inequality (S3) or a
search over fibre sums restricted to those residues finds nothing. The fixed translate comes from C65 ("defect multiplier").

**What is in print (sources opened as text in the project library, main folder `scratch/library/text/`).**
- The fibre structure and S2. D. M. Gordon, *On difference sets with small λ*, J. Algebraic Combin. 55 (2022) 109–115,
  arXiv:2007.07292 (library L708), Lemma 1: for G = Z_p × H, gcd(p, |H|) = 1, m a multiplier and m^s ≡ 1 (mod exp H), "the
  orbits of G under ⟨m^s⟩ are of the form (O, h), for fixed h ∈ H. There are exactly |H| orbits (0, h) of size 1, and the
  remaining orbits all have the same size o = ord_p(m^s)"; a fixed difference set is a union of them (Theorem 2 counts a
  orbits of size o and b of size 1). This is C101's hypothesis and, read per fibre, its congruence: each fibre holds one
  fixed point and o-cycles. Gordon presents it as a generalization of Arasu's argument for (352, 27, 2) (Arasu 1989; not
  opened). He uses global counts and differences of the 1-orbits, not the per-fibre residue.
- The signed form. Arasu–Gordon–Zhang, *New nonexistence results on circulant weighing matrices*, arXiv:1908.08447 (L14),
  §2: an orbit table over two quotients whose row and column sums are "the sum of the orders of the orbits in that line in P
  minus the sums of the orders in N", and "the intersection numbers of Lemma 2.5 are r_i/|D_i| and c_j/|M|" (λ = 0). Gordon,
  *Signed difference sets*, arXiv:2212.10630 (L1), §5: the same array for SDS ("the columns are orbits of the multiplier
  group in H, the rows are orbits of the multiplier group in G/H"), with Lemma 5.2 giving Σ b_h = s and Σ b_h² = k + λ(d − 1).
  A fibre sum that is a signed sum of orbit sizes is S2; the two moment equations are the ones S3 uses.
- The orbit-union idea itself: Baumert, *Cyclic Difference Sets* (1971), "blocks fixed by the multiplier", whose sizes
  divide the order of t; Lander, *Symmetric Designs* (1983), tables of orbit sizes with "no way of forming a union of orbits
  having cardinality k".
- The fixed translate: C65's first half, the Second Multiplier Theorem's positivity argument on G − D (R96 s6: SDS form of
  known).

**Not found.** The residues stated as a congruence per fibre and combined with the two moments into a search-free
variance test (S3), or a residue-constrained search of the fibre sums under a partial ("defect") multiplier. Searches
(web, 2026-11-26) that found nothing for this: "difference set fixed by multiplier intersection numbers with cosets
congruent modulo orbit length fixed points"; "intersection numbers multiplier orbits congruent modulo orbit size fixed
point each coset … weighing matrix variance bound nonexistence". Not opened: Arasu 1989 (Arch. Math. 53, paywalled),
Jennings 2007 (arXiv:0704.2203; the PDF did not parse, so its Thm 9, which R96 cites for C66, is not confirmed by me).

**Verdict: PARTLY KNOWN.** S2 is the SDS reading of Gordon 2020 Lemma 1 (after Arasu 1989) and of the orbit tables of
AGZ 2021 §2 and Gordon 2023 §5; the moments are Gordon 2023 Lemma 5.2; the fixed translate is C65's. Ours: the per-fibre
residue as a filter with the variance test S3, the residue-constrained search, the Lean, the three rows. Suggested Origin:
"Fibre structure and residues: multiplier-orbit counting on Z_p × H (Gordon 2020 Lemma 1, after Arasu 1989; signed orbit
tables AGZ 2021 §2, Gordon 2023 §5 with Lemma 5.2); fixed translate as C65. Ours: the variance test, the residue-constrained
search, the Lean, the rows." This is the same credit R96 gave C66 and C91's Q1, which use the same counting.

## 6. Per proposal

"Rows" = S1–S4 pass for every row of its file (settled, untagged, Open at e3bf810, not in the upstream diff, Lean theorem
states the row and is imported). That holds for all 44, so the last column lists only what is wrong.

| | Rows file | Verdict | Problem |
|---|---|---|---|
| B1 | A7-C10-C16, 64 | fix cell | Refuter cell wrong in the cautious direction: R27 re-ran all 64 (F2) |
| B2 | JoinCoset-C10, 18 | OK | R53 has all 18 in its table (F2); drop "to confirm (I8)" |
| B3 | A4-C10-C16, 35 | OK | R54 has all 35 in its table (F2); I8 closed |
| B4 | C47, 1 | OK | |
| B5 | C50-C87, 31 | fix text | 9 rows use the C66 congruences, theorem `not_hasSDS_of_mfgFixedRow`: sentence, Lean cell, Origin (section 2, G3) |
| B6 | C51-C52, 20 | OK | |
| B7 | C53-C82, 25 | fix text | join rows N6802, N10805 rest on `not_hasSDS_of_join1Row`, in no claim; C82 has row checks (R53) but no review of its statement (section 2, F2) |
| B8 | C54, 6 | OK | |
| B9 | C55-C62, 86 | **not approvable whole** | count stale (89; C55 is 41, not 44); the 45 rows of C62 have no review (S5, F1) |
| B10 | C56, 44 | fix text | count stale (45); R65 covers 11 of 44 rows, R54 10 more (S5, F3) |
| B11 | C57-C61, 26 | OK | Lean cell omits `not_hasSDS_of_parity243` |
| B12 | C58, 1 | OK | the row is covered by R61; R68 is the model only (F3) |
| B13 | C59, 14 | OK | |
| B14 | C60, 3 | OK | |
| B15 | C63, 2 | hold | claim status `proved`, not `verified` (F5) |
| B16 | C64, 75 | fix text | R72 covers S8 and 50 rows, by the ideator round refuter; add R55; modules Part00–05 (F3, section 2) |
| B17 | C65, 11 | OK | |
| B18 | C66-C81, 117 | OK | `CrossLinkRows` Part01–02 |
| B19 | C67-C78, 350 | fix text | count stale (357; C67 159, C78 191) (S5) |
| B20 | C68, 51 | fix text; 6 rows doubtful | add Hollon–Rangaswamy–Setlur 2019; name AJMP 1994 in the sentence; the four D3 rows UNCLEAR, the two D2 rows SDS form of known (G4) |
| B21 | Ext-C34-C36-C38, 15 | OK | |
| B22 | Ext-C41-C43, 12 | OK | |
| B23 | C69-C71-C73, 132 | OK, provisional | "ours" with Lander ch. 4 unread though available (G7) |
| B24 | C70, 14 | OK | `LineBudgetRows` Part00–01 |
| B25 | C72-C76, 35 | OK | |
| B26 | C74, 46 | fix cell | 6 rows belong to R91, 8 join rows only in the R53 table, join angle FLAWED-as-derived in R74 (F3) |
| B27 | C75, 8 | OK, provisional | Mann–McFarland 1973 / McFarland 1989 unread (G7) |
| B28 | C79-C83-C86, 52 | OK | |
| B29 | C80, 48 | fix cell | R83 reproduced 32 kills, 24 of the 48 rows named; modules Part01–04 (F3) |
| B30 | C84, 6 | fix text | count stale (7); modules Part01, 03 (S5) |
| B31 | C85, 7 | OK | R89 also covers N7302; I11 closed (F2) |
| B32 | C88, 6 | OK | |
| B33 | C89-C90, 48 | OK | N34061 not in R87 (it is in the R53 table) |
| B34 | C91, 148 | fix text | count stale (149) (S5) |
| B35 | C92, 10 | OK | |
| B36 | C93, 13 | OK | |
| B37 | C94, 6 | fix text | sentence and Origin fit 2 of 6 rows; depends on B19 and B34 rows (G2) |
| B38 | C96-C97, 36 | OK, provisional | C96: Arasu 1986 / Lander table unchecked (G7) |
| B39 | C98, 7 | OK | |
| B40 | Sets, 235 | fix text | count stale (237; join 16, not 18); "Answers" cell and I16 obsolete; add the O120–O125 caveat (S5, G6) |
| B41 | C99, 23 | OK | |
| B42 | C100, 11 | OK | |
| B43 | C101, 3 | fix Origin | residue rule is PARTLY KNOWN (section 5) |
| B44 | Sets-2026-11-25, 12 | OK | R54 also holds the ant set |

## 7. Corrections

1. `proposals.md`: rewrite the counts of B9 (86 = 41 + 45), B10 (44), B19 (350 = 159 + 191), B30 (6), B34 (148), B40
   (235; join 16); the header, the Part B title and the "Row counts" line (1,913 proposed = 1,629 + 235 + 49; 34 unplaced);
   the six "Answers" cells (all remaining rows are Open in 0363d5b); Part C (now: no proposed row changed upstream; the 15
   changed rows are in `unplaced.tsv`).
2. `issues.md`: I16 and I18 are resolved (rows moved); "Not Solutions (`unplaced.tsv`, 19)" is 34; I8 closed (tables of
   R53, R54), I11 closed (R89), I13 closed (R27 re-ran the 64 rows); I9 narrowed (rows checked by R53; statement unreviewed).
3. `known-upstream.tsv`: N319 is O109, N320 is O110 (swapped, with question marks).
4. B9: split off the 45 rows of C62 until a review of the orbit form exists, or run that review first.
5. B15: settle the status of C63 (`proved` vs rows settled) before approval.
6. B1 Refuter: "SURVIVES (R27: all 64 rows are in its 829-row batch and were killed by its independent search)".
7. B26 Refuter: R80 (17 halving rows, 12 join rows), R91 Angle 4 (N752, N3609, N18642, N18648, N18702, N23550), R74 angle C
   (kills hold; FLAWED as derived) and the R53 table for the join rows.
8. B10, B16, B29 Refuter: say how many rows the review covered (11 of 44, plus 10 in R54; 50 of 75, plus R55; 32 kills, 24
   of 48 named).
9. B5: add "and the fixed-subgroup congruences of C66 (9)" to the sentence, `not_hasSDS_of_mfgFixedRow` to the Lean cell,
   the credit of C66 to the Origin.
10. B7: name `ChannelJoin.not_hasSDS_of_join1Row` and `ChannelPowSearch.not_hasSDS_of_chanRow`; record the join rule in a
    claim (`claims/C53.md` or its own); fix the Status of `claims/C82.md` ("no rows yet").
11. B37: sentence "descent D (2 rows), D then the inertia rule of C56 (2), the halving of C26 onto N9512 and N11278 (2)";
    Origin plus Leung–Schmidt 2005 Thm B and Arasu 1998 Thm 4(ii) / Schmidt–Smith 2013 Lemma 6.2; note the dependence on
    B19 and B34.
12. B20: add Hollon–Rangaswamy–Setlur 2019 Thm 4; name AJMP 1994 in the sentence; decide whether the six `FullWeightRows`
    rows wait for AJMP.
13. B43: Origin as in section 5.
14. B40: add the caveat of R96 z1 on O120–O125 to the Origin or to I14.
15. Lean cells: module lists of B16, B18, B24, B29, B30; missing theorem names in B11, B20.
16. Claim files (not part of the draft, but the draft cites them): append the R95/R96 credit to C57, C60, C62, C68, C70,
    C75, C81, C91, C93, C94, C97, C98, C99–C101; repair `claims/C34.md` line 32.

## 8. Literature

Opened (text in the project library, main folder `scratch/library/text/`): Gordon 2020 (L708), Arasu–Gordon–Zhang 2021
(L14), Gordon 2023 (L1), Baumert 1971 and Lander 1983 (books; the passages quoted in section 5 only). Web searches of
2026-11-26 as listed in section 5; they returned these same papers and nothing for the variance test. Not opened: Arasu
1989, Jennings 2007 (PDF unreadable through the fetch tool), AJMP 1994. I did not re-run the credit checks of R95/R96;
section 4 compares the draft with their recorded verdicts.

## 9. What was not checked

No Lean build and no `#print axioms`; no re-run of any row computation; the 0363d5b side of the upstream comparison rests
on `scratch/gordon-diff-0363d5b.tsv` (commit 0363d5b is not in the local clones); reviews that give counts without row ids
(F3, last item) were compared by size only; credit beyond C101 is taken from R95/R96 as recorded.

## Verdict: FLAWED

The rows are sound as a list: all 1,913 are settled, untagged, Open at e3bf810, untouched by the upstream diff, and each
names an imported Lean theorem that states exactly its row; every untagged settled row is placed once. The text of the draft
is not ready to approve as it stands: `proposals.md` describes 1,928 rows while its row files hold 1,913 (six proposals,
all totals, Part C); B9 includes 45 rows no refuter has reviewed; B15 rests on a claim still marked `proved`; the Refuter
cells of B1, B10, B16, B26, B29 and the sentences or Origins of B5, B7, B20, B37, B43 say something other than what the
reviews, the row proofs or the literature show. Nothing found makes the status of any row wrong.
