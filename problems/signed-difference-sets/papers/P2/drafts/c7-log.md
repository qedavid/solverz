# C7 log: the new §8 (Constructions), 2026-11-30

Agent's progress notes; the researcher commits. Scripts and the files before the step: `build/c7/` (git-ignored;
`before/`, `edit*.py`, `fix*.py`, `refresh_data.py`, `first_public.py`, `a8/`).

## Read
frame.md (all), c5-, c6-log (c1–c4 by their pattern only), credit-fix-log, drafts/constructions.tex, the patch,
constructions-notes.md, drafts-lean.md (§1), the old sections/constructions.tex, method.tex, R111 (target 3), R117 (all),
R115 and R113 (verdicts, credit lines), R119 (`priority-by-row.tsv`), solutions.md Z110, scratch/twins/notes.md (first
120 lines), claims/C12.md. Lean: `Transfer/Basic.lean` (all), `Transfer/Bound.lean` (statement and doc), `Doubling/General.lean`
(the four statements), `Doubling/N448.lean`, `SkewPds.lean` (statements), `Tests/SkewPdsO64.lean` (doc, names),
`Answer/N49.lean`. All are imported in the root.

## Outline (pp. 34–42 of build/c7/main.pdf, 71 pages; statements 8.1–8.11)
- Opening: the existence side; a construction = a general Lean theorem; what is published (Result pds) and what is ours.
- 8.1 The transfer theorem (`sec:transfer`): idea, cross-constant, `thm:transfer` with proof, `cor:transferbound` with
  proof, credit paragraph (R117), uses (R111), `ex:twins` (Z110).
- 8.2 Partial and relative difference sets (`sec:pdsrds`): `ex:pds`, `rem:nl`, RDS definitions, `thm:rdsminus`,
  `thm:rdscomb`, their paragraphs.
- 8.3 Doubling (`sec:doubling`): idea, `thm:doubling` with proof, credit.
- 8.4 A skew Hadamard difference set minus a partial difference set (`sec:skewpds`): `prop:skewpds` with proof,
  `ex:skewpds`.
- 8.5 The sets found (`sec:setsfound`): methods (text, `tab:methods`), credits (text, `tab:credits`), priority, one
  sentence on Gordon's update, the parameters, `ex:n49`, the structure of our sets (computed).
- Appendix C (`sections/data.tex`, `app:data`, pp. 66–71): C.1 Searches (from method.tex), C.2 the triples table.

## Statements: created or text changed
| Label | Lean | Change |
|---|---|---|
| `thm:transfer` (new) | `Transfer.card_sq_mul_sum` (a), `Transfer.isSDS_comp_symm` (b), `Transfer.hasSDS_of_quotientEquiv` (c)(i), `Transfer.hasSDS_of_flat` (c)(ii) | R111 §3e's three parts. φ is printed as a map N → H (Lean: G → H, used on N only); "h ∈ H ∖ φ(N)" is Lean's "φ m ≠ h for all m ∈ N". In (c)(i) H/N′ ≅ G/N is a group isomorphism (Lean `≃+`). Proof sketch written from the Lean proof. |
| `cor:transferbound` (new) | `Transfer.sub_le_card_sq` | Corollary: SDS cross-constant over N ≠ 0 ⇒ n ≤ \|N\|². Lean has no n > 0 hypothesis; nor does the print. The printed proof is the character proof of R111 §3b ("Lean proves the bound without characters"). |
| `ex:twins` (new) | `Answer.N14602.hasSDS`, `N14600`, `N14599`, `N14598` | Z110. The pieces, their sums 36, 36, 27, cross-constancy and the link to (c)(ii) are labelled computed; Lean checks each set directly. |
| `ex:pds` | `IsPDS.isSDS_minusZero` | draft text; "Theorem pds" → "Result pds"; "(Lean checks each set directly, and the partial difference sets are those of the cited sources)" added (drafts-lean). |
| `rem:nl` (new Remark, "proved in [polhill09]") | step: Result pds; members `Answer.N735.hasSDS`, `Answer.N17201.hasSDS`, `O33.hasSDS` | the NL family; not in Lean as a family, said so. |
| `thm:rdsminus`, `thm:rdscomb` | unchanged (C18, C30) | statements and proofs verbatim (draft wording: \|R\| = q, \|G\| = n(q+1); the old file had the 4-parameter form). Text after them reworded per drafts-lean: "give sets with the parameters of" Gordon's sporadic sets ("we did not compare the sets"), of He–Wu's (125,28,3); "forces n = 4(λ+1)". |
| `thm:doubling` (new; was `rem:doubling` in the draft) | `isSDS_double` (1), `isSDS_double_quot` (1 with H = G/⟨u⟩), `isSDS_double_prod` (2), `hasSDS_prod_iff` (3); instance `Doubling.N448.hasSDS` | k′ ≥ 0, λ′, k″ integers with 4k′ = k+λ, 2λ′ = λ, 4k″ = k−λ as hypotheses; ρ any surjection with kernel {0,u}; the support condition as "at most one of Z(g), Z(g+u), T(g), T(g+u) nonzero" (Lean's six disjunctions); the T condition in coefficient form; parts 2, 3 need k″ ≥ 0 (Lean ℕ); part 3's hypothesis is Lean's 2^i x = −x, i ≥ 1. |
| `prop:skewpds` (new; was `rem:skewpds`, proved on paper) | `isSDS_skewMinus`, `skewMinus_params`, `hasSDS_skewMinus` | parameters as Lean has them: (v, \|Q\|, λ_Q + μ_B − \|B\|); then \|Q\| = (v−1)/2, and for v > 1 and integers r, s with r+s = −1, rs = μ_B − \|B\|: 4n = v + (r−s)². The draft's "n = (v + (r−s)²)/4 for the eigenvalues r, s" is this. Proof rewritten in the group ring (the module doc's). |
| `ex:skewpds` (new) | `Tests.SkewPdsO64.isSkewHadamard_q`, `isPDS_b`, `skewMinus_eq`, `isSDS_sds`, `params` | the (243,121,40) set on Z₃⁵; "that they are Paley's and Berlekamp–van Lint–Seidel's sets is computed". |
| `ex:n49` (new number; was a subsection) | `Answer.N49.isSDS`, `Answer.N49.hasSDS` | draft text; the cyclotomic description labelled computed. |
| §6, `descent.tex` | — | the two `\ifdefined` guards and their TODO lines removed: the non-multiplier counts with `tab:nonmult` (Table 5, p. 25) and the Johnsen counts 60 / 60 / 49 / 10 now print. No other change there. |
`appendix.py`: CLOSER has the seven new labels; a statement without a `% C<n>` claim is now listed when it is in CLOSER;
`constructions` moved after `lines` in SECTIONS. 98 statements (91 + 7). `data/scope.tsv` not extended.

## Credits as printed
- Transfer: heading "signed form of Davis and Jedwab's building sets; cf. Dillon, Hagita and Schmidt [Thms 4.5, 4.6]";
  R117's comparison sentence; "(b), (c)(i) and the Corollary are ours"; [HS01, Lemma 4.2] cited as cf. at the one-piece
  step. Added, because true (R111, R117): "We did not open these two papers [Davis–Jedwab, Dillon] and state their
  content from secondary sources." The user may want this out of the paper and the papers read instead.
- Uses: "carries a stored set to 330 other cases, all of which have a set, and reaches no open case (computed; not
  checked in Lean)"; "the theorem reaches 116 of [the transfer class]". 330 and 116 are constants of `existence.py`
  (`TRANSFER_REACH`, `TRANSFER_EXPLAINS`, source R111 §3c): the scan data is in scratch only, so they are not recomputed.
- Z110: ours, building sets "in the sense of Davis and Jedwab", ovoid partition [ebert85]; "sets for the four cases were
  posted before ours in Johnson's dataset" (R119: all four rows; solutions.md Z110).
- NL: Calderbank–Kantor (m = 3, 4), Polhill 2009 Thm 5.2, Cor 6.1, p. 276 (m ≥ 5), Dissett, Kohnert (earlier computer
  finds), "see also" Polhill 2008, Jedwab–Li; "only this reading is ours".
- Doubling: draft's credit; added "we quote the first from the second, not having opened it" (notes: ALMNR 2006 not
  opened).
- Skew minus PDS: "We found the identity nowhere in print" (draft).

## The triples check
The draft: "For \exTriplesNew{} [156] triples no set on any group was known before ours". Checked per set against
ProofXiv A and Johnson with `data/existence/first_public.tsv` (new; `build/c7/first_public.py`: a set is ours-first if
its row is `exists` in our last public push b6867622 (2026-11-19); else A-first for the 10 rows of credit-fix-log; else
Johnson-first if his dataset has a set; else ours): 71 ours, 10 A, 400 Johnson (agrees with the draft's hard-coded 10 and
400, now macros). Per triple, of the 156 without a set on another group in the table: 40 have a set of ours with no
earlier public record; for 116 a set was posted before ours was public: (48,32,16) in A, 115 in Johnson's dataset.
Printed: "For the other 156 the table of cases has no set on any group other than ours. For 40 of these we know no
public set before ours; for 116 a set was posted before ours was public, for (48,32,16) in [A] and for 115 in Johnson's
dataset." Macros `\exTriplesFirstOurs`, `\exTriplesFirstElsewhere`, `\exTriplesFirstAList`, `\exTriplesFirstJohnson`,
`\exFirstOurs`, `\exFirstA`, `\exFirstJohnson`. Not checked: Gordon's update (12 Nov) per triple (the old "Gordon's
update has 9 of them independently" is kept for §9 in `drafts/constructions-gordon-for-s9.tex`); 5 of the 71 "ours"
rows (N16295, N19854, N23628, N36168, N44181) are in no public record yet, ours included.
The triples are 162, not 163 (N2996 is Gordon's since baseline-3).

## The existence generator
- `existence.py` (the patch's hunk, edited by `build/c7/edit_existence.py`, `edit5.py`, `fix2.py`); in `latexmkrc`
  after `numbers.py`; `\input{build/existence}` in `main.tex`. The patch's other hunks were not applied (stale).
- Data refreshed for p2-baseline-4 (481 sets): `triples.tsv` regenerated with A8's `triples.py` on the baseline
  `instances.csv` (one row changes: (243,121,40) now on five groups); `structure.tsv` + O525–O528 (A8's `structure.py`:
  signed, 110 plus / 11 minus, trivial multiplier group, −1 not a multiplier); `methods.tsv` + 4 rows (new class "signed
  building set of index 3"); `prime_detail.tsv` unchanged (n = 81: no prime of n coprime to v); `credits.tsv` + 1 row and
  its references retargeted (`\citeM` → `\cite`, rem:skewpds → prop:skewpds, rem:doubling → thm:doubling, "Theorem
  pds(1)" → "Result pds"). A8's scripts were run from copies in `build/c7/a8/` (scratch not written).
- All assertions pass; new ones: the number of sets equals `\ourExists` of `build/numbers.tex`; λ > 0 for all triples;
  `first_public.tsv` covers exactly our sets. Counts: 60 / 60 / 49 / 10, 12 non-multiplier sets, stored 479, trivial
  multiplier group 352, no feature 323, credited 52 sets in 20 rows.
- Deterministic: rows sorted by (v, k, λ, group); the outputs are byte-identical under PYTHONHASHSEED 1, 7, 99.
- Changes to the patch's script: doubling in the group "Constructions (general theorems in Lean)"; the row
  "Signed building sets of index 3"; reference words (Result, Theorems, Example); ragged cells in `tab:credits`.

## Moved
- `sections/method.tex`, subsection "Searches" (text, `tab:tests`, the sentence on how sets were found) → Appendix C.1
  (`sections/data.tex`), verbatim; method.tex keeps a two-line pointer. Its title still says "Searches, …" (C9).
- The triples table → Appendix C.2 (`\input{build/existence-triples}`).
- §8 is input after §7; the holding file `moved-from-s2` and `method` follow it.
- The Gordon paragraph → `drafts/constructions-gordon-for-s9.tex`; §8 has one sentence.
- `drafts/constructions.tex`: header "MERGED"; the two paragraphs that are in §6 removed.
- `sec:constructions` → `sec:family8` in introduction.tex (2), preliminaries.tex (1), `sieve.py` (so `data/sieve.tsv`
  changes in its label column, 454 rows); characters.tex, one edit: "The converse construction, doubling, is in
  Section constructions" → "… is Theorem doubling".
- `overview.py`: PLANNED empty; `constructions` in LEAN_TEXT; family 8's items: transfer cites davis-jedwab too,
  `prop:skewpds` added.
- `refs.bib`: `polhill09` (as given), `polhill08`, `jedwab-li` (R113's data; title of the first and the article number
  of the second not verified), `ebert85` (R115's data; no DOI).

## Not as frame.md says, or open
- Length: §8 is 8.5 pp with its two tables (frame: ≈ 4.5 pp); the text without the tables is about 6.5 pp.
- No reach table (as decided).
- `rem:nl` says §9's open NL question is answered; `drafts/open.tex` still poses it (C8).
- Davis–Jedwab 1997 and Dillon 1985 unread (the print says so); ALMNR 2006 unread; Ebert 1985 unread.
- "The (64,22,6) credit sentence": printed with the label "an exhaustive computer search finds no …; not checked in Lean".
- The many `Section~\ref{sec:method}` pointers for searches (§4–§7, App. B) still name §9 (method.tex), which now
  points on to Appendix C; retarget at C9/C10.
- App. C has only the engine text and the triples; exhaustion, contraction then lift, Baumert, orbit searches: C10.
- frame.md not edited (C7 box, list L entries for \|N\|² ≥ n and rem:skewpds, the 163).
- Table known and Figure open still print after §8 under the holding heading (C11).

## Build
`python appendix.py`: 98 statements, 12 cite General/. `python overview.py`: 27 criteria, 23 known results, 68 rows.
`latexmk -outdir=build/c7`: exit 0, 71 pages, no LaTeX warnings, no undefined references or citations; 55 box notices
(48 in the older build/main.log): none from constructions.tex or the existence tables; the new ones are in the Appendix A rows
with the long new Lean names, among them one overfull line (15 pt) in the row of `thm:transfer`. Pages 34–42 rendered (`build/c7/q-*.png`, the last
build: 38–43) and read.
