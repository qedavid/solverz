# Report s11: Section 11, The Lean formalization, and Section 12, Open problems

Outputs (2026-12-02): `sections/new/method.tex` (Section 11, `\label{sec:method}`) and `sections/new/problems.tex`
(Section 12, `\label{sec:problems}`). Frozen texts: `sections/method.tex` (1,827 words), `sections/problems.tex` (638
words). Old numbers below are those of `build/main-pre-fix.pdf` (old §10 Formalization, old §11 Open problems).

Check tool, last runs:
- `python drafts/fix/check_section.py sections/new/method.tex 11` →
  `built: build/fix-method/section.pdf, 4 pages, 1500 words, 0 overfull lines`;
  `Lean name in the text (Cv12, Ap4): 26` (expected: Section 11 is the one place where Lean names, file names and
  commands stand, Cv33, Ap4, work order). No other finding, no duplicate label.
- `python drafts/fix/check_section.py sections/new/problems.tex 12` →
  `built: build/fix-problems/section.pdf, 1 pages, 350 words, 0 overfull lines`; no finding.
- Undefined references in the logs are all labels of other files (`def:sds`, `sec:gordon-table`, `sec:open`,
  `sec:dscw`, `app:searches`, `app:lean`, `thm:turyn`, `prop:box`, `thm:halving`, `prop:join4`, `thm:contracted`,
  `rem:c7c49`; `thm:ma`, `ex:twins`, `prop:spike`, `rem:fold`, `ex:ma-noncyclic`, `tab:opentypes`) and citations
  (`lean4`, `mathlib`, `pott`, `lms10`, `gordon20`, `ma-schmidt`), all in `refs.bib`.
- Pages looked at (70 dpi, the listing also at 200 dpi): no overfull line; the statement listing (`\footnotesize`),
  the certificate listing (`\small`) and the axioms line (`\scriptsize`) fit the text width. Section 11 runs to 4 pages
  in this layout, the last one a quarter full (11.6).

Structure of Section 11: 11.1 The formal statement and the trusted base (with the run-in paragraph "Three kinds of
claim", `\label{sec:conventions}`) · 11.2 How a case is certified (`sec:method-case`; run-ins "The certificate",
"The check", "The axioms") · 11.3 The size of the formalization and errors detected by the check · 11.4 Matching
statements to table entries (`sec:method-keys`) · 11.5 Limitations · 11.6 Code and data availability
(`\label{sec:availability}`; no text refers to this label, so it can become unnumbered end matter as planned).

Structure of Section 12: one sentence, then five numbered problems (enumerate, `\emph` titles as list items, labels
`prob:twins`, `prob:lander`, `prob:ma`, `prob:twoprimes`, `prob:nomult`); "Problem 1" stays the (243,177,96) problem
that `sections/data.tex` l. 94 names.

## 1. Items

### `items-s11.md` (30)

| Item | Mark | What was done |
|---|---|---|
| `review-decisions.md:9` St9, Cv3 | applied in part | "Reproduction" is 11.6 "Code and data availability", written so that it can leave the section as unnumbered end matter (no `\ref` to it; "the tag given below" instead). Acknowledgements, Use of AI tools, the date: C11, not here. The DOI: "will be deposited when the paper is released" (kept). |
| `structure-review.md:29` St1 | applied for this section | 1,827 → 1,500 words. The Lean index is not here. |
| `structure-review.md:30` St2 | not applicable | Introduction. Its conventions paragraph can now refer to 11.1 (`sec:conventions`). |
| `structure-review.md:37` St9 | applied in part | As `review-decisions.md:9`. |
| `structure-review.md:43` St15 | applied (this section's part) | The conventions are stated once, in 11.1 ("Three kinds of claim"); the Introduction needs one sentence pointing there (part 4). |
| `structure-review.md:49` Hd1 | applied | Numbered subsections; one run-in level made with `\paragraph`; no `\subsubsection*`, no `\emph` run-ins in Section 11. Section 12 uses `\emph` titles only as the items of its list. |
| `structure-review.md:52` Hd4 | applied | "What is checked" → "The formal statement and the trusted base"; "What the check caught" → "… errors detected by the check" (merged with the size, per the work order); "How a case is certified", "Matching statements to table entries", "Limitations", "Code and data availability". |
| `structure-review.md:72` Mt9 | applied | `IsSDS`, `HasSDS` printed by `\VerbatimInput{build/method-statement.lean}` (identical to `Statement.lean` l. 25–32), the certified case (entry and both theorems of `BoxRows/Part01.lean`), the `#print axioms` output (`build/method-axioms.txt`). |
| `structure-review.md:78` Mt15 | applied in part | Size kept in macros; "We have no log of one build of the whole library from scratch" is not in the text; the NOTE for the final night is in part 3. |
| `structure-review.md:89` Ap4 | applied | Lean names stand only here (allowed); the index has the rest. |
| `structure-review.md:147` Cv12 | applied | "Lean checks / has" as subject only in this section. |
| `structure-review.md:148` Cv13 | applied | One paragraph defines the three kinds of claim (formalized; resting on programs: exhaustive searches E, computational proofs, counts over the table; non-exhaustive searches N, which prove nothing); "exhaustive" itself is defined once in Appendix B (its work order says so), to which the paragraph points. |
| `structure-review.md:151` Cv16 | applied | Pinned versions, tag, commit, trusted base, key check, DOI planned. |
| `structure-review.md:167` Cv22 | applied | Forward pointers only to Appendix B (`app:searches`, three times: definitions of the searches, the search-tree certificates, Baumert's method) and the index (`app:lean`). |
| `structure-review.md:168` Cv23 | applied | The definition of a signed difference set is not restated (Definition `def:sds`); the labels E and N are defined once (11.1); the (9,8,−1) example and the groups of order 243 appear once (Section 12). |
| `structure-review.md:177` Cv27 | applied | "test", "row", "certificate" defined at first use (11.2); search trees are "cut into parts" (not "slices"); "Lean's kernel" throughout. |
| `structure-review.md:188` Cv33 | applied in part | No experiment numbers, no criterion IDs, no claim IDs. File names stand only here (`BoxRows/Part01.lean`, `keycheck.py`, the folders of 11.6). The row number 290 appears inside the Lean listing (it is the file's text) and is explained as "the case's number in our copy of the table". `papers/P2` (the internal paper number) appears in 11.6 as a folder name; see part 5. |
| `structure-review.md:197` Cv37 | open | Section 11 is 4 pages in this layout (fix-plan budget: 3 EJC pages); the words are at the budget. Part 5, point 12 lists the next cuts. |
| `structure-review.md:207` Vo5 | applied | 11.5 Limitations collects, once, what was not done: Proposition `rem:c7c49` not formalized; no Lean certificates for the cases labelled E; Baumert's spectral method a Lean theorem only for cyclic groups; \openLeanOutside{} cases with a Lean file outside the root; the formal proofs and scripts of other sources not compiled or run. The rest is in part 3. |
| `evidence-log.md:203` B2 item 1 | applied, with one change | e-audit.tsv is named ("names the output that shows each search labelled E complete"); "the counts come from the scripts" is "the scripts behind every number of this paper (`papers/P2`)". The list "E10, E11, E20, E21 and E23 to E33" is not printed: the folder `experiments` is named instead, because experiment IDs are project identifiers (Cv33) and because E34–E38 now exist (E34 re-checks E cases, E35 Theorem A, E37 two E cases), so the decided list is already incomplete. Items 2–5 of the B2 list belong to Section 10 and Appendix B. |
| `support-audit.md:355` | not applicable | Note. `build/method-statement.lean` and `build/method-axioms.txt` exist now. |
| `support-audit.md:358` | not applicable | Table header. |
| `support-audit.md:361` | applied (kept as frozen) / open | The trust rule and the scan sentence are unchanged in substance, including "modules added since were checked as they were added", which has no named record; D2 (a fresh scan at the final tag) is for the final night (part 3, NOTE 2). |
| `support-audit.md:362` | applied | The fourth wording ("computed; not checked in Lean": counts such as Johnson counts, transfer reach, structure counts) is covered by "counts over the table" among the claims that rest on programs. |
| `support-audit.md:363` | applied | "Each criterion is proved once, for every finite abelian group" (overstated: per-group criteria exist) → "A criterion is proved once, in general." (part 5, point 3). |
| `support-audit.md:364` | applied | Worked certificate kept; every printed value is one that `method.py` asserts. Dropped for length: the values of the pair (−31,1) (S1 = −10, S2 = 12, ℓ− = −1, ℓ+ = 1, bound 9), Σa(h)² = 121, and four of the arithmetic checks (3 ∣ 3, 3 ∣ 15, 2 ∤ 9, 9 > 1, 16 ∣ 37 − 21 ≠ 0). |
| `support-audit.md:365` | applied | Sizes and build times from macros; dropped macros in part 3. |
| `support-audit.md:366` | applied | The twin prime power difference set now has its source: `\cite[Result~2.1.9]{pott}`, read in `scratch/lit-p2/pott-1995.pdf` (Result 2.1.9, book p. 45: "Let q and q + 2 be prime powers. Then the set D = {(x,y) : x, y are both non-zero squares or both non-squares or y = 0} is a twin prime power difference set with parameters (q²+2q, (q²+2q−1)/2, (q²+2q−3)/4)"; q = 9 gives (99,49,24) in GF(9) × GF(11) = Z3² × Z11, the halved group of Z3 × Z66). WP2.2's N58697 example is the (456,116,16) case already in the text (`drafts/lean-outside-inventory.md` l. 60: N58697 = SDS(456,116,16,[2,2,114])). |
| `support-audit.md:367` | open | "Errors found by reviews (not named)": the sentence left the text (length; naming reviews would print project IDs). Its text is in part 3 for Appendix B. |
| `support-audit.md:368` | applied, with a correction | Key check kept; the control sentence corrected (part 5, point 1). |

### `items-s12.md` (11)

| Item | Mark | What was done |
|---|---|---|
| `structure-review.md:40` St12 | applied | Old 1, 2, 3, 7, 8 are Problems 1–5, each a short paragraph ending in a question. Tasks 4, 5, 6, 9, 10 left: 5, 6, 9, 10 as facts in 11.5; 4 (Johnson's Theorem A) to the report (part 3). Title "Open problems" (no closing paragraph). |
| `structure-review.md:112` En10 | applied | The open question of old Remark 4.12 is Problem 3 (Section 4's sentence after Example `ex:ma-noncyclic` points to `sec:problems`). |
| `structure-review.md:168` Cv23 | applied | The (9,8,−1) set and the groups of order 243 once each; "seven groups" not repeated. |
| `structure-review.md:197` Cv37 | applied | One page, 350 words. |
| `structure-review.md:207` Vo5 | applied | "we have not tested", "which we have not compiled", "open work", "we have no proof that none exists" are gone from Section 12; the facts are in 11.5 or part 3. |
| `support-audit.md:373` | not applicable | Table header. |
| `support-audit.md:376` (item 2) | applied | WP1.15: "We know no later progress (searched 28 and 30 November 2026)" replaced by "Gordon [gordon20, §4] excludes the members with λ = 2 in cyclic groups for t ≤ 15" (read: `scratch/lander/lit/gordon2020-small-lambda.txt`, section "4. Biplanes": "in each case up to order 2^30 we have that G is cyclic, 2 is a G/H multiplier … and the order ord_{v/2}(2) is larger than k, showing that those biplanes do not exist"; order 4^t ≤ 2^30 is t ≤ 15). Widened to both p = 2 families of LMS Thm 1.3 after rechecking the statement (`scratch/lander-r/lit/lms2010-lander23.txt` l. 63–79; R94 F7). "(proved on paper)" removed; the argument now goes through the fold (Lemma `rem:fold`). See part 5, points 6–8. |
| `support-audit.md:377` (item 3) | applied | Problem 3, from the text of `s04-report.md` part 3, shortened; no Lean name. |
| `support-audit.md:378` (item 4) | applied (removed) | Theorem A is a task, and the frozen "whether they exclude any of them we have not tested" is stale: E35 ran the orbit tests on the \theoremACases{} cases (`experiments/_experiments.md`: 4 none given Theorem A, 11 cut). No macro carries E35's outcome. Text and counts in part 3. |
| `support-audit.md:379` (item 5) | applied (removed) | 4ndrxxs is a task; 11.5 says that formal proofs of other sources were not compiled. WP4.8 (compiling them in their own toolchain) will change that sentence. Counts in part 3. |
| `support-audit.md:380` (items 6–10) | applied / open | 6 → 11.5 (Proposition `rem:c7c49`); 9 → 11.5 (Baumert's method only cyclic); 10 → 11.5 (no certificates for E). WP2.12 (sets with one coefficient −1): **open**, not added: the item list has no wording and 258 has no macro (proposed wording in part 4). WP2.13 (C62 pointer): **open**, not added: it is a follow-up task (C62's long-list cases), not a mathematical question; the main session decides whether 11.5 gets a clause (part 5, point 11). |

### Work order points not in the item lists

- "Every number is a macro": done; numbers that lost their sentence for want of a macro are in part 4.
- Conventions (i) and (ii): 11.1, "Three kinds of claim" (part 5, point 2 on the wording for Results).
- "Lean proves / checks / has" as subject: only in Section 11.
- References to old `sec:family6`: the frozen problem 4 had one; it left with problem 4. Section 12 has none.

## 2. Statements

Neither frozen file has a numbered statement; `drafts/fix-map.tsv` has no rows with destination s11 or s12 (checked:
`cut -f5`). Labels of the frozen files: `sec:method`, `sec:method-case`, `sec:method-keys`, `sec:problems` are kept.
New labels: `sec:conventions` (on the run-in paragraph; resolves to 11.1), `sec:availability`, `prob:twins`,
`prob:lander`, `prob:ma`, `prob:twoprimes`, `prob:nomult`. No label dropped.

Frozen old §11 items → new:

| Old | New | Change |
|---|---|---|
| 1 (243,177,96) | Problem 1 | Question form. Dropped: "seven", "(an integer program solved with HiGHS)" (now "a search …, not exhaustive"), the Johnson credit and claims, the macros `\twinsCases`, `\twinsJohnsonClaim`, `\twinsUnionOpen` (part 3). |
| 2 Lander | Problem 2 | Part 1, `support-audit.md:376`; part 5, points 6–8. |
| 3 Ma–Schmidt | Problem 3 | Text of `s04-report.md` part 3, shortened. |
| 4 Theorem A | removed | Part 3. |
| 5 4ndrxxs | removed; 11.5 sentence | Part 3. |
| 6 `rem:c7c49` in Lean | removed; 11.5 sentence | Its count `\sevenFortyNineCases` dropped; the cases are named by description ("the cases with n = 196 in Z7 × Z49"). |
| 7 two primes | Problem 4 | `\opentype{TwoPrimes}{cases}` dropped (old sense of "open"); `\opentype{TwoPrimes}{union}` kept ("open in every source", Cv15's sense). |
| 8 no multiplier | Problem 5 | "reads D on G itself" → "works with D on G itself rather than with its contractions". |
| 9 spectral decision | removed; 11.5 sentence | Named "Baumert's spectral method (Appendix B)", the name `data.tex` uses. |
| 10 smaller certificates | removed; 11.5 sentence | "The cases labelled E have no Lean certificate"; "estimated kernel time is large" not said (Appendix B's material). |

## 3. Removed from the text, not to be lost

### NOTE for the final night (Mt15; macro-free placeholder, not in the text)

1. Full build: after the timed build of the whole library from scratch, 11.3 gets one sentence such as "A build of the
   whole library from scratch with `lake build --wfail` takes \buildFullHours{} hours on \buildMachine{}", with two
   new macros written by `method.py` from the night's log; the sentence on single builds (\buildTimedModules,
   \buildHours, "a lower bound for the whole") can then go or stay as the per-module figure.
2. Axiom scan: D2 (a fresh scan of all constants at the final tag) replaces "modules added since were checked as they
   were added"; `method.py`'s `AXIOM_SCAN_TAG` then equals the baseline tag and the sentence can say "at that tag".

### Sizes and times dropped from 11.3 (macros exist; for the index appendix or the repository)

- `\leanTheoryLines` (lines of the theory files), `\leanTheoryTheorems` (their theorems), `\leanCaseLines` (lines of
  the case files).
- `\buildMedianSeconds` (median module build time), `\buildLongestModule` and `\buildLongestHours` (the longest
  module), `\buildPeakModule` (the module with the peak memory).
- Key check: `\keyDirect` (statements that name the group directly), `\keyListed` (cases through a list), `\keyLists`
  (number of lists).
- "since one theorem can cover a list of rows" (after `\keyTheorems`).

### Sentences dropped from Section 11 (with destination)

- Opening: "Every numbered statement of this paper and every case it counts as settled is a theorem checked by …"
  (overstated, `support-audit.md:363`; replaced by the dagger convention in 11.1).
- The gloss "and `HasSDS G k lam` says that G has a signed difference set with parameters (|G|,k,λ)".
- The example of a directly stated case, `theorem not_hasSDS : ¬ HasSDS (ZMod 3 × ZMod 3) 8 1`
  (`Answer/N3.lean` l. 35); the axioms paragraph now shows the direct form at the worked entry.
- "Many cases share one theorem …; there the group of a row is `Grp [m₁, …, mᵣ]`, a definition that unfolds to the
  same product" → shortened into 11.1 ("by one about every row of a list") and the axioms paragraph ("the row's group
  `Grp [3, 15]` unfolds by definition to `ZMod 3 × ZMod 15`").
- "The reach of each criterion and the credit of a case to a family (Section `sec:settling`) are computed as well and
  are marked so where they are printed" → "counts over the table".
- "A case file lists rows with their certificates, and Lean's kernel evaluates the test on each" (repeated by the
  certificate and check paragraphs).
- **For Appendix B** (searches): "Errors of other kinds were found by independent reviews, not by Lean: a search
  program that reported 'none' on inputs outside its hypotheses, and integer programs decided in floating point. The
  definition of an exhaustive search (exact arithmetic, reviewed reductions) answers them." (`support-audit.md:367`
  asks to name the reviews.)
- "(Appendix `app:searches`, Table `tab:tests`)": the table reference dropped (Appendix B may restructure its tables).
- 11.4: "The keys are those of `instances.csv`, our copy of version 1.2 of the repository (Section
  `sec:gordon-table`)" → "our copy of the table"; Section 10.1 must name the version (part 4).
- 11.6: "the repository says in which order to build the heaviest modules on a machine with less than 32 GB"
  (number without a macro; the README at `problems/signed-difference-sets/README.md` l. 13–20 has it).
- 11.6: the listing `import SignedDifferenceSets` / `#print axioms SignedDifferenceSets.BoxRows.part01_not_hasSDS`
  and "put … in a file and run `lake env lean` on it" → "`#print axioms` gives the axioms of any theorem".
- 11.6: "the per-case data of Section `sec:census` (`papers/P2/data/cases.tsv`)" → folded into "the per-case data
  and the scripts behind every number of this paper (`papers/P2`; …)".
- "8-core desktop" → "one desktop machine" (number without a macro).

### From the frozen open problems (with destination)

- **For Section 10.5 / Appendix C.4 (other public sources)**, old problem 1: "(the second was first posted
  in~\cite{johnson-sds})"; "Johnson's dataset claims \twinsJohnsonClaim{} of the \twinsCases{} cases as excluded, with
  no public evidence; \twinsUnionOpen{} is open in every source."
- **For Section 7 (multipliers) or the Introduction's related work**, old problem 4: "The 'Theorem A'
  of~\cite{johnson-sds} (Section `sec:multipliers`) is stated there with an informal proof and is not checked in
  Lean. On the parameters alone it gives multipliers beyond those of Section `sec:family6` in \theoremACases{} of the
  cases of Section `sec:open`; whether they exclude any of them we have not tested. A Lean proof and these tests are
  open work. The dataset claims all \theoremACases{} as excluded, \theoremAJohnsonReplay{} with a script that
  recomputes the case and \theoremAJohnsonClaim{} with no public evidence." Stale: E35 has run the orbit tests (4 none
  given Theorem A, 11 cut; no macro; no Review). WP2.4/WP4.4 decide the remark.
- **For Section 10.5 (formal proof elsewhere)**, old problem 5: "The repository~\cite{4ndrxxs} excludes
  \fourndrxxsOurOpen{} of the cases of Section `sec:open` by Lean proofs written for a later version of Lean and
  Mathlib than ours, which we have not compiled; \fourndrxxsOnlyOurOpen{} of them are decided in no other source. To
  compile them, or to prove these cases in our library, is open work." (WP4.8, R130: a sub-class "formal proof
  elsewhere, compiled here" once compiled.)
- Old problem 6: "A Lean proof would settle its \sevenFortyNineCases{} cases" (count; R116's Lean plan is in claim
  C112).
- Old problem 9: "The spectral decision on non-cyclic groups as a Lean theorem, in exact arithmetic; it would turn the
  cheapest searches labelled N into certificates." (further work).
- Old problem 10: "Smaller certificates for exhaustive searches, so that the cases labelled E whose estimated kernel
  time is large can be checked." (further work; the kernel-time estimates are Appendix B's).
- Old problem 7: "\opentype{TwoPrimes}{cases} open cases" (old sense of open).
- Old problem 2: "We know no later progress (searched 28 and 30 November 2026)" (contradicted, WP1.15); "(proved on
  paper)"; "t ≥ 3" (part 5, point 6).
- Opening: "We end with ten open problems. The first is on the constructions …; the types, the labels E and N of our
  searches and the worked case are those of that section."

## 4. Bibliography, labels, macros, and edits in files I may not touch

Bibliography: no new entry. Cited: `lean4`, `mathlib`, `pott` (new locator Result 2.1.9, read), `lms10`, `gordon20`,
`ma-schmidt`. No longer cited from these files: `johnson-sds`, `4ndrxxs`.

New labels: `sec:conventions`, `sec:availability`, `prob:twins`, `prob:lander`, `prob:ma`, `prob:twoprimes`,
`prob:nomult`.

Numbers without a macro (left out of the text):
- the machine of the build times ("8-core desktop"): a macro `\buildMachine` if the machine is to be named;
- "less than 32 GB" (README's advice on memory): a macro if the sentence returns;
- the full-build time (NOTE 1): `\buildFullHours`;
- the open cases with exactly one coefficient −1 (258, WP2.12): a macro such as `\oneMinusOpen` from `opencases.py`.
  Proposed wording for Section 12, if the user wants it as a problem (about 45 words): "*Sets with one coefficient −1.*
  For \oneMinusOpen{} of the cases open in every source, $|s| = k-2$, so a signed difference set would have exactly one
  coefficient $-1$ up to sign. Do the arguments that need $D\ge0$, such as Ma and Schmidt's lemma, extend to such
  sets?" (Section 12 is at its budget; it would need 45 words cut elsewhere or a larger budget.)
- experiment IDs (E10 … E38): not printed by decision (Cv33).

Edits needed elsewhere:
1. `main.tex` l. 45 comment "the convention is stated in the Introduction": now stated in Section 11.1
   (`sec:conventions`); the Introduction should point there in one sentence (St15, En2).
2. `sections/introduction.tex` l. 65 "Section `sec:method` describes the searches": stale (searches are Appendix B).
   l. 38 and l. 60 refer to `sec:method` correctly.
3. Appendix B (`appBC`): define "exhaustive" and "not exhaustive" searches once (11.1 points there for both); keep the
   name "Baumert's spectral method" and say it is a Lean theorem for cyclic groups (11.5 points there); call the pieces
   of a search tree "parts" (11.2 says "cut into parts"); take the reviews sentence of part 3 if wanted.
4. Section 10: 10.1 (`sec:gordon-table`) must name the version of Gordon's table (11.4 says only "our copy of the
   table"); 10.5 (`sec:open`) uses the labels E and N as defined in 11.1 and keeps `tab:opentypes` with the type
   TwoPrimes and the worked case (`\wkV`, `\wkK`, `\wkLam`), which Problems 4 and 5 cite; 10.6 (`sec:dscw`) uses
   "computational proof" as defined in 11.1 without redefining it.
5. `sections/data.tex` l. 94 "(Section `sec:problems`, Problem~1)": still right; better `Problem~\ref{prob:twins}`.
6. `method.py`: nothing breaks (every printed worked-case value is still asserted; `EX_BOX[(-31, 1)]` and `Q = 121` are
   asserted but no longer printed). New macros only for the NOTEs above. Its docstring says "Section 10"; now 11.
7. `problems/signed-difference-sets/README.md` l. 11–13 (not a paper file): "A fresh build compiles about 360 modules,
   about 12 hours of single-process time" contradicts `size.json` (2,948 root modules; 92 h over 2,510 timed modules).
8. Section 7 or the Introduction: Johnson's Theorem A text (part 3).

## 5. Points of judgment and doubts

1. **Key-check controls (changed fact).** The frozen text says the script "rejects every case after … the group is
   replaced by the cyclic group". `data/method/keycheck.json` has `controls_rejected = {k: 19124, lambda: 19124,
   group: 9040, status: 19124}`: the group control applies only to the cases of a non-cyclic group (`keycheck.py`
   l. 176–177 builds a changed key only when the key has more than one factor). The text now says "every case in a
   non-cyclic group after the group is replaced by the cyclic one". Revert if unwanted.
2. **Results in the convention.** En2's sentence covers "Results"; but a Result quoted as published (for difference
   sets or weighing matrices) is formalized only in the form of its Corollary (e.g. `res:ils`, `res:tan`, s08 report).
   11.1 says "every Result in the form of the Corollary after it where the published form differs". Check that this
   matches every Result of Sections 2–9.
3. "A criterion is proved once, in general" replaces "for every finite abelian group" (some criteria are stated for one
   group or family of groups, `support-audit.md:363`).
4. `\certExSeconds` is the build time of the module `BoxRows.Part01` (`build_times.tsv`, `method.py` l. 173), not the
   time of `decide` alone; the text now says "the file is checked in \certExSeconds~s" (frozen: "this takes").
5. The listing of `part01_kills` omits the line `set_option maxRecDepth 100000 in` that precedes it in the file
   (`BoxRows/Part01.lean` l. 519), as the frozen text did. It raises a recursion limit and does not change what is
   trusted; a verification reader may want the excerpt verbatim (+5 words, and `method.py` should then assert it).
6. **Lander, t ≥ 3.** The frozen text had "n = 4^t, t ≥ 3" for the first family. LMS Thm 1.3 (preprint text, l. 63–79)
   has only "n = p^{2t} for some positive integer t"; "t ≥ 3" is not in the theorem (R114 says t ≤ 2 is settled by
   standard results, which is another statement). Dropped. "v ≡ λ ≡ 2 (mod 4)": the text extraction lost the symbols;
   R94 F7, which read the PDF, has v ≡ λ ≡ 2.
7. **Lander, Gordon's result.** Gordon's §4 is about biplanes of order a power of 4 "up to order 2^30", where "G is
   cyclic"; that these are the λ = 2 members of the first LMS family is my check (k = 4^t + 2, v = 1 + k(k−1)/2 ≡ 2
   mod 4 for t ≥ 2; Sylow 2-subgroup of order 2). The decided wording "in cyclic groups for t ≤ 15" is used.
8. **Lander, the question.** Kept in the frozen form ("does the conclusion hold without the condition on signs?"),
   although Proposition `prop:spike` has further hypotheses (V = P × Q with |P| prime, self-conjugacy, a multiplier t)
   that a member of the families need not meet. The question behind it (R94's H0) is cleaner: "Does every signed
   difference set with λ > 0 in Z2 × V, |V| odd, n even and prime to |V|, have fibres of even weight?" R94 F7 shows
   that H0 implies both families are empty. Proposed as the replacement if the user agrees.
9. **Ma–Schmidt.** Neither `ma-schmidt` nor `schmidt-jaco` is on disk; Problem 3 states the lemma only as Section 4
   does ("proved for elements with nonnegative coefficients"), without its hypotheses ("published form not checked",
   as in s04-report).
10. **(243,177,96).** "a search for such pieces …, not exhaustive, found none": E24 (HiGHS integer programs, floating-
   point verdicts, non-exhaustive; label N). Problem 1 still prints the outcome of a non-exhaustive search because it
   is the reason the question is posed; cut it if the user prefers the convention strictly (−20 words).
11. WP2.13 (C62's long-list cases, "§11 points there"): not applied; if wanted, one clause in 11.5 such as "the
   mod-q split with long candidate lists is not formalized for the cases it would settle" needs the facts from claim
   C62 and a macro for its 249 cases.
12. **What I would cut next in Section 11, in order** (if the budget must drop further, or to reach 3 pages): (a) the
   single-build sentence of 11.3, once the full-build time replaces it (NOTE 1); (b) 11.6 leaves the section as end
   matter (about 150 words); (c) the values of the pair (31,3) in "The check"; (d) the list of hypotheses the kernel
   verifies; (e) the second error example ((456,116,16)).
13. The sentence "Signed difference sets are checked in the same way, as tables of signs on which the kernel evaluates
   `IsSDS`" is the frozen claim, shortened. In the files (e.g. `Answer/N14602.lean` l. 20–45) the set is two bit masks
   (plus and minus elements) and the kernel evaluates `countOk` and `shiftOk` over ranges of shifts, which a theorem
   turns into `IsSDS`; I kept the frozen description.

## 6. Statements about the Lean library, with where I read them

All Lean files below are identical at `signed-difference-sets/p2-baseline-4` and in the working tree
(`git diff --stat` empty).

| Text | Read in |
|---|---|
| The two definitions printed; "the statement file has two definitions" | `lean/SignedDifferenceSets/Statement.lean` l. 25–28 (`IsSDS`), l. 31–32 (`HasSDS`); identical to `build/method-statement.lean` (generated by `method.py` `statement_listing` from the tag) |
| `[AddCommGroup G] [Fintype G]`: finite abelian group; `SignType` values 0, 1, −1 | `Statement.lean` l. 25 and doc comment l. 22–24 |
| A case is `HasSDS (ZMod m₁ × ⋯ × ZMod mᵣ) k λ`; settled by a theorem without hypotheses or one about every row of a list | `data/method/keycheck.py` docstring l. 5–10 (direct and list forms) |
| `not_hasSDS_of_box`: hypotheses of Corollary `thm:turyn` and Lemma `prop:box` with p^i ≡ −1 on H, i ≥ 1; conclusion when `BoxOk` fails for s' = ±s and 0 ≤ t0 < p^j | `Box.lean` l. 83–92 (hypotheses `hφ`, `hcard`, `Fact p.Prime`, `hi : 0 < i`, `hc : p^i • h = −h`, `hH : |H| ≠ 0 in ZMod p`, `hH1`, `hn : p^(2j) ∣ k − λ`, `hk : k ≠ λ`, `hs`, `hfail`) |
| `BoxOk` fails: S1 or S2 not an integer, S1 ≢ S2 (mod 2), a variance inequality, or the bound | `Box.lean` l. 20–24 (`BoxOk = MomentsOk ∧ bound`), `Moments.lean` l. 22–28 (`MomentsOk`: q ∣ …, q² ∣ …, (S2 − S1) % 2 = 0, S1 − Nm ≤ S2 − 2mS1 + Nm², ≠ 0) |
| The case file holds \certExRows{} rows; the entry; the two theorems | `BoxRows/Part01.lean` l. 17 (`def part01`), l. 19 (entry), l. 520 (`part01_kills`), l. 523–525 (`part01_not_hasSDS`); 500 entries (`grep -c`), = `\certExRows` |
| Row = number, invariant factors, k, λ; certificate p, j, i, quotient factors, s | `SelfConjugacyCheck.lean` l. 21–27 (`Row`), l. 30–37 (`ScCert`) |
| 2 is prime by trial division; 3 ∣ 2^1 + 1; 31² = 37 + 21·44 | `SelfConjugacyCheck.lean` l. 39 (`IsPrimeTD`), l. 48–51 (`ScCert.Valid`); `BoxCheck.lean` l. 18–23 (`BoxKills`, with s² = k + λ(v − 1)) |
| `ScCert.not_hasSDS_of_boxKills` supplies the hypotheses, proved once for all rows | `BoxCheck.lean` l. 29–55 |
| `Grp [3, 15]` unfolds by definition to `ZMod 3 × ZMod 15`; Lean checks this step | `Rows.lean` l. 20–23 (`@[reducible] def Grp`); `data/method/example.lean` (theorem `n290 : ¬ HasSDS (ZMod 3 × ZMod 15) 37 21` from the list theorem) and `example.out` l. 2 |
| `#print axioms` output | `data/method/example.out` l. 1 (= `build/method-axioms.txt`) |
| Trust rule, no sorry / native_decide / axiom declaration at the tag; the scan | kept as frozen; support: `data/method/size.json` (`forbidden_in_root: 0`, asserted by `method.py`), `data/method/axioms/AxAll.out` (2,933 modules, 114,731 constants, union of axioms = the three, 0 axiom / unsafe / opaque / extern / implemented_by constants) |
| Sizes, build times, peak memory | `data/method/size.json` via `build/method.tex`, `build/numbers.tex` (`\leanFiles`, `\leanMB`) |
| Key check: what it compares and checks; controls; 0 mismatches | `keycheck.py` l. 1–17, l. 173–185; `keycheck.json` |
| Baumert's spectral method is a Lean theorem only for cyclic groups | `CyclicSearch.lean` l. 776 (`not_hasSDS_of_cycSearch`, on `ZMod v`); no other spectral theorem in the theory files (grep) |
| Sets are checked as tables of signs | `Answer/N14602.lean` l. 20–45 (point 13 above) |
| Lean 4.35.0, Mathlib v4.35.0 pinned; `lake build --wfail SignedDifferenceSets` from the repository root | `lean-toolchain` (`leanprover/lean4:v4.35.0`), `lakefile.toml` (mathlib `rev = "v4.35.0"`, `lean_lib SignedDifferenceSets`, `srcDir = "problems/signed-difference-sets/lean"`) |
| Errors detected: (456,116,16)'s certificate refused (5 not a power of 2 mod 57) | `drafts/c9-log.md` l. 27–28, `drafts/lean-outside-inventory.md` l. 105 (kept as frozen; I checked that 5 ∉ ⟨2⟩ mod 57) |
