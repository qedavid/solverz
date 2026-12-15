# Report s10: Section 10, Application to Gordon's table

Output: `sections/new/census.tex` (2026-12-02). Frozen text: `sections/census.tex` (all, 5,411 words by the check
tool's count) and `sections/constructions.tex` l. 294-370 ("The sets found", 948 words). Old numbers below are those
of `build/main-pre-fix.pdf` (old Section 9). Line numbers of the frozen files are those of the working tree on
2026-12-02 (`census.tex` already has `res:onezero`, `thm:cw195` and `rem:c7c49` cut by the main session).

Check tool, last run: `built: build/fix-census/section.pdf, 7 pages, 2299 words, 0 overfull lines`; no finding of the
mechanical rules, no duplicate label. Budget 2,300: met. The 7 pages include Figure `fig:sieve` (about 0.4 p.) and the
generated Table `tab:methods` (about 0.8 p.), both new to this section's page count; the text alone is under 5 pages.
Undefined references in the standalone build are labels of other files (they exist, or will: see part 4) and
citations. Pages looked at (70 dpi): no overfull line; Table `tab:smallest` was 19 pt too wide in the full build too
(main.log l. 1146); `\setlength{\tabcolsep}{4pt}` inside its table environment fixes it without touching the generated
file.

## 0. The section as written

| Subsection | Label(s) | What it holds |
|---|---|---|
| opening | `sec:census`, `sec:tables` | 3 sentences: what is applied to what, outcome in words (Hd7). No counts, no pointers list. |
| 10.1 The table and conventions | `sec:gordon-table` | Gordon's table, "case" (invariant factors); version 1.2 (date, `\tableRows`, ranges, `\sourceOpen`, `\sourceNo`); He and Wu `\heWuSettled` with "our count of the cases of version 1.2 that their results decide" (Cv36); `\openAfterHeWu` "open after He and Wu"; "we settle a case when a formalized theorem decides it (Section 11)"; version 2.0 (date, content, `\gordonVtwoOpen`). |
| 10.2 Results by family | `sec:settling` | Credit rule (2 sentences); Figure `fig:sieve`; Table `tab:overlap` (columns renamed, see part 5); overlap facts (`\sieveOnlyOne`, `\sieveSeveral`, `\sieveThree`, `\sieveBothCharactersDescent`) with the lower-bound caveat and "computed, not formally verified" once; the flow (`\ourRows`, `\ourShare`, `\ourNone`, `\ourExists`, `\sieveLeftConstructions`, `\sieveElsewhere` = `\correctionsOpen` + `\gordonFirst` + `\gordonOwn` + `\johnsonCertified`, `\ifJohnsonCertified` kept, `\stillOpen`). |
| 10.3 The new signed difference sets | `sec:setsfound` (moved in from old 8.5) | One paragraph: `\exSets` sets, `\exTriples` parameter sets (pointer to `tab:triples`), `\exTriplesNew` with no set on another group, λ > 0 and both signs forced (k(k-1) ≠ λ(v-1)); pointer to Table `tab:methods`, to Appendix B for the search methods; "each set is verified formally". Then `\input{build/existence-methods}`. |
| 10.4 Corrections and comparison with version 2.0 | `sec:sources`, `sec:corrections`, `sec:state` | Corrections (`\correctionsOpen` = `\correctionsConstr` + `\correctionsRule`; `\correctionsOther` the other way; `\correctionsVtwoDecided`, `\correctionsStillOpen`); Table `tab:corrections` (unchanged apart from one `\raggedright`); version 2.0 (`\gordonVtwoDecidedAfterHeWu` split into corrections + `\gordonFirst` + `\gordonOwn` + `\gordonDecided` with `\gordonDecidedNone`/`\gordonDecidedExists`, evidence, `\exGordonSinger`; agreement; `\exTriplesNewGordon` of `\exTriplesNew`); ONE sentence on other public sources pointing to `tab:state` in Appendix `app:tables`, with "wherever one of them and our results both decide a case, they agree". |
| 10.5 The cases not settled here | `sec:open`, `sec:open-search` (anchor), `sec:open-why` (on `\paragraph{Types.}`), `sec:open-worked` (on the example paragraph) | Cv15 classes (`\openClaimLean`, [`\openClaimSetVerified` under `\ifJohnsonCertified{}{…}`], `\openClaimReplay`, `\openClaimSketch`, `\openClaimClaim`, `\unionOpen`, `\unionOpenTriples`); "only these we call open"; smallest open, `\openBelowUnionMin`; `\openNonCyclic`, `\openCyclic`, `\openSquare`; one sentence on our searches (`\openSearched`, `\openCoprime`, `\openSearchExh`, pointer to App. B; "none of them counts as settled here"). `\paragraph{Types.}` two paragraphs + Table `tab:opentypes` ("Open in every source" column renamed "Open"). `\paragraph{An example: (45,33,2) in Z_3 x Z_15.}` (macros) which hypothesis of each tool fails, no run log. `\paragraph{Local and global conditions.}` rem:localglobal in 3 sentences + the `rem:c7c49` sentence. Table `tab:smallest`. |
| 10.6 Difference sets and weighing matrices | `sec:beyond`, `sec:dscw` | Framing (Section 2.3, Lemma `rem:fold`), Theorem `thm:cw195`; other tables in three sentences with pointer to `tab:crosstables` (App. C) and the WP1.17 lower-bound clause; DS(4606,1536,512) as a computer-assisted statement in two sentences; the DDG sentences of review R125. |

## 1. Items of `items-s10.md`

| # | Item | Mark | What was done / what is needed |
|---|---|---|---|
| 1 | `review-decisions.md:8` St7 | applied | §10.6 frames DS and WM as special signed difference sets and cites Theorem `thm:cw195` (now §4.2); Result 9.1 is Proposition `res:onezero` (§3), cited in 10.4 and `tab:corrections`; Remark 9.2 is three sentences in "Local and global conditions" (no remark); Remark 9.3 is Proposition `rem:c7c49` (§8), referred to in one sentence. |
| 2 | `review-decisions.md:10` St11, Vo1 | not applicable | Table 5 / Figure 6 (holding block, `moved-from-s2.tex`) are C11's; my work order gives me only `figures/sieve`. No scaffolding in my file. |
| 3 | `review-decisions.md:26` TASTE batch | applied (the parts for §10) | Hd7: title kept, opening rewritten. Mt5: example keeps the hypothesis failures, run log out (part 3). Cv11: dates in prose ("24 April 2026", "12 November 2026"), no commit hash (hashes are in `refs.bib`). Cv18: my captions say what is shown; column definitions in the text (tab:overlap) or in the caption's short key (tab:smallest: "Search: E exhaustive, N not exhaustive"); the generated tables' notes are the scripts' (part 4). Cv20: no Lean column in my tables. Others (St13, St15, Mt8, Mt15, Ap6, En14, En16, Cv4, Cv5, Cv26, Vo7): not this section, or nothing to do. |
| 4 | `review-decisions.md:27` Cv1 | not applicable | Title of the paper. |
| 5 | `structure-review.md:29` St1 | applied for §10 | Moved out: `tab:state` + priority (App. C.4 / Intro), "Our searches" + `tab:searches` (App. B.3), `tab:crosstables` + its text (App. C.5), the worked case's run log, the sets-found ledger (App. C.3). |
| 6 | `structure-review.md:35` St7 | applied | As item 1. |
| 7 | `structure-review.md:36` St8 | applied | Structure 10.1-10.6 of the work order; no run-in heads over 1-3 sentences; 2,299 words. 7 pages standalone (figure and methods table included, part 0). |
| 8 | `structure-review.md:43` St15 | not applicable | §1. This section uses "formalized theorem", "formal proof", "verify formally"; "certificate" does not occur; "test" only in its plain sense. |
| 9 | `structure-review.md:49` Hd1 | applied | Numbered subsections; one run-in level (`\paragraph`); no `\subsubsection*`, no `\emph` run-ins. |
| 10 | `structure-review.md:51` Hd3 | applied | "The data file", "Who was first", "The flow", "Which tests to run first", "A difference set with n = 1024" are gone as heads (contents: part 3). |
| 11 | `structure-review.md:52` Hd4 | applied | "Why they are open" is `\paragraph{Types.}`; no sentence heads. |
| 12 | `structure-review.md:55` Hd7 | applied | Title "Application to Gordon's table"; opening rewritten. |
| 13 | `structure-review.md:66` Mt3 | applied | Table 8, "Gordon's update" (credit part), "Who was first", "The data file": out, verbatim in part 3; one pointer sentence in 10.4. |
| 14 | `structure-review.md:67` Mt4 | applied | One sentence in 10.5 (`\openSearched`, `\openSearchExh`, App. B); the rest verbatim in part 3 for App. B.3. |
| 15 | `structure-review.md:68` Mt5 | applied | The example says which hypothesis of each tool fails; the run log (nodes, seconds, kernel hours) is in part 3. |
| 16 | `structure-review.md:69` Mt6 | applied | "Other tables" in three sentences + pointer; the (4606,1536,512) search as a conventional computer-assisted statement (two sentences, pointer to App. B). |
| 17 | `structure-review.md:88` Ap3 | not applicable | Tables appendix; part 3 lists what it takes from here. |
| 18 | `structure-review.md:104` En2 | applied | No "proved on paper", "not in Lean", no Lean name; Remark 9.2 is no longer a remark; Remark 9.3 is Proposition† `rem:c7c49` (§8). |
| 19 | `structure-review.md:112` En10 | applied | 9.2, 9.3 as St7. |
| 20 | `structure-review.md:138` Cv8 | applied, one judgment | Not cited here: proofxiv-a/b, masselot, gokanakonda, 4ndrxxs, gordon-26. Still cited: `johnson-sds` twice (10.2: source of the `\johnsonCertified` sets verified here; 10.5: claims for all cases with v < `\unionOpenMinV`) and in the generated `tab:smallest` (column "Claimed by"). Part 5 point 1. |
| 21 | `structure-review.md:148` Cv13 | applied | "An exhaustive computer search …" (twice: DS(4606), DDG); "a computation shows / finds" for the two computed claims of 10.5; one clause "computed, not formally verified" for the credits. E and N are defined in App. B; `tab:smallest`'s caption gives the key. |
| 22 | `structure-review.md:150` Cv15 | applied | "Not settled here" for the `\stillOpen`; classes by strongest public evidence with the census macros; "only these we call open" for `\unionOpen`; `tab:opentypes` column "Open"; the 52 + 3 in-progress cases omitted (part 3, for §11). |
| 23 | `structure-review.md:168` Cv23 | applied for §10 | The definition of a signed difference set and He-Wu's "four general obstructions and three constructions" are not repeated; E and N not defined here. |
| 24 | `structure-review.md:177` Cv27 | applied | No "reach", "sieve", "only it", "certificate", "stored sets", "kernel". "Credit" is defined in 10.2 by use ("We credit each case … to the first family …"). `tab:overlap` columns: "Credited, Settles, Earlier, Alone", defined in the text. |
| 25 | `structure-review.md:184` Cv29 | applied | "Order" only for n and groups; the band table "by order" is gone; "v ≤ `\openVmax`". |
| 26 | `structure-review.md:191` Cv36 | applied here | The note sits at the number in 10.1. The Introduction needs it at its first mention (part 4). The 3-case difference to He and Wu's own count (frame I6) has no macro: not stated. |
| 27 | `structure-review.md:197` Cv37 | applied (words) | 2,299 words against 5,411 + 948; pages: part 0. |
| 28 | `structure-review.md:204` Vo2 | applied | No priority subsection, no posting dates, no search dates; only the version dates of the table. |
| 29 | `structure-review.md:206` Vo4 | applied | No hedged novelty. "We claim none as new" (cross tables) is a disclaimer kept from the frozen text. |
| 30 | `structure-review.md:208` Vo6 | applied | "By the rule of this paper" is gone; 10.1 defines "settle" with a pointer to Section 11; "We count none of them as ours" became "not counted among ours" (needed to read the numbers). |
| 31 | `structure-review.md:210` Vo8 | applied | No AI-authored source cited; the "produced by AI systems" notes go with the sources table (part 3). |
| 32 | `structure-review.md:212` grounds | applied where §9 is meant | Cv8, Cv15, Mt6 as above. |
| 33 | `structure-review.md:238` Intro outline | not applicable | Material for 1.5 Related work: part 3 A. |
| 34 | `structure-review.md:246` Constructions outline | not applicable | `sec:setsfound` moved here per the work order. |
| 35 | `structure-review.md:252` Searches appendix outline | not applicable | Material for App. B: part 3 B. |
| 36 | `structure-review.md:261` action list | applied where §9 is meant | Items 2 and 6 (length, ledger out). |
| 37 | `evidence-log.md:95` N1038 label | not applicable | Generated table; (75,53,22) is not among the 15 smallest (they have v ≤ 71). |
| 38 | `evidence-log.md:203` five edits | 2: for App. B (part 3 B); 4: applied (one clause); 1, 3, 5: not this section | Edit 2's sentence ("Each case labelled E is traced to the output of its search …") belongs to App. B.3 with the label definition. |
| 39 | `support-audit.md:44` | not applicable | Introduction; the corrections are in 10.4. |
| 40 | `support-audit.md:297` | not applicable | Holding block (C11). |
| 41 | `support-audit.md:307` | not applicable | Table header. |
| 42 | `support-audit.md:309` | applied | Definitions kept. |
| 43 | `support-audit.md:310` | applied | Macros kept. |
| 44 | `support-audit.md:311` | applied | As item 26. |
| 45 | `support-audit.md:312` | applied | `\gordonVtwoOpen` kept in 10.1. |
| 46 | `support-audit.md:313` | applied in part | Invariant factors kept; s ≥ 0 and translates dropped (Section 2.2 has them); the Z5 x Z95 example dropped (part 3 G). |
| 47 | `support-audit.md:314` | applied | "Cheap to expensive … a procedure" removed (unmarked heuristic; part 3 G). |
| 48 | `support-audit.md:315` | applied | The enumerate of family tests removed (the theory sections have it; part 3 G). |
| 49 | `support-audit.md:316` | applied | Caption without "Computed, not checked in Lean"; text: "the overlaps are lower bounds; like the credits, they are computed, not formally verified". See part 5 point 4 on the column "Alone". |
| 50 | `support-audit.md:317` | applied | "and none by more" (exact claim on partial data) dropped; reported here. |
| 51 | `support-audit.md:318` | left the section, flag kept | The validation sentence ("… rules out none of the \tableExists{} cases …") is in part 3 C for App. C.1 with the audit's flag: validated on 646 `exists` rows, not 650; needs a rerun on the four Z110 rows (N14598-N14600, N14602) or "646". |
| 52 | `support-audit.md:319` | left the section | Baumert's method sentence: part 3 B (WP1.2 paragraph of App. B). |
| 53 | `support-audit.md:320` | applied | Flow kept with its macros and `\ifJohnsonCertified`. |
| 54 | `support-audit.md:321` | applied | "Which tests to run first" removed (cost claims without timing data; part 3 G). |
| 55 | `support-audit.md:322` | applied | 10.4, first paragraph. |
| 56 | `support-audit.md:325` | applied | Lean name `Tests.n63320_not_hasSDS` to the Lean index (part 4). |
| 57 | `support-audit.md:326` | applied | The ProofXiv sentence left (part 3 A) with the audit's flag (no record line for "Prop. 4.6"). |
| 58 | `support-audit.md:327` | open | `tab:corrections` keeps "(the printed Example 4.2 is not a signed set)" as frozen; the audit asks for a record (R1/R33 checked HCG's examples, not re-verified). Needed: a record line, or drop the parenthesis. |
| 59 | `support-audit.md:328` | applied | The credit to `gordon-26` (personal communication) left (part 3 A); 10.4 keeps the comparison facts only. |
| 60 | `support-audit.md:329` | left the section | `tab:state` and its paragraph to App. C.4 (part 3 A); the agreement sentence kept in 10.4. The "5-19 Nov" vs R119 "6 Nov" discrepancy goes with the table. |
| 61 | `support-audit.md:330` | left the section | Part 3 A. |
| 62 | `support-audit.md:331` | left the section | Part 3 A. |
| 63 | `support-audit.md:332` | applied | 10.5 first paragraph. |
| 64 | `support-audit.md:333` | removed | Band table (budget; part 3 C). |
| 65 | `support-audit.md:334` | removed | `\openRuleFires`, `\openLeanOutside` (Cv15: omit the in-progress cases); part 3 E for §11. |
| 66 | `support-audit.md:335` | applied | Types and table kept; "odd power … and occurs in no case here". The orbit medians left (part 3 G). |
| 67 | `support-audit.md:336` | applied | "a computation shows that its congruences … have solutions on these cases" (now labelled as computed). |
| 68 | `support-audit.md:337` | left the section | E/N rule: part 3 B. |
| 69 | `support-audit.md:339` | removed | Kernel-time estimates (rest on a scratch file): part 3 B (App. B's order excludes them). |
| 70 | `support-audit.md:340` | applied | `tab:smallest` kept (generated). |
| 71 | `support-audit.md:341` | applied | Example kept without the run log; "our tests of the criteria of Appendix C.1 find no contradiction" kept (computed outcome, as frozen); "our form of Baumert's spectral method needs G cyclic" replaces "the spectral decision is a Lean theorem only on cyclic groups". |
| 72 | `support-audit.md:342` | applied | Three sentences; (a) without its two-line justification (part 5 point 5); (b) as "a computation finds"; the unreviewed-program caveat left (part 3 E). |
| 73 | `support-audit.md:344` | applied | Lemma `rem:fold` cited without Lean name; `preliminaries.tex` has it as an undaggered Lemma, consistent with `HasDS.hasSDS_fold`. |
| 74 | `support-audit.md:347` | applied | WP1.17: "Table `tab:crosstables` … gives the counts, lower bounds since the scans are partial." |
| 75 | `support-audit.md:349` | applied in summary | "Most follow from published theorems, above all Turyn's self-conjugacy theorem applied to a quotient, and we claim none as new"; the per-theorem counts and examples (GGW via Wallis-Whiteman "see", AGZ Thm 4.1, R112) in part 3 D for App. C.5. |
| 76 | `support-audit.md:350` | left the section | Part 3 D/E. |
| 77 | `support-audit.md:360` | not applicable | Section 11. |
| 78 | `support-audit.md:492` | not applicable | Lean work list. |
| 79 | `b1-log.md:50` | not applicable | Data unchanged. |
| 80 | `b1-log.md:68` | applied | Search pointers go to `app:searches`; `sec:tables` kept (the Introduction uses it; removal at C11). |

Not in my list but in the work order: the R125 DDG sentence (applied, R125's wording, two new citations, part 4); the
RDS(469, n, 208, λ) sentence (NOT written: no decided wording exists; part 5 point 7); WP1.12 existence-frontier
sentence for old §9.4 (`items-global.md`, not written: no macro, part 4); 4ndrxxs's 21 cases (R130): not written; the
sentence will go into 10.5's class list as a sub-class of `\openClaimLean` ("… of them a formal proof of
nonexistence, of which N compiled here …") once `census.py` has the macro.

## 2. Statements and labels of the frozen text

The frozen section has no numbered statement left in it except Remark `rem:localglobal` (Theorem `thm:cw195`,
Result `res:onezero` and Remark `rem:c7c49` were moved by the earlier waves). Example `ex:n49` stands in my frozen
range (`constructions.tex` l. 350-361) but the map gives it to s09; it is not in my file (part 5 point 8).

| Label | Old | Fate | New place |
|---|---|---|---|
| `sec:census`, `sec:tables` | §9 | kept | §10 (both on `\section`) |
| `sec:gordon-table` | 9.1 | kept | 10.1 |
| `sec:settling` | 9.2 | kept | 10.2 |
| `fig:sieve` | Fig. 7 | kept (in `figures/sieve.tex`) | 10.2 |
| `tab:overlap` | Table 6 | kept, columns renamed, "All" row dropped (its two numbers are in the text) | 10.2 |
| `sec:setsfound` | 8.5 | moved in (work order) | 10.3 |
| `tab:methods` | Table 3 | kept (generated `build/existence-methods`) | 10.3 |
| `tab:credits` | Table 4 | not here: App. C.3 (`build/existence-credits`; appBC order) | — |
| `sec:sources`, `sec:corrections`, `sec:state` | 9.3 | kept, all three on 10.4's `\subsection` | 10.4 |
| `tab:corrections` | Table 7 | kept | 10.4 |
| `tab:state` | Table 8 | LEFT: App. C.4 (source: frozen `census.tex` l. 191-221) | referred to from 10.4 |
| `sec:open` | 9.4 | kept | 10.5 |
| `sec:open-why` | 9.4 run-in | kept on `\paragraph{Types.}` (resolves to 10.5) | 10.5 |
| `tab:opentypes` | Table 9 | kept; column "Open in every source" -> "Open" | 10.5 |
| `sec:open-search` | 9.4 run-in | kept as an anchor on the one sentence about our searches (resolves to 10.5); see part 4 | 10.5 |
| `tab:searches` | Table 10 | LEFT: App. B.3 (source: frozen `census.tex` l. 360-372) | — |
| `tab:smallest` | Table 11 | kept | 10.5 |
| `sec:open-worked` | 9.4 run-in | kept on the example's `\paragraph` | 10.5 |
| `rem:localglobal` | Remark 9.2 | LEFT: running text (three sentences), no label | 10.5 |
| `sec:beyond`, `sec:dscw` | 9.5 | kept | 10.6 |
| `tab:crosstables` | Table 12 | LEFT: App. C.5 (source: frozen `census.tex` l. 482-497) | referred to from 10.6 |

Places that refer to labels that left or moved:
- `tab:state`: only `sections/census.tex` (frozen) and my 10.4.
- `tab:searches`: `sections/data.tex` l. 88.
- `tab:crosstables`: only frozen `census.tex` and my 10.6.
- `rem:localglobal`: no reference in any other `.tex` (only `drafts/fix/workorders.py` l. 70).
- `sec:open-search`: `sections/data.tex` l. 78, 85; `sections/method.tex` l. 47, 126 (they mean the definition of E/N, which moves to App. B.3).
- `sec:setsfound`: `sections/lines.tex` l. 252, `sections/multipliers.tex` l. 216, 267, `sections/data.tex` l. 84, 115, frozen `constructions.tex` l. 13 (s09 rewrites it).
- `tab:credits`: frozen `constructions.tex` l. 14, 125, 254, 319 (s09).

Labels my text refers to that are not in this file: `app:tables` (new, appBC), `app:searches`, `app:reach`, `app:triples`,
`tab:triples`, `tab:state`, `tab:crosstables`, `sec:method`, `sec:beside`, `sec:multipliers`, `sec:family3`-`sec:family8`,
`lem:contraction`, `thm:mcfarland`, `thm:contracted`, `thm:turyn`, `prop:box`, `thm:rigid`, `thm:selfconjvalue`,
`thm:wilbrink`, `thm:smallexp`, `thm:ils`, `rem:c7c49`, `thm:cw195`, `rem:fold`, `res:onezero`. Kind words used: Result
`lem:contraction`; Corollary `thm:mcfarland`, `thm:contracted`, `thm:turyn`, `thm:selfconjvalue`; Lemma `prop:box`,
`thm:ils`, `rem:fold`; Theorem `thm:rigid`, `thm:wilbrink`, `thm:smallexp`, `thm:cw195`; Proposition `rem:c7c49`,
`res:onezero` (all checked against the current files). `sec:problems` is no longer referred to.

## 3. What left the text and must not be lost (verbatim, by destination)

### A. Introduction (1.5 Related and concurrent work) and Appendix C.4 (Other public sources)

A1. From "The flow": "For part of these cases an earlier public answer exists; Table~\ref{tab:state} says for how
many." and "We count none of them as ours." (replaced by "not counted among ours").

A2. "Gordon's update" (10.4 keeps the comparison facts; the credit to `gordon-26`, "found independently of ours", "keep
them in our count, as our sets and their Lean checks stand" and the (120,51,2) sentence leave; Cv8: `gordon-26` should be
a personal communication in the text, not a bibliography entry with a provisional title):

`sections/census.tex` l. 175-183:

```latex
\subsubsection*{Gordon's update}
Version~2.0 of the repository~\cite{gordon-db-0363d5b} decides \gordonDecided{} of the cases we settle,
\gordonDecidedNone{} without and \gordonDecidedExists{} with a set, by Gordon's own exhaustive, character and
multiplier searches and, for \exGordonSinger{} of them, by projections of Singer difference sets; it agrees with ours in
every case. We credit these to his forthcoming paper~\cite{gordon-26}, found independently of ours, and keep them in our
count, as our sets and their Lean checks stand. Of the \exTriplesNew{} parameter sets for which only our groups have a
set (Section~\ref{sec:setsfound}), the update has a set for \exTriplesNewGordon{}. It also lists a cyclic $(120,51,2)$
set before we found one; that case is Gordon's, one of the \gordonFirst{} of Section~\ref{sec:settling}, and we do not count it. In all,
version~2.0 decides \gordonVtwoDecidedAfterHeWu{} of the cases open after He and Wu.
```

A3. "The state of the table" and Table `tab:state` (to App. C.4; the table source as is):

`sections/census.tex` l. 185-221:

```latex
\subsubsection*{The state of the table}\label{sec:state}
Table~\ref{tab:state} compares the public sources we know that decide cases of the table: for each, how many of the
\sourceOpen{} cases open in version~1.2 it decides, how many of these are cases we settle, how many are cases open
here, on what evidence it rests, and for how many of the cases we settle it is the first public record of the answer
that we know. All dates are of 2026. On every case that a source and our records both decide, the two agree.

\begin{table}[ht]\footnotesize
\caption{The public sources that decide cases of Gordon's table. Decides: of the \sourceOpen{} cases open in
version~1.2. First: the cases we settle for which the source is the first public record of the answer.
Evidence, with the number of cases: \emph{checked here} means checked by a program of ours; the Lean proofs of other
sources were not compiled by us.}\label{tab:state}
\begin{tabular}{@{}p{0.2\textwidth}p{0.075\textwidth}rrrp{0.34\textwidth}r@{}}
\toprule
Source & Public & Decides & Ours & Open here & Evidence & First\\
\midrule
Masselot~\cite{masselot} & 12 Aug & \masselotDecides & \masselotOverlap & \masselotOurOpen & \raggedright sets, checked
  here (\masselotSetVerified); searches and SAT proofs (\masselotComputed) & \masselotFirst\tabularnewline
He and Wu~\cite{he-wu} & 24 Aug & \heWuSettled & \heWuOverlap & \heWuOurOpen & theorems & \heWuFirst\tabularnewline
Gokanakonda~\cite{gokanakonda} & 13 Sep & \gokanakondaDecides & \gokanakondaOverlap & \gokanakondaOurOpen & \raggedright
  a theorem with proof (\gokanakondaPaper); sets, checked here (\gokanakondaSetVerified) & \gokanakondaFirst\tabularnewline
This paper (our repository) & 5--19 Nov & \ourRows & \ourRows & -- & Lean, every case & \oursFirst\tabularnewline
Gordon, v.~2.0~\cite{gordon-db-0363d5b} & 12 Nov & \gordonVtwoDecides & \gordonDecided & \gordonVtwoOurOpen &
  \raggedright He and Wu's results (\gordonVtwoPaper); searches (\gordonVtwoComputed); sets (\gordonVtwoSet) &
  \gordonVtwoFirst\tabularnewline
\cite{proofxiv-a} & 16 Nov & \proofxivADecides & \proofxivAOverlap & \proofxivAOurOpen & \raggedright Lean
  (\proofxivALean); searches (\proofxivAComputed) & \proofxivAFirst\tabularnewline
\cite{proofxiv-b} & 19 Nov & \proofxivBDecides & \proofxivBOverlap & \proofxivBOurOpen & \raggedright Lean
  (\proofxivBLean); published results (\proofxivBPaper) & \proofxivBFirst\tabularnewline
Johnson~\cite{johnson-sds} & 25 Nov & \johnsonDecides & \johnsonOverlap & \johnsonOurOpen & \raggedright sets,
  checked here (\johnsonSetVerified); Lean (\johnsonLean); scripts that recompute the case, not run here
  (\johnsonReplay); a sketched criterion (\johnsonSketch); claimed, no public evidence (\johnsonClaim) &
  \johnsonFirst\tabularnewline
4ndrxxs~\cite{4ndrxxs} & 28 Nov & \fourndrxxsDecides & \fourndrxxsOverlap & \fourndrxxsOurOpen & Lean
  (\fourndrxxsLean) & \fourndrxxsFirst\tabularnewline
\bottomrule
\end{tabular}
\end{table}
```

A4. The account of the sources (App. C.4, neutral; Intro 1.5):

`sections/census.tex` l. 223-239:

```latex
Masselot~\cite{masselot} decides all \masselotDecides{} cases of order at most $36$ that were open in version~1.2,
\masselotExists{} with a set and \masselotNone{} by exhaustive search, SAT proofs and character tests; He and Wu's
preprint settles \masselotHeWu{} of them as well. Gokanakonda~\cite{gokanakonda} proves a coefficient
congruence~\cite[Thm.~3.1]{gokanakonda} (see Section~\ref{sec:family4}) and gives certificates for it;
\gokanakondaCertOurs{} of them are cases we settle, which the sieve credits to Corollary~\ref{thm:turyn}
(\gokanakondaTuryn), Lemma~\ref{prop:box} (\gokanakondaBox), Theorem~\ref{thm:parity} (\gokanakondaParity) and
Theorem~\ref{thm:complement} (\gokanakondaComplement). The two preprints~\cite{proofxiv-a,proofxiv-b} are AI-generated,
as they state. Johnson's dataset~\cite{johnson-sds} (version~1.0 of 25 November, version~1.1 of 29 November), produced by
AI systems, as the deposit states, treats the \johnsonRows{} cases open in version~2.0 and decides \johnsonDecides{} of
them, \johnsonClaim{} by a verdict that is claimed with no public evidence. It agrees with our records in all
\johnsonCommon{} cases that both decide (\johnsonAgreeNone{} without and \johnsonAgreeSet{} with a set), leaves open
\johnsonWeDecideTheyOpen{} cases that we settle, and gives a set for \johnsonOurOpenExists{} cases open here. An
independent program of ours confirms each of its \johnsonSetVerified{} sets;
\ifJohnsonCertified{Lean checks \johnsonCertified{} of them here, as Johnson's sets, and these are the cases of the
flow in Section~\ref{sec:settling}}{they are not yet checked in Lean here, so these cases stay in our open count}. The
repository of 4ndrxxs~\cite{4ndrxxs} contains Lean proofs for the case $p\mid v$, $p\,\|\,n$, $n/p\le 30$
(Section~\ref{sec:slice}).
```

A5. "Who was first" and "The data file" (the first to App. C.4 / Intro if kept at all; the second to §11's availability
statement, which names `cases.tsv`):

`sections/census.tex` l. 241-250:

```latex
\subsubsection*{Who was first}
For \oursFirst{} of the \ourRows{} cases we settle, our repository is the first public record of the answer that we
know, and for \oursFirstPaper{} further cases this paper is. For the other cases an earlier public answer exists; the
last column of Table~\ref{tab:state} says in which source. \stateOnlyOurs{} of our cases are decided in no other
source.

\subsubsection*{The data file}
The status of
every case, its Lean theorem, the family and criterion the sieve credits, the verdict and evidence of each source and
the first public record are in the data file accompanying this paper (\texttt{cases.tsv}).
```

A6. Corrections also in a ProofXiv note (audit: no record line for "Prop. 4.6"):

`sections/census.tex` l. 150-152:

```latex
Gordon's version~2.0 already records \correctionsVtwoDecided{}, the two cases in $\mathbb{Z}_3^3$ and $(475,241,120)$
in $\mathbb{Z}_5\times\mathbb{Z}_{95}$; the other \correctionsStillOpen{} are still listed as open. The corrections for
$(27,14,5)$ and $(27,17,8)$ in $\mathbb{Z}_3^3$ are also in~\cite[Prop.~4.6]{proofxiv-a}.
```

(only the last sentence, "The corrections for … \cite[Prop.~4.6]{proofxiv-a}.", left.)

A7. Per-source split of the formal-proof class of 10.5 and the "rule" sentence (Cv15 replaced the latter):

`sections/census.tex` l. 254-262:

```latex
After this paper \stillOpen{} cases remain open, with \openTriples{} parameter sets. By the rule of this paper a case is
settled only when Lean has checked it, so all of them are open here, whatever other sources say. By the strongest
evidence that any other source offers, they divide as follows: for
\openClaimSetVerified{} a set, which a program of ours confirms; for \openClaimLean{} a Lean proof of nonexistence that
we have not compiled (\johnsonOurOpenLean{} in Johnson's dataset, \fourndrxxsOurOpen{} in the repository of 4ndrxxs);
for \openClaimReplay{} a script that recomputes the case, which we have not run; for \openClaimSketch{} a sketched
criterion; for \openClaimClaim{} a verdict that is claimed with no public evidence; and \unionOpen{} cases
(\unionOpenTriples{} parameter sets) are open in every source we know. The smallest of these is \unionOpenSmallest;
all \openBelowUnionMin{} cases open here with $v<\unionOpenMinV$ are claimed as decided in~\cite{johnson-sds}.
```

(left: "By the rule of this paper a case is settled only when Lean has checked it, so all of them are open here,
whatever other sources say."; "(\johnsonOurOpenLean{} in Johnson's dataset, \fourndrxxsOurOpen{} in the repository
of 4ndrxxs)"; the class "for \openClaimSetVerified{} a set, which a program of ours confirms" prints only when
`\ifJohnsonCertified` is false.) From the p ∥ n type: "\fourndrxxsOurOpen{} cases open here are excluded
in~\cite{4ndrxxs} by Lean proofs that we have not compiled." (`census.tex` l. 338-339).

A8. From the worked case: "Johnson's dataset~\cite{johnson-sds} claims for both that no set exists, with no public
evidence (Table~\ref{tab:smallest})." (`census.tex` l. 424-425; `tab:smallest` still shows it.)

A9. From "The sets found" (`constructions.tex`), the priority paragraph, the parameters paragraph and the credits
table with its He-Wu paragraph (App. C.3 per the appBC order; 10.3 keeps only `\exTriples`, `\exTriplesNew` and the
pointer to `tab:triples`):

`sections/constructions.tex` l. 319-348:

```latex
Table~\ref{tab:credits} lists every set of ours behind which we know a construction or a framework in print, with our
part: \exCredited{} sets. For the \exHeWuOther{} $(64,22,6)$ sets on the order-$64$ groups other than $\mathbb{Z}_2^6$,
$\mathbb{Z}_2^2\times\mathbb{Z}_4^2$ and $\mathbb{Z}_8^2$, which have the parameters of He and Wu's
Theorem~5.3~\cite{he-wu}, an exhaustive computer search finds no $(64,21,8,6)$ partial difference set in these groups;
not checked in Lean (\cite[Prop.~4.5]{proofxiv-a} reports the same from an independent search, together with the
$(64,18,2,6)$ case). So that theorem's argument does not give them; for $\mathbb{Z}_4\times\mathbb{Z}_{16}$ this also
follows from~\cite[Thm.~5.6(b)]{ma94}.

\input{build/existence-credits}

As to priority: sets for \exFirstMasselot{} of our cases, all of order at most $36$, were posted first in Masselot's
census~\cite{masselot}, found by local search, a SAT solver or a quotient search; sets for \exFirstGokanakonda{}, the cases $(64,18,2)$ and
$(64,46,30)$ in $\mathbb{Z}_2^6$, in Gokanakonda's note~\cite{gokanakonda}, by the construction above; sets for
\exFirstA{}, of orders $48$ and $64$, in~\cite{proofxiv-a} (Table~2 there), found by local search; and sets for
\exFirstJohnson{} more in Johnson's dataset~\cite{johnson-sds}. For the other \exFirstOurs{} cases we know no public
record before ours. Theorem~\ref{thm:rdscomb}(1) gives the $(64,18,2)$ sets of~\cite{proofxiv-a} on six groups and its
$(64,46,30)$ sets on four by construction, a uniform construction of the kind asked for there for the $n = 16$ families;
on $\mathbb{Z}_2^6$ Gokanakonda's families had given them before. For all other sets we found neither the set nor a
signed difference set with these parameters on this group in print, apart from these postings, which have further sets of
ours found independently; the searches are listed in the repository. The update of
Gordon's repository of 2026-11-12~\cite{gordon-db-0363d5b} also decides \exGordonDecided{} of these cases (marked
$^\dagger$ in the tables); Section~\ref{sec:tables} compares the two.

\emph{The parameters.} Our sets have \exTriples{} parameter triples $(v,k,\lambda)$ (Table~\ref{tab:triples});
\exTriplesCyclic{} of them have a cyclic group among ours. For \exTriplesElsewhere{} triples, \exTriplesElsewhereList, a set
was known on another group. For the other \exTriplesNew{} the table of cases has no set on any group other than ours. For
\exTriplesFirstOurs{} of these we know no public set before ours; for \exTriplesFirstElsewhere{} a set was posted before
ours was public: for \exTriplesFirstMasselotList{} in~\cite{masselot}, for \exTriplesFirstGokanakondaList{}
in~\cite{gokanakonda}, for \exTriplesFirstAList{} in~\cite{proofxiv-a} and for \exTriplesFirstJohnson{} in Johnson's
dataset~\cite{johnson-sds}.
```

### B. Appendix B (Computer searches)

B1. "Our searches" with Table `tab:searches` (B.3; the E/N definition, the kernel-time estimates, which App. B's order
excludes, and the Johnson cross-check; evidence-log edit 2 adds: "Each case labelled E is traced to the output of its
search (e-audit.tsv); a search whose candidate lists were enumerated in floating point and not recomputed exactly counts
as floating point."):

`sections/census.tex` l. 348-381:

```latex
\subsubsection*{Our searches}\label{sec:open-search}
Our searches (Appendix~\ref{app:searches}) ran on \openSearched{} of the open cases, among them all \openCoprime{} with
$\gcd(v,n) = 1$. We call a search that finds no set \emph{exhaustive} only if it is complete, runs in exact arithmetic
(or its floating-point run was repeated in exact arithmetic by an independent program on the same case), and every
reduction it uses is a Lean theorem, a published result or was examined in a recorded independent review. Each searched
case gets one of two labels:
\begin{description}
\item[E] an exhaustive computer search finds none; not checked in Lean;
\item[N] our search found none, but we have no proof that none exists.
\end{description}
No case of either kind counts as settled in this paper.

\begin{table}[ht]\small
\caption{Our searches on the open cases, by outcome.}\label{tab:searches}
\begin{tabular}{@{}lp{0.52\textwidth}rr@{}}
\toprule
Label & Outcome & Cases & $\gcd(v,n)=1$\\
\midrule
E & an exhaustive search finds none & \openSearchExh & \openSearchExhCoprime\\
N & a complete search finds none, but in floating point only or with a reduction not checked & \openSearchNoProof & \openSearchNoProofCoprime\\
N & searches stopped at a time or node limit, or searches for a set that found none & \openSearchCut & \openSearchCutCoprime\\
-- & not searched & \openSearchNever & \openSearchNeverCoprime\\
\bottomrule
\end{tabular}
\end{table}

For the cases labelled E we estimated the kernel time a Lean certificate of the search would need: at most
\openCertSmallHours~hour for \openExhCertSmall{} cases, up to \openCertLargeHours~hours for \openExhCertMid, more than
\openCertLargeHours~hours for \openExhCertLarge, not measured for \openExhCertUnmeasured. We have not built these
certificates. As a check against the sets of Johnson's dataset~\cite{johnson-sds}: it has a set for
\openSearchExhJohnsonSet{} of the cases labelled E and for \openSearchNoProofJohnsonSet{} of those where a complete
search found none, and it has one for \openSearchCutJohnsonSet{} of the cases of the third row and
\openSearchNeverJohnsonSet{} of those we never searched. Every search and its label, per case, is in the
repository~\repo{} (\texttt{papers/P2/data/open/}).
```

B2. The worked case's run log and the details dropped from the example (B.3; Mt5):

`sections/census.tex` l. 392-395:

```latex
\subsubsection*{A worked case}\label{sec:open-worked}
The smallest open case, $(\wkV,\wkK,\wkLam)$ in $G = \wkGroup$, shows where each tool stops. Here $n = \wkN$ is prime
and $s^2 = n+\lambda v = \wkSsq$, so $s = \pm\wkS$; for $s = \wkS$ the set has \wkPlus{} entries $+1$ and \wkMinus{}
entries $-1$. The exponent of $G$ is $e = \wkExp$, and $\gcd(v,n) = 1$.
```

(dropped: "$s^2 = n+\lambda v = \wkSsq$, so $s = \pm\wkS$; for $s = \wkS$ the set has \wkPlus{} entries $+1$ and
\wkMinus{} entries $-1$")

`sections/census.tex` l. 397-401:

```latex
\emph{Multipliers.} Since $\wkN\equiv1\pmod{\wkExp}$, the group $M$ of Corollary~\ref{thm:mcfarland} is trivial, and every
orbit search runs on all \wkOrbits{} elements of $G$.

\emph{Self-conjugacy.} For the same reason $\langle\wkN\rangle$ is trivial modulo \wkDivisors: $\wkN$ is self-conjugate
modulo no divisor $w>2$ of $e$, and it splits completely in $\mathbb{Q}(\zeta_{\wkExp})$, into \wkSplit{} prime ideals.
```

(dropped: "every orbit search runs on all \wkOrbits{} elements of $G$"; "it splits completely in
$\mathbb{Q}(\zeta_{\wkExp})$, into \wkSplit{} prime ideals")

`sections/census.tex` l. 409-425:

```latex
\emph{Quotients.} Integer vectors with the properties of Result~\ref{lem:contraction} exist on every quotient we
enumerated: \wkImgThree{} on $\wkQuotThree$ (fibres of size \wkFibThree; for instance $\wkExThree$), \wkImgFive{} on
$\wkQuotFive$ (fibres of size \wkFibFive) and \wkImgNine{} on $\wkQuotNine$ (fibres of size \wkFibNine). The line
identity of Lemma~\ref{thm:ils} on $\wkQuotNine$ holds for the line images of any of them, so it cannot exclude the
case either. Our implementations of the tests of Table~\ref{tab:reach}, run on this case, find no contradiction.

\emph{Searches on $G$.} What is left is a search on $G$ itself. The exhaustive search that settles the smallest cases,
a contraction followed by a lift coset by coset, has not finished at this order without a multiplier to reduce it. A
search through the mod-$\wkN$ branch tree of Corollary~\ref{thm:modq} with lattice closing was stopped \wkCutRuns{} times
at its time limit, the longest run after \wkCutSeconds~s and $\wkCutNodes$ nodes. The same engine with a spectral
metric ($\wkMetricNodes$ nodes), and a spectral decision over all quotients of $G$ in the manner of Baumert
(\wkSpecLattices{} lattices of rank \wkSpecRank, \wkSpecSeconds~s), both report none, but both in floating point and
neither repeated in exact arithmetic: our search found none, but we have no proof that none exists. A Lean certificate
along the spectral route would need about \wkCertHours~hours of kernel time, but the spectral decision is a Lean
theorem only on cyclic groups, and $G$ is not cyclic. Its twin $(\wkV,\wkTwinK,\wkTwinLam)$, in the same group and with
the same $n$, has the same multiplier and self-conjugacy structure and is open as well. Johnson's
dataset~\cite{johnson-sds} claims for both that no set exists, with no public evidence (Table~\ref{tab:smallest}).
```

(dropped: the fibre sizes and the example vector of "Quotients"; all of "Searches on G" except "our searches are not
exhaustive" and "our form of Baumert's spectral method needs G cyclic"; the twin "has the same multiplier and
self-conjugacy structure and is open as well" became "has the same structure and is not settled either".)

B3. Baumert's method (B.1, WP1.2):

(the last two sentences of C1 below, `census.tex` l. 114-116: "One search has its row in Section~\ref{sec:family6} there: ... and Lean checks its certificate in \zrows{Z76} cases.")
ef{sec:family6} there: … and Lean checks its certificate in zrows{Z76} cases.")

B4. The (4606,1536,512) search: dropped from the text "(\landerCandidates{} candidates …)", the BJL citation
"By the contracted multiplier theorem~\cite[Cor.~VI.5.13]{bjl}" (support audit: no record for BJL Cor. VI.5.13;
Corollary `thm:contracted` covers it), "not checked in Lean. The search is ours." Experiment E23, review R114. App. B
should name the search (three engines, 9 orbits of 2 on Z_7 x Z_47, 4,240 candidates) since 10.6 points there.

`sections/census.tex` l. 520-528:

```latex
\subsubsection*{A difference set with $n = 1024$}
Gordon's table of difference sets~\cite{gordon-ds-db} lists the parameters $(4606,1536,512)$ as excluded in the cyclic
group and as open in $\mathbb{Z}_7\times\mathbb{Z}_{658}\cong\mathbb{Z}_2\times\mathbb{Z}_7^2\times\mathbb{Z}_{47}$. They
are the case $t = 5$ of the second family of Leung, Ma and Schmidt~\cite[Thm.~1.3(ii)]{lms10}. We pass to the complementary
difference set, with parameters $(4606,3070,2046)$ and the same $n$. By the contracted multiplier theorem~\cite[Cor.~VI.5.13]{bjl} (Corollary~\ref{thm:contracted}), $2$ is a multiplier of the contraction to
$G/\mathbb{Z}_2$, so the contraction of a translate to $\mathbb{Z}_7\times\mathbb{Z}_{47}$ is an integer solution of
the equations of Result~\ref{lem:contraction} that is fixed by $2$. An exhaustive computer search over the
\landerOrbits{} orbits of $2$ (\landerCandidates{} candidates, in \landerPrograms{} independent programs) finds none; not
checked in Lean. The search is ours.
```

B5. The search-method paragraph of "The sets found" (B.2 per the appBC order):

`sections/constructions.tex` l. 294-315:

```latex
\subsection{The sets found}\label{sec:setsfound}

Table~\ref{tab:methods} counts our sets by the method that produced the stored set; a set found by several methods
counts once, and the column ``Found'' counts every set a method produced. Lean checks the sets, not the methods. The
search methods are the following.

A \emph{transfer} lifts a set on a group with a cyclic quotient to another group with the same quotient, fibre by fibre,
and checks the result (Section~\ref{sec:transfer}): through a quotient of order $2$ for \excount{transferTwo}{} sets,
which is Dillon's trick~\cite{dillon85}, of order $3$ for \excount{transferThree}{} and of order $4$ for
\excount{transferFour}{}; \excount{transferNoncyclic}{} sets come through a non-cyclic quotient, and
\excount{transferSeven}{} are Hagita and Schmidt's folding~\cite[Thm.~4.6]{hagita-schmidt} of our sets on
$\mathbb{Z}_7\times\mathbb{Z}_{49}$. The \emph{signed building sets} are those of Example~\ref{ex:twins}. An \emph{orbit
set} prescribes an automorphism group and searches the unions of its orbits whose spectrum has absolute value $\sqrt n$,
meeting in the middle, as in Gordon's searches~\cite[\S5]{gordon}; the \emph{search on the orbits of a multiplier group} is
its special case with a group of numerical multipliers. A \emph{channel join} runs the join~\eqref{eq:join} as a search
for sets instead of an exclusion. The \emph{norm-equation lists} solve $\alpha\bar\alpha = n$ in the cyclotomic integers for
each character value and decide the set by its spectrum. \emph{Block structures} assemble a set from fibres on the cosets
of a subgroup with prescribed character values, from block libraries, line and cylinder families, block switching or an
integer program. \emph{Exhaustive search} runs to the first set, \emph{spectral annealing} minimizes the spread of
$|\hat D|^2$, and \emph{iterated projections} alternate between flat spectra and signed sets of weight $k$. The last
\excount{weighprod}{}, \excount{inertia}{} and \excount{fibre}{} sets come from a product with a weighing element or a coset
switch, an inertia-descent ansatz on a circulant weighing matrix, and a transfer of fibres to another complement.
```

### C. Appendix C.1 (The criteria by family)

C1. The credit/validation paragraph (with the support audit's flag, item 51):

`sections/census.tex` l. 107-116:

```latex
Of the \ourNone{} cases without a set, \sieveByScan{} are credited through a complete test, \sieveScanEarlier{} of them
in a family before that of their Lean certificate, and \sieveLeanOnly{} through their certificate alone, in
\sieveLeanUntested{} of these because the criterion is such a search. A case's Lean theorem is always that of
its own certificate; the credit and the reach are computed and not checked in Lean. Each test reproduces every case that
its criterion settles in Lean, with one exception marked in Table~\ref{tab:reach}, and rules out none of the
\tableExists{} cases
that have a signed difference set. Table~\ref{tab:reach} in Appendix~\ref{app:reach} lists every criterion with the
cases it settles, the cases credited to it, and its reach. One search has its row in Section~\ref{sec:family6} there:
on cyclic groups, Baumert's spectral method~\cite{baumert} decides existence level by level over the divisors of $v$;
we use it as a search (Appendix~\ref{app:searches}), and Lean checks its certificate in \zrows{Z76} cases.
```

C2. Overlap details dropped: "followed by a prime dividing $n$ once and descent (\sieveBothPrimeOnceDescent) and by
counting and characters (\sieveBothCountingCharacters). So the order decides the credit of few cases: field descent and
multipliers lose \sieveEarlierDescent{} cases of their reach to earlier families, and no other family loses more than
\sieveEarlierCharacters." and "and none by more" (`census.tex` l. 98-103). The "All" row of `tab:overlap`
(`\ourRows`, `\sieveOnlyOne`) is in the text.

C3. The band table of the open cases by v (C.1 or with `fig:open` in the Introduction; dropped for the budget):

`sections/census.tex` l. 264-276:

```latex
All open cases have $v\le\openVmax$; by order
they are distributed as follows.

\begin{center}\small
\begin{tabular}{@{}lrrrrr@{}}
\toprule
$v$ & $<100$ & $100$--$199$ & $200$--$299$ & $300$--$399$ & $400$--$499$\\
\midrule
open here & \openBandA & \openBandB & \openBandC & \openBandD & \openBandE\\
open in every source & \unionOpenBandA & \unionOpenBandB & \unionOpenBandC & \unionOpenBandD & \unionOpenBandE\\
\bottomrule
\end{tabular}
\end{center}
```

### D. Appendix C.5 (Other tables)

D1. "Other tables: computational proofs" with Table `tab:crosstables` (10.6 keeps three sentences):

`sections/census.tex` l. 471-518:

```latex
\subsubsection*{Other tables: computational proofs}
The following exclusions are \emph{computational proofs} in this sense: the criterion is a Lean theorem, and that its
hypotheses hold for the entry was checked by two independent programs; the entry itself is not checked in Lean. The
first program wraps the generators that write our Lean certificates; the second was written from the Lean statements
without the code of the first, and implements only part of the criteria. The tables are: the group-developed weighing
matrices on abelian groups of order below $100$ of Arasu and Hollon~\cite[Table~14]{arasu-hollon}, without the entries
that Tan settles~\cite[Table~4]{tan}; Gordon's table of circulant weighing matrices~\cite{gordon-cw-db}; Gordon's table
of difference sets~\cite{gordon-ds-db}, for $v\le\xt{t4.vmax}$; and the same table through the fold, for its groups
$\mathbb{Z}_2\times H$. Neither program rules out an entry that the tables list as existing: this was checked on
\xt{all.py.rows.exists} such entries by the first program and on \xt{all.rs.rows.exists} by the second.

\begin{table}[ht]\small
\caption{Open entries of other tables that our criteria exclude: computational proofs (both programs), and the
entries that only one program excludes, which we give as counts only.}\label{tab:crosstables}
\begin{tabular}{@{}p{0.44\textwidth}rrrr@{}}
\toprule
Table & Open entries & Both programs & First only & Second only\\
\midrule
Weighing matrices, abelian groups~\cite{arasu-hollon,tan} & \xt{t1.rows.open} & \xt{t1.both} & \xt{t1.pyOnly} & \xt{t1.rsOnly}\\
Circulant weighing matrices~\cite{gordon-cw-db} & \xt{t2.rows.open} & \xt{t2.both} & \xt{t2.pyOnly} & \xt{t2.rsOnly}\\
Difference sets~\cite{gordon-ds-db}, $v\le\xt{t4.vmax}$ & \xt{t4.rows.open} & \xt{t4.both} & \xt{t4.pyOnly} & \xt{t4.rsOnly}\\
Difference sets in $\mathbb{Z}_2\times H$, folded & \xt{t5.rows.open} & \xt{t5.both} & \xt{t5.pyOnly} & \xt{t5.rsOnly}\\
\midrule
Total & & \xt{all.both} & \xt{all.pyOnly} & \xt{all.rsOnly}\\
\bottomrule
\end{tabular}
\end{table}

Table~\ref{tab:crosstables} gives the counts; Gordon's tables are those of 12 November 2026, and an entry of the last
row is a folded parameter set and group, behind which stands one open entry of the difference set table. The entries that only
the first program excludes rest on criteria that the second does not implement, and those that only the second
excludes on criteria or entries that the first did not finish.

Most of these exclusions are corrections to the tables by published theorems, not new results. Turyn's self-conjugacy
theorem~\cite{turyn}, applied to a quotient of the group, gives \xt{all.py.turyn} of the entries (\xt{t1.py.turyn},
\xt{t2.py.turyn}, \xt{t4.py.turyn} and \xt{t5.py.turyn} in the four tables); for example the cell of weight $36$ on
$\mathbb{Z}_2^2\times\mathbb{Z}_{17}$ in~\cite{arasu-hollon} and the difference sets $(416,166,66)$ in
$\mathbb{Z}_2^2\times\mathbb{Z}_{104}$. The bound for weighing matrices of odd order of Geramita, Geramita and Seberry
Wallis (see~\cite[\S2]{wallis-whiteman}), of which Theorem~\ref{thm:parity} is the signed form, excludes
\xt{r112.oddOrder} circulant weighing matrices, among them $\mathrm{CW}(155,12)$, and the multiplier theorem of
Arasu, Gordon and Zhang~\cite[Thm.~4.1]{agz} with the sizes of the orbits excludes \xt{r112.orbitCount}, among them
$\mathrm{CW}(167,12)$. For the other entries we have not determined, entry by entry,
whether a published theorem gives them, and we claim none as a new result. A review of the first program rederived
about \xt{r112.rederived} of its exclusions independently and found \xt{r112.errors} errors. The entries, the criterion
and certificate for each, and both programs are in the repository (experiments E20 and E21).

On the entries of the difference set table with $v>\xt{t4.vmax}$ only the second program ran. It excludes
\xt{t4.rs.hitsLarge} of them; this is the output of one program, not independently checked and not checked in Lean.
```

### E. Section 11.5 (Limitations): sentences on what was not done (Vo5)

- "For \openRuleFires{} of them our implementation of a criterion that Lean proves reports a certificate, and for
  \openLeanOutside{} more a Lean file for the case exists that is not yet part of the library; they are open here until
  the library has them." (`census.tex` l. 279-281; Cv15: the 52 + 3 in-progress cases are omitted from §10.)
- "We have not built these certificates." (kernel-time estimates, l. 376-377)
- "No case of either kind counts as settled in this paper." (l. 358; 10.5 keeps "none of them counts as settled here")
- Worked case: "has not finished at this order without a multiplier to reduce it"; "both in floating point and neither
  repeated in exact arithmetic: our search found none, but we have no proof that none exists"; "the spectral decision
  is a Lean theorem only on cyclic groups, and $G$ is not cyclic" (l. 415-423).
- Remark 9.2: "(computed, not checked in Lean; in \localGlobalUnreviewed{} of these cases the computation rests on a
  program that was not reviewed)"; "for the others our line search found no solution, but we have no proof that none
  exists" (l. 444-451).
- Cross tables: "the entry itself is not checked in Lean"; "the second … implements only part of the criteria"; "For
  the other entries we have not determined, entry by entry, whether a published theorem gives them, and we claim none
  as a new result"; "On the entries of the difference set table with $v>\xt{t4.vmax}$ only the second program ran. It
  excludes \xt{t4.rs.hitsLarge} of them; this is the output of one program, not independently checked and not checked
  in Lean." (l. 472-518)
- DS(4606): "not checked in Lean. The search is ours." (l. 527-528)
- Kept in my text (no action): "which we have not compiled", "which we have not run" (10.5 classes);
  "Proposition `rem:c7c49`, which is not formalized" (10.5).

### F. Section 12 (Open problems)

"Section~\ref{sec:problems} lists open problems that these cases raise." (l. 458) dropped; Section 12 refers to
`sec:open` itself.

### G. Dropped, the reader has it elsewhere (no destination needed; listed so nothing is lost silently)

- Old opening (pointer list, l. 7-11).
- "Signed difference sets were introduced by Gordon~\cite{gordon}; they contain the difference sets and the
  group-developed weighing matrices (Section~\ref{sec:beside})." (l. 15-16; Section 2 and 10.6 have it.)
- "(file \texttt{sds.json} at commit \texttt{e3bf810}, …)", "(commit \texttt{0363d5b}, …)" (in `refs.bib`; Cv11).
- He and Wu's "with four general obstructions and three constructions" (l. 26; the Introduction has it, Cv23).
- Normalizations (l. 33-36): "We take $s = \sum_xD(x)\ge0$, replacing $D$ by $-D$; we may replace $D$ by a translate
  (Result~\ref{lem:translate})" (Section 2.2 says it after Result `lem:translate`); "so that the group
  $\mathbb{Z}_5\times\mathbb{Z}_{95}$ of version~1.2 and the group $\mathbb{Z}_5^2\times\mathbb{Z}_{19}$ of
  version~2.0 are the same case"; "How a case becomes a Lean statement is described in Section~\ref{sec:method}."
  (replaced by the definition of "settle").
- The credit rule's "Sections~3-8 say, after each result, how many cases it settles" (no longer true; s03 report) and
  "The order is from cheap to expensive, so it is also a procedure for a given case … run the tests in this order and
  stop at the first that decides." (U9).
- The enumerate of the seven families' tests (l. 48-68): the theory sections have each.
- "Which tests to run first" (l. 129-136): cost claims without timing data (U9); its only-it counts are in
  `tab:overlap`.
- "We compare the table and our results with the published literature and with every other public source we know that
  decides cases." (l. 140-141).
- Types: the median numbers of orbits (`\opentype{TrivialMult}{orbits}`, `\opentype{NoSelfConj}{orbits}`,
  `\opentype{SelfConjEven}{orbits}`) and the phrases "Every orbit search then runs on all of $G$", "so the
  self-conjugacy results give no condition", "This is the type with the most cases open in every source" (kept as "the
  type with the most open cases").
- "Table~\ref{tab:smallest} lists the smallest open cases with their type, the label of our search and what other
  sources claim for them." (now the caption).
- Remark 9.2 (a)'s justification and counts: "If $K_1\cap K_2\neq0$, a valid vector on $G/(K_1\cap K_2)$ contracts to
  such a pair, so the pair passes whenever that single quotient has a valid vector; if $K_1+K_2 = G$, the two vectors
  share only their sum $s$." "On a cyclic group of order $p$, $p^2$ or $pq$ and on $\mathbb{Z}_p^2$, with $p$, $q$
  primes, there is no such pair; \openNoPairGroups{} of the open cases are on such groups." (b): "also with the
  congruences of Corollary~\ref{thm:ma} and Proposition~\ref{prop:divided} added. Every pair passes: in
  \localGlobalByLemma{} cases by (a), and in the other \localGlobalByWitness{} by an explicit pair of vectors"; the
  planes: "exclude each of the \localGlobalPlanes{} cases on a group $\mathbb{Z}_p^2$ among them,
  \localGlobalPlanesLean{} of them in Lean". (Possible home: App. A, or nowhere.)
- The structure of our sets (Section 7, which already counts over `\exStored`, or App. C.2):

`sections/constructions.tex` l. 363-370:

```latex
\emph{The structure of our sets.} The following is computed from our \exStored{} stored sets (the \exSets{} less the
\excount{transferSeven}{} folded ones) and is not checked in Lean; Lean checks only that each is a signed difference set.
All \exSigned{} are genuinely signed: they have $\lambda>0$ and both signs. Both signs are forced by the parameters, since
none of the \exTriples{} triples satisfies $k(k-1) = \lambda(v-1)$, so none admits a difference set or its negative. Most have no symmetry: with a \emph{numerical multiplier} of $D$ a $t$ prime to $v$ such that
$D^{(t)} = \pm[g]D$ for some $g\in G$, \exMTrivial{} of the \exStored{} sets have only the trivial numerical multiplier,
and \exNoFeature{} show none of the structures we tested for (a nontrivial multiplier, a difference set or partial
difference set as the part of one sign, a support that is a union of cosets of a subgroup or the complement of one
coset). The counts for the multiplier theorems and for the multiplier $-1$ are in Section~\ref{sec:multipliers}.
```

  (10.3 keeps "All have λ > 0 and both signs, which the parameters force …".)
- Example `ex:n49` (`constructions.tex` l. 350-361): mapped to s09 (`fix-map.tsv`), not in my file.
- The first lines of "The sets found" ("Lean checks the sets, not the methods. The search methods are the following.")
  became "each set is verified formally" and the pointer to App. B.
- Lean names removed: `Tests.n63320_not_hasSDS` ((475,241,120) in Z_475), `HasDS.hasSDS_fold` (Lemma `rem:fold`).

## 4. Edits needed in files I may not touch; bibliography; numbers without a macro

- `refs.bib`: two new entries for the R125 sentence, data from `reviews/R125.md`:
  `panasenko-shalaginov`: Panasenko, D. and Shalaginov, L., "Classification of divisible design graphs with at most 39
  vertices", J. Combin. Des. 30 (2022), arXiv:2109.12805 (pages/DOI to be filled from the journal);
  `goryainov-shalaginov`: Goryainov, S. V. and Shalaginov, L. V., "Cayley-Deza graphs with fewer than 60 vertices",
  Sib. Èlektron. Mat. Izv. 11 (2014) 268-310, https://mathnet.ru/eng/semr487. R125 read GS14's abstract and database,
  not its full text (part 5 point 6).
- `main.tex`: `\input{sections/new/census}` in place of `sections/census` when the section is accepted.
- `sections/census.tex`: replaced as a whole by the new file (no other file inputs parts of it). The tables that leave
  (`tab:state` l. 191-221, `tab:searches` l. 360-372, `tab:crosstables` l. 482-497) must reach the appendix files
  before the old file goes (the appBC writer reads them from the tag `signed-difference-sets/P2-pre-fix`).
- `sections/constructions.tex` (s09's new file): must not keep `\label{sec:setsfound}` (it is here now), nor
  `\input{build/existence-methods}` (here); `existence-credits` goes to App. C.3.
- `sec:open-search`: kept here as an anchor so that `data.tex` l. 78, 85 and `method.tex` l. 47, 126 resolve. When
  App. B.3 defines E/N, move the label there and delete it from my 10.5 (one file only), or point those four places to
  `app:searches`.
- `sections/data.tex` l. 88 refers to `tab:searches`: it resolves once App. B.3 carries the table.
- `figures/sieve.tex` / `figures.py` / `sieve.py`: the bar labels (`build/fig-sieve.dat`) carry the old section
  numbers: "§6 Field descent and multipliers" -> "§§6-7 Field descent and multipliers", "§7 Lines and channels" ->
  "§8", "App. C Direct search" -> "App. B", "§8 Constructions" -> "§9"; the bottom bar "Open after this paper" and the
  legend "open after this paper" -> "not settled here" (Cv15); the caption "down to the \stillOpen{} open after this
  paper" -> "not settled here", and "Each case we settle counts for the first family, in section order, that settles
  it, with the direct searches before the constructions" repeats 10.2 (could shrink to what is shown). The same old
  numbers are in `build/sieve.tex`'s `\sieveTable` (not used by my section).
- `build/existence-methods.tex` (existence.py): caption "Our sets, by the method that produced the stored set." ->
  "The new sets, by method" (Cv27 "stored"); note "the update of Gordon's repository of 2026-11-12" -> "version 2.0 of
  Gordon's table" (Cv11 date style); "(general theorems in Lean)" and "(Lean checks each set)" in the group rows are
  Lean remarks in a table (Cv12).
- `build/tab-smallest-open.tex` (census.py): the column "Claimed by" cites `johnson-sds` in every row; "Lean" in the
  last two rows means "formal proof elsewhere" (Cv15 wording). Its width: fixed here with `\tabcolsep`; the script could
  narrow the last column instead.
- `sections/introduction.tex`: Cv36 needs the He-Wu count's note ("our count of the cases of version 1.2 that their
  results decide") at its first mention; l. 27 "\stillOpen{} cases remain open (Section~\ref{sec:open})" -> "are not
  settled here" (Cv15); the related-work paragraph takes part 3 A.
- `sections/problems.tex`: "the open cases of Section~\ref{sec:open}" (l. 6, 14, 33, 36, 40) -> "the cases not settled
  here" where the 3,098 are meant (Cv15: "open" = `\unionOpen` only).
- `sections/method.tex` (s11): its "Three labels" paragraph points to `sec:open-search` and `sec:dscw`; the definition
  of "computational proof" is no longer printed in §10 (10.6 says it in words: "the criterion is formalized, and two
  independent programs checked its hypotheses for the entry").
- Lean index (`appendix.py`): `Tests.n63320_not_hasSDS` for the (475,241,120) correction if index rows are kept for
  table corrections.
- Numbers without a macro: none typed as a count. Typed and kept from the frozen text: parameter sets and groups
  ((475,241,120), (49,33,4), (361,145,8), n = 196, (4606,1536,512), (4606,3070,2046), t = 5, the corrections table),
  "order below 100" (Arasu-Hollon's range), the version dates. Typed from R125's decided sentence: 39 and 60 (vertex
  bounds of the cited enumerations), "three parameter sets", "two graphs", 32, (32,15,6,7,4,8), (32,17,8,9,4,8),
  (32,15,6,7), (32,17,8,9), "order 8" — literature facts, not our data. Sentences left out for lack of a macro: WP1.12
  (existence frontier: "open cases in p-groups with n a power of p"; needs an `opencases.py` macro); the 4ndrxxs
  sub-class (R130; needs a `census.py` macro); the 3-case difference to He and Wu's own count (I6).

## 5. Points of judgment and doubts

1. **Johnson's dataset is cited twice in the text.** 10.2: "\johnsonCertified{} by sets of Johnson's
   dataset~\cite{johnson-sds}, which we verify formally" (the source of the sets must be named); 10.5: "all
   \openBelowUnionMin{} cases not settled here with v < \unionOpenMinV{} are claimed as decided in~\cite{johnson-sds}"
   (frozen). Both are statements of fact about the counts, not a discussion; the sources table explains the source. If
   the user wants no non-archival citation in the body, the second can become "in another public source".
2. **"Open" vs "not settled here".** Section headings and the text use "not settled here" for the `\stillOpen`; "open"
   only for `\unionOpen` and in `tab:opentypes`'s column "Open" (= open in every source) and "the type with the most
   open cases" (= the most cases open in every source: TwoPrimes has `\opentype{TwoPrimes}{union}` = 306, the largest
   of the column).
3. **Johnson's sets counted as "decided elsewhere".** As frozen (`\ifJohnsonCertified` true): the 232 are formally
   verified here but not counted among ours. The sentence keeps both states of the switch.
4. **Lower and upper bounds in `tab:overlap`.** The frozen text says the overlap is a lower bound because some
   criteria have no test over the table. By the same reason the column "Settles" (old "Reach") is a lower bound and
   "Alone" (old "Only it") is an upper bound. I kept the frozen claim ("the overlaps are lower bounds") and did not add
   the upper-bound statement for "Alone" (a claim the frozen text does not make). The main session may want it.
5. **Remark 9.2 (a) without its justification.** The sentence "such a pair can exclude a case that no single quotient
   excludes only if K1 ∩ K2 = 0 and K1 + K2 ≠ G" now stands without the two-line argument (part 3 G) and is not
   formalized (on list L). It is explanatory, settles no case, and is not a numbered statement; if the user wants the
   argument back it costs about 35 words (cut "and on \localGlobalCases{} cases …" or something from part 6 instead).
6. **R125 sentence.** Printed with R125's wording, except "An independent exhaustive search of ours (not checked in
   Lean)" -> "An independent exhaustive computer search" (Cv13 form). R125 notes: GS14's full text was not opened (its
   abstract and database were); "if the researcher prefers not to rely on GS14's completeness for 'no Cayley graph',
   drop that sentence". The search is experiment E36 (two engines). There is no App. B pointer, because App. B's order
   does not mention E36. The sentence is about divisible design graphs, not difference sets or weighing matrices; it
   stands at the end of 10.6 as decided ("§9.5 prints the refuter's sentence").
7. **RDS(469, n, 208, λ) not written.** The work order says to use the decided wording from the item list; neither my
   item list nor any decision file has a wording. `completeness-decisions.md` l. 47 decides "one sentence in §9.5 with
   its true label (Lean if the RDS fold is in Lean, else proved on paper)"; the s9-outline (l. 629) gives the content:
   "RDS(469, n, 208, λ), n = 2, 4, 46, 92, open in Gordon's RDS table; 208 is not a square, so the fold excludes them".
   Not written because (a) the frozen text does not make the claim, (b) whether the RDS fold is formalized is unknown
   to me, (c) no bibliography entry for Gordon's RDS table exists, (d) `findings.md` F24 marks it unreviewed. Needed: a
   wording, the label (dagger or not), the bib entry. Room: about 40 words over budget.
8. **`ex:n49`** (the smallest set, (25,12,1) in Z_5^2) is in my frozen range but mapped to s09; s09's order says lines
   294-end are not theirs. If s09 did not take it, it is lost: the main session should decide (it would cost about 120
   words here).
9. **10.3's "All have λ > 0".** The frozen "All \exSigned{} are genuinely signed: they have λ > 0 and both signs" was
   computed over the `\exStored` = 479 stored sets (not the 2 folded ones). My sentence says it of all `\exSets`
   sets; it holds because it is a property of the parameters: none of the `\exTriples` parameter sets in
   `build/existence-triples.tex` has λ ≤ 0 (checked by reading the table) and none satisfies k(k-1) = λ(v-1)
   (`\exTriplesAdmitDS` = 0). Flag it if the main session prefers the frozen subject.
10. **Corollary `thm:contracted` in place of `thm:mcfarland`** for the contraction to G/U (types, gcd > 1) and in the
    DS(4606) sentence: the frozen text cites `thm:mcfarland` (and BJL) for a contraction; the statement for contractions
    is now Corollary `thm:contracted` (Section 2.4). Same fact, the right label.
11. **M(n,e) notation.** The frozen `M = ∩_{q|n} ⟨q⟩ ≤ (Z/eZ)^×` is replaced by Section 2's set M(n, e) of (2.5),
    e = exp G; "trivial multiplier group" = "M(n,e) is trivial modulo e" (every t ∈ M(n,e) is ≡ 1 mod e). Re-derived:
    t ∈ M(n,e) iff t ≡ q^{f_q} for every prime q | n, i.e. t mod e lies in every ⟨q⟩; so M(n,e) mod e = ∩⟨q⟩.
12. **"The type with the most open cases"** is the frozen "the type with the most cases open in every source".
13. **10.6, other tables:** the frozen definition "computational proof" is no longer a defined term here; the
    sentence says what it means. Gordon's tables' date ("those of 12 November 2026") left with the table (App. C.5).
14. **Page count.** 7 pages standalone against "about five pages with their tables": the figure (moved here from the
    holding block earlier) and the long generated methods table (moved here by the work order) take about 1.2 pages.

## 6. What I would cut next, in order (if the budget must shrink further)

1. The DDG paragraph (113 words) to one sentence, or to the Introduction/open problems: it is about divisible design
   graphs, not about Gordon's table.
2. `tab:opentypes`'s column "Cyclic" (about 20 words of source).
3. The second sentence of the overlap paragraph ("A criterion that is only a search …"), keeping "computed".
4. In the example, the sentence on Theorem `thm:wilbrink` and Theorem `thm:smallexp` (about 25 words).
5. 10.4's version 2.0 paragraph to its first clause and the agreement (about 40 words).
