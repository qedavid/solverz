# Report appBC: Appendix B (Computer searches) and Appendix C (Tables)

**Status 2026-12-04 (round 3 of the clean pass): history.** Every open item here was merged into `drafts/audit/README.md` (2026-12-03) and is done, decided (`drafts/review-decisions.md`) or a step of `drafts/plan.md`; e.g. Johnson's Theorem A is a theorem in Section 7 with its Lean, the doubling reach and RDS(469) paragraphs are written, the validation sentence of C.1 is audit row 1.15.

Outputs: `sections/new/searches.tex`, `sections/new/tables.tex` (2026-12-02). Frozen material read from the tag
`signed-difference-sets/P2-pre-fix`: `sections/data.tex`, `sections/reach.tex`, `sections/census.tex`,
`sections/constructions.tex` l. 294–370; moved-out material from `s09-report.md` (part 6), `s10-report.md` (part 3 A–E),
`s11-report.md` (part 3, "For Appendix B"), `s05-report.md`, `s06-report.md`; `trim-cuts.md` has nothing for B or C.

## 0. Check tool, counts, pages

- B: `python drafts/fix/check_section.py sections/new/searches.tex 14` → `built: build/fix-searches/section.pdf, 4 pages,
  1663 words, 0 overfull lines`; no finding of the mechanical rules, no duplicate label. Of the 1,663 source words,
  `tab:tests` is 381 and `tab:searches` 85, so the text is 1,197 (headings and markup included).
- C: `python drafts/fix/check_section.py sections/new/tables.tex 15` → `built: build/fix-tables/section.pdf, 13 pages,
  800 words, 3 overfull lines`. The 3 overfull lines are all 4.65 pt in `build/reach.tex` (8-column longtable,
  generated; they go when the "Lean name" column goes, see part 4). Hand-written tables 284 words (`tab:state` 199,
  `tab:crosstables` 85), text 516 with headings, `\input` lines and markup (prose about 495).
- Budget reading: I counted B's 1,200 like C's 500, as text beside the tables. Counted with its two hand-written
  tables, B is 1,663: 463 over. What I would cut next is in part 5, point 1.
- Pages looked at (70 dpi): B p. 1–4, C p. 1, 6, 9, 12, 13. Long tables break with repeated heads; no overfull line in
  my text; `tab:tests` has its last column ragged right (the justified column spread "Cor. ??," across the cell).

## 0a. The appendices as written

| Part | Label | What it holds |
|---|---|---|
| B opening | `app:searches`, `app:data` (both on `\section`) | one sentence: the three subsections. |
| B.1 Searches that certify a case | — | the one search (orbit by orbit, running sums, cut, test of the criterion); a search with nothing left proves nonexistence, its tree is the certificate, checked by Lean's kernel in parts; `tab:tests`; `\paragraph{Baumert's method.}` (formalized for cyclic groups only); `\paragraph{Contraction, then lift.}` (credit Gordon §5, AGZ Algorithm 1). |
| B.2 Searches for a set | `app:setsearch` (new) | a set needs no certificate; one clause each for transfer, orbit set, search on the orbits of a multiplier group, channel join, norm-equation lists, block structures, exhaustive search, spectral annealing (simulated annealing), iterated projections, and the four small methods of `tab:methods`; the integer program of the signed building sets (HiGHS); the case analysis behind the signed unions of cyclotomic classes of order 8 (Section 9) and the exhaustive search over non-prime fields. |
| B.3 Searches on the cases not settled here | `app:opensearch` (new) | "exhaustive" defined once; labels E and N defined once; "neither label settles a case"; the one-program caveat for the exactly recomputed lists (R128); `tab:searches`; the kinds of search run; the building-set search for (243,177,96) (label N); the (4606,3070,2046) search (candidates, other programs agree). |
| C opening | `app:tables` (new) | one sentence. |
| C.1 The criteria by family | `app:reach` | order of the rows; the four count columns defined (Settled, Credited, Reach, Only it); validation sentence; "computed, not formally verified" once; `\input{build/reach}`. |
| C.2 The parameters of the new sets | `app:triples` | one sentence with `\exTriplesCyclic`; `\input{build/existence-triples}`. |
| C.3 Sources for the new sets | — | `\exCredited`; FMX the first public record (user's decision); Theorem `thm:rdscomb`(a) and the ProofXiv note's (64,18,2) and (64,46,30) sets, Gokanakonda before on Z_2^6; He–Wu Thm 5.3 does not give the `\exHeWuOther` (64,22,6) sets (exhaustive search for a (64,21,8,6) PDS; Ma 1994 Thm 5.6(b)); `\input{build/existence-credits}`. |
| C.4 Other public sources | — | one paragraph: which sources, their kinds, the AI note (Vo8), what `tab:state` counts, "checked here", proofs not compiled, agreement; `tab:state` (hand-written, revised). |
| C.5 Other tables | — | what "computational proof" means there, one-program entries as counts, Gordon's tables of 12 November 2026, the folded row; `tab:crosstables` (hand-written, revised). |

## 1. Items

### `items-appB.md` (15)

| # | Item | Mark | What was done / what is needed |
|---|---|---|---|
| 1 | `structure-review.md:51` Hd3 | applied | No run-in head over one to three sentences in B; "Searches for a set" is now B.2 with content; the only run-in heads are Baumert's method and Contraction, then lift (one paragraph each, needed: the Lean index names them). "The data file", "Who was first": not in B (part 3). |
| 2 | `:67` Mt4 | applied | "Our searches" is B.3: definitions once, `tab:searches`, the kinds of search, the one-program caveat. Kernel-time estimates out (order: none; part 3 E). The cross-check against Johnson's sets is out (budget; part 3 A, with its macros). §10.5 has the one sentence. |
| 3 | `:75` Mt12 | applied | Baumert's method, contraction then lift, `tab:tests` in B.1; the theory sections already point to `app:searches`. |
| 4 | `:87` Ap2 | applied | B holds searches only; `tab:triples` is C.2. |
| 5 | `:88` Ap3 | applied (in C) | C.1 `tab:reach`, C.2 `tab:triples`, C.3 `tab:credits`, C.4 `tab:state`, C.5 `tab:crosstables`. |
| 6 | `:148` Cv13 | applied | "Exhaustive" and E/N defined once (B.3), in the form "an exhaustive computer search shows …"; no "computed" or "not checked in Lean" tags in B; §11.1 points to B for both kinds. |
| 7 | `:167` Cv22 | applied | No proof here; pointers out of B: `app:tech-characters`, `prob:twins`, `sec:dscw`, `sec:transfer`, `sec:family8`, `ex:twins`, `tab:methods`. |
| 8 | `:177` Cv27 | applied | "Lean's kernel"; search-tree pieces are "parts"; "slice" only in Section 5's sense (rows Slices, $p$-groups); no "reach", "sieve", "row" in B's prose; "lattice closing" → "closed by lattice enumeration"; "spectral decision" → "Baumert's method over the quotients of G"; "certificate" said once with its meaning (the search tree). |
| 9 | `support-audit.md:338` tab:searches | open (evidence) | The text keeps the strict definition and the evidence log's edit 2 sentence on floating-point lists; that each case labelled E is traced to its output is said by §11's availability statement (`e-audit.tsv`), so I cut it here (nothing twice). Whether `e-audit.tsv` closes the audit's flag (E rows resting on a script's classification of search records) I did not check. |
| 10 | `support-audit.md:440` | not applicable | Table header line. |
| 11 | `support-audit.md:442` | applied | WP1.2 (Baumert) and WP1.3 (contraction then lift, credit Gordon §5 / AGZ Algorithm 1) are written; "Masselot first" is a priority statement and left (part 3 A); the "Small cases" row says "(below)", where the credit is. "One engine" kept as "One search answers it for all criteria" (frozen, by design). "Slices" of the search tree are "parts". |
| 12 | `support-audit.md:443` tab:tests | applied | Table kept, label kept; kind words updated (part 2). |
| 13 | `support-audit.md:444` tab:triples | applied (in C) | Generated table; C.2's sentence uses `\exTriplesCyclic`. |
| 14 | `b1-log.md:3` | not applicable | Scope note of step B1. |
| 15 | `b1-log.md:47` | applied | The B1 paragraphs (Baumert C52, contraction C103, open-case searches, building-set search E24) are rewritten into B.1–B.3; `tab:tests` rows kept and updated; labels `app:data`, `app:searches`, `app:triples` kept. |

### `items-appC.md` (15)

| # | Item | Mark | What was done / what is needed |
|---|---|---|---|
| 1 | `structure-review.md:51` Hd3 | applied | No run-in heads in C. "Who was first", "The data file" left (part 3 A, E). |
| 2 | `:67` Mt4 | not applicable | B.3. |
| 3 | `:75` Mt12 | not applicable | B.1. |
| 4 | `:76` Mt13 | open (script) | Drop the "Lean name" column of `tab:reach` and consider dropping "Hypothesis" (`overview.py`, part 4). |
| 5 | `:87` Ap2 | applied | C holds the tables. |
| 6 | `:88` Ap3 | applied | C.1–C.5 as the work order. |
| 7 | `:148` Cv13 | applied | "Computed, not formally verified" once (C.1); "computational proofs" explained in words (C.5), as §11.1 defines them. |
| 8 | `:167` Cv22 | applied | No forward pointer needed by a proof. |
| 9 | `:177` Cv27 | applied in text; open in tables | "Credited", "Reach", "Only it" defined in C.1. The generated tables still say "sieve", "the box", "Rule E/P/W/R/Q/D/T", "Ma at its edge", "Lean certificate" (part 4). |
| 10 | `support-audit.md:348` tab:crosstables | applied | Table and macros kept; caption shortened (Cv18). |
| 11 | `support-audit.md:442` | not applicable | B.1 (see B item 11). |
| 12 | `support-audit.md:444` | applied | `\exTriples` is a macro (caption of the generated table does not print it; §10.3 does). |
| 13 | `support-audit.md:448` | applied | "Computed" once in C.1; the partial scans are the generated note's "* Lower bound: the scan ran out of time on a few cases". |
| 14 | `b1-log.md:3` | not applicable | Scope note. |
| 15 | `b1-log.md:55` | not applicable | Build note of step B1. |

Work-order points beyond the items: every search kind the theory sections send to `app:searches` is findable (part 2,
last table); C.3 states FMX 2016 as first public record (decision "Source check"); C.4 cites the AI-generated sources by
platform/account and title in the bibliography and carries the one neutral note (Vo8); `tab:credits` and
`tab:triples` notes, "Ours" → "New here", one caption style are script work (part 4).

## 2. Statements, labels, tables

No numbered statement in either appendix (none in the frozen material either).

**Labels kept**: `app:searches`, `app:data` (both on B's `\section`; `app:data` still used by `build/reach.tex`),
`app:triples` (C.2), `app:reach` (C.1; was the `\section` of old App. D, now a subsection: "Appendix~\ref{app:reach}"
prints "C.1", which reads right), `tab:tests`, `tab:searches`, `tab:state`, `tab:crosstables`; the generated
`tab:reach`, `tab:triples`, `tab:credits` stay in `build/`.
**New**: `app:tables` (C, from the order), `app:setsearch` (B.2), `app:opensearch` (B.3).
**Gone**: none. **Not here**: `sec:open-search` stays as an anchor in §10.5 (`sections/census.tex` l. 137, inside
`\ref{app:searches}`); it should move to B.3 or its users (`sections/method.tex` none now; old `data.tex`) point to
`app:opensearch` (part 4).

**Tables**

| Label | Where | Source | Changes |
|---|---|---|---|
| `tab:tests` | B.1 | hand-written, frozen `data.tex` l. 17–49 | kind words (Cor. `thm:turyn`, `thm:mcfarland`, `thm:partial`, `thm:ma`, `thm:modq`, `thm:fbound`, `thm:tan`; Lemma `prop:box`, `thm:ils`); "Rule Q" → "Forced cosets" (title of `prop:ruleq`); "box bound" → "interval bound"; "rule D's knapsack and joined columns" → "knapsack of the line signs" ("joined columns" dropped); "line certificates for tomography" → "line tomography: one admissible contraction per line, coupled by (eq:linesum)"; "Second multiplier on G−D" → "Second multiplier"; "Fibre residues, cross-link" → "Fibre residues"; "Lines and blocks" → "Lines"; "Channels and joins" → "Channels"; added names the theory sections point to: "search over the fibre sums bH+εq[h0]" + Thm `thm:rigid` (characters.tex l. 179), "orbit search" (multipliers), "search for the elements w of condition (b), which must be point masses" (was "point-mass check of W/n1"; multipliers.tex l. 88), "divided contraction: search for Z" (characters.tex l. 290), "channels of order 2 and of prime-power order with Tan's multipliers" (lines.tex l. 323), "search for X0 over the orbits of y↦py" (was "X0 search"; lines.tex l. 392); "halved row" → "halved parameters"; "slice-weight search" kept; "\eqref{eq:join}" kept, the separate "(eq:join)" in the statements column dropped (it is in the test column). Last column ragged right. |
| `tab:searches` | B.3 | hand-written, frozen `census.tex` l. 360–372 | caption "Our searches on the open cases, by outcome." → "Searches on the cases not settled here, by outcome." (Cv15); rows unchanged. |
| `tab:reach` | C.1 | `\input{build/reach}` (overview.py) | none (instructions part 4). |
| `tab:triples` | C.2 | `\input{build/existence-triples}` (existence.py) | none (part 4). |
| `tab:credits` | C.3 | `\input{build/existence-credits}` (existence.py, `data/existence/credits.tsv`) | none (part 4). |
| `tab:state` | C.4 | hand-written, frozen `census.tex` l. 191–221 | caption cut to "Public sources that decide cases of Gordon's table." (definitions moved to the C.4 paragraph, Cv18); column "Public" (posting dates) dropped (order: no dates of pushes; the dates are in `refs.bib` and part 3 A); "Ours" → "Settled", "Open here" → "Not settled" (Cv15, Cv20); row names "\cite{proofxiv-a}" → "ProofXiv note~\cite{…}" (Cv9); "This paper (our repository)" → "This paper"; "Lean" → "formal proofs" in Evidence; "Gordon, v.~2.0" → "Gordon, version~2.0"; widths 0.2/0.34 (was 48.9 pt too wide after the header change). |
| `tab:crosstables` | C.5 | hand-written, frozen `census.tex` l. 482–497 | caption → "Open entries of other tables that the criteria exclude." (Cv18; "computational proofs … counts only" is in the text); column "Open entries" → "Open"; first column 0.44 → 0.4 (was 30.3 pt too wide). |

**Search kinds the theory sections point to (`app:searches`) and where B has them**

| Pointer | Found in B as |
|---|---|
| line tomography (lines.tex l. 49) | `tab:tests` row Lines, "line tomography" |
| divided contraction / search for Z (characters.tex l. 290, `prop:divided`) | row Ma's lemma, "divided contraction: search for Z" |
| channels with Tan's multipliers (lines.tex l. 323) | row Channels |
| orbit searches: X0 over y↦py (lines.tex l. 392); multiplier orbits | row Channels "search for X0 …"; row Multipliers "orbit search"; B.3 "orbit searches over the multipliers" |
| condition (b) of `thm:partial` (multipliers.tex l. 88) | row Partial and ramified multipliers |
| search over bH+εq[h0] (characters.tex l. 179, `thm:rigid`) | row Self-conjugacy |
| Baumert's method (fielddescent.tex l. 207; method.tex 11.5) | B.1 paragraph "Baumert's method" |
| search for the building-set pieces (constructions.tex l. 103) | B.2 "signed building sets", integer program |
| signed unions of classes of order 8 (constructions.tex l. 317) | B.2 last paragraph |
| E/N, exhaustive (method.tex 11.1; census.tex l. 137, `tab:smallest`) | B.3 first paragraph |
| search tree in parts (method.tex 11.2) | B.1 first paragraph |
| direct search family (census.tex l. 28, 45) | B.1 "Contraction, then lift" + row Small cases |
| set-search methods (census.tex l. 71) | B.2 |
| (4606,3070,2046) search (census.tex l. 231) | B.3 last paragraph |
| Appendix A pointers (technical.tex l. 7, 288, 385, 493, 779, 879: exact cover per fibre, Lagrangian bound, finite computation, search and interval bound, completeness of channel lists) | `tab:tests` rows Ma's lemma (exact cover), $p$-groups (Lagrangian bound), Field descent, Channels (complete lists) |

## 3. What left the text and must not be lost (by destination)

### A. Introduction (related work) and the sources table

- Frozen `data.tex` l. 73–74 (Contraction, then lift): "The \zrows{Z33} cases, of order at most $36$, were settled
  first in Masselot's census~\cite{masselot}." and "the search as a certificate that Lean checks is ours" (also the
  Baumert one, l. 61: "The method is classical (Baumert~\cite{baumert}); the search as a certificate that Lean checks
  is ours.").
- Frozen `census.tex` l. 376–381 (cross-check against Johnson's sets, cut for the budget; could return to B.3 in one
  sentence of about 40 words): "As a check against the sets of Johnson's dataset~\cite{johnson-sds}: it has a set for
  \openSearchExhJohnsonSet{} of the cases labelled E and for \openSearchNoProofJohnsonSet{} of those where a complete
  search found none, and it has one for \openSearchCutJohnsonSet{} of the cases of the third row and
  \openSearchNeverJohnsonSet{} of those we never searched."
- `tab:state`'s dropped column "Public": Masselot 12 Aug; He and Wu 24 Aug; Gokanakonda 13 Sep; this paper (our
  repository) 5–19 Nov (support audit: R119 says 6 Nov); Gordon v. 2.0 12 Nov; ProofXiv A 16 Nov; ProofXiv B 19 Nov;
  Johnson 25 Nov; 4ndrxxs 28 Nov (all 2026). Its frozen caption: "The public sources that decide cases of Gordon's
  table. Decides: of the \sourceOpen{} cases open in version~1.2. First: the cases we settle for which the source is
  the first public record of the answer. Evidence, with the number of cases: \emph{checked here} means checked by a
  program of ours; the Lean proofs of other sources were not compiled by us." (now in the C.4 paragraph).
- The account of each source (frozen `census.tex` l. 223–239, verbatim in `s10-report.md` part 3 A4): Masselot's
  `\masselotExists`/`\masselotNone`, methods, `\masselotHeWu`; Gokanakonda's `\gokanakondaCertOurs` with the credits
  per criterion (`\gokanakondaTuryn`, `\gokanakondaBox`, `\gokanakondaParity`, `\gokanakondaComplement`); Johnson's
  versions (1.0 of 25 November, 1.1 of 29 November), `\johnsonRows`, `\johnsonCommon` (`\johnsonAgreeNone`,
  `\johnsonAgreeSet`), `\johnsonWeDecideTheyOpen`, `\johnsonOurOpenExists`, `\johnsonSetVerified`, the
  `\ifJohnsonCertified` clause. C.4 keeps only kinds of source, the AI note, "checked here", "not compiled",
  agreement. Not stated in C.4: which version of Johnson's dataset the table counts (the bib entry names 1.1).
- "Who was first" (frozen `census.tex` l. 241–245; `s10-report.md` A5): `\oursFirst`, `\oursFirstPaper`,
  `\stateOnlyOurs`.
- "Gordon's update" (`s10-report.md` A2) and the ProofXiv corrections sentence (A6): not taken here (the s10 report
  sends A2 to the Introduction).
- From "As to priority" and "The parameters" (frozen `constructions.tex` l. 331–350; `s10-report.md` A9): sets first
  posted by Masselot (`\exFirstMasselot`, local search, SAT, quotient search), Gokanakonda (`\exFirstGokanakonda`),
  ProofXiv A (`\exFirstA`, its Table 2, local search), Johnson (`\exFirstJohnson`), none before ours
  (`\exFirstOurs`); "For all other sets we found neither the set nor a signed difference set with these parameters on
  this group in print, apart from these postings, which have further sets of ours found independently; the searches
  are listed in the repository."; Gordon's update deciding `\exGordonDecided` of them (now the † note of the tables);
  the parameters: `\exTriplesElsewhere` with `\exTriplesElsewhereList` (the * note of `tab:triples` marks them),
  `\exTriplesNew` (§10.3 has it), `\exTriplesFirstOurs`, `\exTriplesFirstElsewhere` with the lists
  `\exTriplesFirstMasselotList`, `\exTriplesFirstGokanakondaList`, `\exTriplesFirstAList`, `\exTriplesFirstJohnson`.
- From the credits paragraph: "(\cite[Prop.~4.5]{proofxiv-a} reports the same from an independent search, together
  with the $(64,18,2,6)$ case)"; "a uniform construction of the kind asked for there for the $n = 16$ families" (on
  `thm:rdscomb`(a) and the ProofXiv note's sets).
- From the old building-set paragraph: Johnson claims `\twinsJohnsonClaim` of the `\twinsCases` (243,177,96) cases as
  excluded with no public evidence; `\twinsUnionOpen` is open in every source (`s11-report.md`).

### B. Section 9 / 10 (already there, listed so nothing is lost)

- Frozen "Searches for a set" breakdown of transfers: through quotients of order 2, 3, 4 (`\excount{transferTwo}`,
  `transferThree`, `transferFour`), non-cyclic (`transferNoncyclic`), Hagita–Schmidt folding (`transferSeven`; the
  credit is a row of `tab:credits`); "Dillon's trick" (source check Dl2: Section 9 l. 93–95 now credits Davis–Jedwab
  Thm 2.4 and Dillon §4 at the transfer theorem, so B.2 does not repeat it); the counts `\excount{weighprod}`,
  `inertia`, `fibre` (in `tab:methods`); block-structure details "block libraries, line and cylinder families, block
  switching" (private names, Mt2).
- Frozen building-set paragraph: "On the sums $36$, $36$ and $27$ of the parameters $(243,121,40)$ the same program
  finds building sets on both subgroups, among them one that gives the set on $\mathbb{Z}_3^2\times\mathbb{Z}_{27}$ of
  Example~\ref{ex:twins}." (B.2 says the building sets of the example come from this program; the "both subgroups"
  control is dropped.) "It is recorded as experiment E24 in the repository (\texttt{experiments/E24})."
- Frozen "Searches on the open cases": "Table~\ref{tab:searches} gives the counts, and the file
  \texttt{papers/P2/data/open/searches.tsv} in~\repo{} lists each search with its program, its reductions and its
  label." (file name; §11's availability statement names the folder and `e-audit.tsv`). "The programs of this
  appendix also ran on \openSearched{} of the open cases" (§10.5 has `\openSearched`).
- Evidence-log edit 2's "Each case labelled E is traced to the output of its search (e-audit.tsv)": §11.6 says it.

### C. Section 11 (Limitations) or nowhere

- Kernel-time estimates (frozen `census.tex` l. 374–377): `\openCertSmallHours`, `\openExhCertSmall`,
  `\openExhCertMid`, `\openCertLargeHours`, `\openExhCertLarge`, `\openExhCertUnmeasured`; "We have not built these
  certificates." (The order excludes them from B; they rest on a scratch file, evidence log.)
- `s11-report.md` part 3 "For Appendix B": "Errors of other kinds were found by independent reviews, not by Lean: a
  search program that reported 'none' on inputs outside its hypotheses, and integer programs decided in floating
  point. The definition of an exhaustive search (exact arithmetic, reviewed reductions) answers them." Not taken
  (budget; about 40 words; the support audit wants the reviews named, which would print project IDs).
- The worked case's run log (`s10-report.md` B2): not taken (order: no node counts, no times).
- The frozen Lean names `CyclicSearch.not_hasSDS_of_cycSearch`, `LiftSearch.not_hasSDS_of_lift` and the counts
  `\zrows{Z76}`, `\zrows{Z33}`: the index (App. D) and `tab:reach` have them.

### D. Appendix C.1 material from §10 (s10 report C1, C3)

- Not taken (budget): "Of the \ourNone{} cases without a set, \sieveByScan{} are credited through a complete test,
  \sieveScanEarlier{} of them in a family before that of their Lean certificate, and \sieveLeanOnly{} through their
  certificate alone, in \sieveLeanUntested{} of these because the criterion is such a search." (about 40 words; the
  first sentence to add back if C may grow).
- The band table of the open cases by v (s10 C3): not taken (no destination in my order; Introduction with `fig:open`
  or nowhere).

## 4. Edits needed in files I may not touch

**Scripts, per generated table**
- `overview.py` → `build/reach.tex` (`tab:reach`): drop the column "Lean name" (Mt13, Ap4, Cv20; also removes the
  4.65 pt overfull alignment); consider dropping "Hypothesis"; caption "The criteria by family: the cases each settles,
  the cases the sieve credits to it, and its reach." → "The criteria by family." (Cv18, Cv27); note: drop the column
  definitions (C.1's text has them), keep "---", "$^*$" and "$^\dagger$"; "Lean certificate" → "formal proof"; the
  note's "Reproduces 89 of its 95 cases" types two numbers (macro needed); family head "Appendix~\ref{app:data}:
  direct search" → "Appendix~\ref{app:searches}: direct search" (same target; one label in use); row names with
  project words: "Rule E/P/W/R/Q/D/T" → the statements' titles (`prop:ruleq` is "forced cosets"), "Box bound" →
  "Interval bound", "in the box", "the box's setting" → "in the interval $[-c,c]$", "Ma at its edge" → the title of
  `prop:maedge` ("the divisibility $p\mid\lambda c$"), "Cube rule" → the title of `thm:cube`; the row "Baumert's
  spectral search" → "Baumert's method" (the name in B and §11.5). If the count columns are renamed to match §10's
  `tab:overlap` ("Settles", "Alone"), change the four names in C.1's sentence in the same commit (part 5, point 4).
- `existence.py` → `build/existence-credits.tex` (`tab:credits`): caption "Known constructions and frameworks behind
  our sets, and our part." → "Constructions in print behind the new sets." (Cv18); column "Ours" → "New here" (Cv20;
  C.3's text says "what is new here"); note "Also decided by the update of Gordon's repository of 2026-11-12" → "Also
  decided by version 2.0 of Gordon's table (12 November 2026)" (Cv11); "Every set is checked in Lean as a set." →
  "Every set is verified formally." or out (Cv12).
- `data/existence/credits.tsv`: row `building-sets` per source check D4 (covering extended building sets,
  Davis–Jedwab pp. 22–23, Thm 2.4, signed, (a,m,h) = (36,9,3)); row `singer-projection` per X1 (append the FMX §4.3
  series, "found independently"); a row for (79,61,38) in Z_79 (N1164) per X2 (FMX Table 1, row (23,3,79)); row `fmx`
  stays; rows with "(also~\cite[Prop.~4.6]{proofxiv-a}, which lists …)" → "the ProofXiv note~\cite{…}" (Cv9);
  `Theorem~\ref{thm:rdscomb}(1)` → `(a)` (l. 13, twice; s09 report); "published first", "posted first" wording in the
  Gokanakonda and building-set rows (Cv25: neutral "first public record: …" or into the Introduction).
- `census.py` / `existence.py` first-public data (decision "Source check"): FMX 2016 first for N1164 (79,61,38), N3486
  and N11650 (127,109,90), (217,193,168), N44153 (399,313,192), and the seven FMX sets now marked "johnson"; this
  changes `\oursFirst`, `\johnsonFirst`, `\gordonVtwoFirst`, `\exFirstOurs`, `\exFirstJohnson`, and the "First"
  column of `tab:state`. C.3's text already states the decision.
- `existence.py` → `build/existence-triples.tex` (`tab:triples`): caption "The parameters of our sets, with the
  groups we have a set in." → "Parameters of the new sets and the groups that carry them."; note "update of Gordon's
  repository of 2026-11-12" → "version 2.0 of Gordon's table (12 November 2026)".
- `build/existence-methods.tex` (§10's `tab:methods`): row "Signed building sets of index 3" → "Signed covering
  extended building sets" or keep with B.2's description (D4); "Iterated projections, or an integer program, on the
  spectrum" matches B.2 only in its first half (B.2 does not describe the integer-program variant).
- One caption style (Cv17): the generated longtables print "Table n:"; the floats too in this class. Nothing to do in
  my files.

**Other files**
- `main.tex`: `\input{sections/new/searches}` and `\input{sections/new/tables}` replace `sections/data` and
  `sections/reach` (and the holding block at the end of `data.tex`, which duplicates `tab:state`, `tab:searches`,
  `tab:crosstables` and `existence-credits`: duplicate labels if both are input).
- `sections/census.tex` l. 137: `\label{sec:open-search}` inside `\ref{app:searches}`: point it to B.3 instead
  (`Appendix~\ref{app:opensearch}`) and move the label, or keep the anchor; `tab:smallest`'s caption "(Appendix
  `app:searches`)" could be `app:opensearch`.
- `sections/method.tex` 11.1 "Appendix~\ref{app:searches} defines both kinds of search": could be
  `app:opensearch`; 11.5 "Baumert's spectral method (Appendix app:searches)": the paragraph is in B.1.
- `sections/appendix.tex` (Lean index): the two rows "Baumert's method (Appendix app:searches)", "Contraction, then
  lift (Appendix app:searches)" keep those names; both stand in B.1.
- `refs.bib`: no new key needed. If the user wants references for the standard methods named in B.2 (order: "a
  reference where it is a standard method"), the candidates are simulated annealing (Kirkpatrick, Gelatt, Vecchi,
  Science 220 (1983) 671–680), the iterated projections used (RRR: Elser, Rankenburg, Thibault, PNAS 104 (2007)
  418–423), Fincke–Pohst (Math. Comp. 44 (1985) 463–471), HiGHS (Huangfu, Hall, Math. Prog. Comp. 10 (2018) 119–142):
  none is on disk or read, so none is cited (guide, Sources). Vo8 for the bib entries: `proofxiv-a` author "Claude
  (Anthropic)" and `proofxiv-b` "GPT-6 (OpenAI)" → the posting account or platform with title; the note "generated
  with AI tools, as stated by the deposit" (C.4 has it in the text once).

## 5. Points of judgment and doubts

1. **Budget of B.** Text 1,197 words; with `tab:tests` (381) and `tab:searches` (85) 1,663. If the 1,200 counts the
   tables, cut next, in order: (a) B.2's paragraph on the cyclotomic case analysis to a pointer clause (−45); (b) the
   (4606,3070,2046) paragraph to "one program lists \landerCandidates{} candidates; the others agree" (−30); (c) the
   kinds-of-search paragraph of B.3 (−60; the table's rows carry the outcome); (d) the small methods sentence of B.2
   ("A few sets come from others: …", −40); (e) the Baumert paragraph to its first, fourth and last sentences (−60);
   (f) `tab:tests`: merge rows Second multiplier, Forced cosets, Fibre residues into Multipliers, and Slices into
   $p$-groups' neighbour (−60); (g) the one-program caveat to half (−20); (h) the HiGHS caveat sentence of B.3 (−25).
   (a)–(h) give about −340; reaching 1,200 with tables also needs the definitions paragraph shortened, which the order
   keeps.
2. **The cyclotomic case analysis (B.2, last paragraph)** is not in the frozen text. Its wording comes from
   `scratch/signed-lehmer/notes.md` (l. 17, 25–28, 200–204: the cyclotomic numbers of order 8 as linear forms in
   p = x²+4y² = a²+2b², four cases by f's parity and whether 2 is a fourth power, 501 pattern classes under negation,
   shifts and multipliers) as reviewed in R126 ("the 501 × 4 census reproduced"). The s09 report asked for "a
   paragraph there, or the pointers must change". The symmetries are named as in §9 and R126 ("negation, shifts of
   the classes and change of the primitive root"); the notes say "multipliers". To be checked by the main session.
3. **The (4606,3070,2046) paragraph** adds what a candidate is (vectors constant on the orbits of 2 with the required
   sum and sum of squares; one program lists 4,240 without an entry bound, the others agree), from
   `experiments/E23/README.md` (Method, Result). The frozen text only had "(\landerCandidates{} candidates, in
   \landerPrograms{} independent programs)".
4. **Column names of `tab:reach` vs `tab:overlap`.** §10's `tab:overlap` renamed its family columns to "Credited,
   Settles, Earlier, Alone"; `tab:reach` (generated) still has "Settled, Credited, Reach, Only it", and "Settled" there
   means "whose formal proof uses the criterion", not §10's "Settles". C.1 defines the four as printed. Renaming in
   `overview.py` to e.g. "Proofs, Credited, Settles, Alone" would align the two tables; C.1's sentence then changes its
   four words.
5. **"Reach" over which cases.** I kept the frozen note's definition ("the cases without a set that a test of the
   criterion rules out") and did not say "settled here", because the tests also ran on cases not settled here
   (`\openRuleFires`).
6. **Validation sentence (C.1)** "rules out none of the \tableExists{} cases that have a signed difference set": the
   support audit (s10 item 51) says it was validated on 646, not 650 (the four Z110 sets, N14598–N14600, N14602, not
   rerun); `completeness-decisions.md` decides a rerun. Kept as frozen; open until the rerun or a "646" macro.
7. **`tab:state` column "Public" dropped** (order: no dates of pushes; a date only where it identifies a version;
   the bibliography entries carry the versions). Dates in part 3 A. The "First" column kept (numbers, no narrative);
   if it counts as "who was first", it goes too and its macros go to the Introduction.
8. **"Formal proofs" for Lean in `tab:state`'s Evidence column** (guide: no "Lean" outside §11 and the index). For
   4ndrxxs, ProofXiv and Johnson the column says "formal proofs" without "not compiled here", which C.4's paragraph
   says once.
9. **One-program caveat (B.3)**, from R128 open point 1 (30 lists on the spectral path, no independent engine;
   controls: symmetry closure, known-set injection). No macro exists for the 35 re-run cases or the 30 lists, so the
   sentence has no number ("for some cases labelled E").
10. **C.3's FMX sentence** names (79,61,38), (127,109,90), (217,193,168), the `\excount{fmx}` sets of the FMX row and
    (399,313,192) in Z_399 (not one of our sets; §10 counts it among the cases decided first in version 2.0). Until
    `credits.tsv` gets rows for (79,61,38) and the FMX credit on the singer-projection row, the table and the sentence
    disagree in emphasis, not in fact.
11. **He–Wu (64,22,6) sentence (C.3)**: "the other groups of order 64" stands for "the order-64 groups other than
    Z_2^6, Z_2^2 × Z_4^2 and Z_8^2" (shortened for the budget); the exhaustive PDS search (E30) has no paragraph in B.
12. **"Masselot … for order at most 36"** and "n/p ≤ 30" are typed (frozen), as are the sums 54, 54, 45, "|ψ(A_t)| =
    9", "index 3", "order 8", "four cases", "order 64", "six groups … four", "12 November 2026": parameters and
    identifiers, not counts of ours.
13. **Statements column of `tab:tests`**: "Thm. `thm:lineblocks`" is a Theorem† (lines.tex l. 105); B.1 says only that
    "a search in which nothing remains proves nonexistence; its tree is the certificate, which Lean's kernel checks",
    not that every row's criterion is formalized.
14. **B.2's "orbit set … whose nontrivial character values all have absolute value √n"**: the frozen "whose spectrum
    has absolute value √n" made precise (the trivial character gives s).

## 6. Numbers without a macro

None typed as a count. Typed and kept: parameter sets and groups; 36 (Masselot's range), 30 (n/p bound of 4ndrxxs),
54, 54, 45 and 9 (building-set search), 27 (inversion modulo 27, `tab:tests`), 8 (class order), 2 and 4 (channel
orders, residues mod 4), "four cases", "six groups … four" (from the frozen priority paragraph), the date 12 November
2026. In generated tables: "89 of its 95 cases" (`tab:reach` note). Left out for lack of a macro: the number of cases
and lists behind the one-program caveat (35 cases, 30 lists, R128).
