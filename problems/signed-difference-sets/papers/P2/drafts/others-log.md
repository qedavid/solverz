# Other sources: applying O1 to O10 (2026-12-15)

Binding: `drafts/review-decisions.md`, last two entries; the review `drafts/others-review.md` (F1 to F10, M1 to M66,
P1 to P3). Baseline build before any change: 128 pages, 0 errors, 0 undefined.

## Steps

- O1, O2, O8, O9, O10 (dates, certificates, AI): new macros in `census.py` (`\<stem>Date` per source of Table 16:
  the date of its first record among the cases settled here, asserted equal to the source's public date of
  SOURCES.md for the others; `\johnsonPreprintsDate` typed from refs.bib; `\ourRecordsStart` and
  `\ourRecordsMostSince` from `zenodo/our-records.tsv`: the first date and the median). 1.1: neutral sentence with
  names, pointing to `app:others`. 1.4: leads with our records (O2 wording, O8 dates). C.4: `\label{app:others}`, the
  dates of all sources in order, their formal certificates, "What this paper adds" (moved from 1.4), O9 sentence
  (source: `scratch/lit-johnson-v12/P4-dataset-method.pdf`, Section 7 "Relation to other work", p. 8: "Its
  repository dates its results on Gordon's table 5-7 November 2026"; "no case is claimed to be new", also in the
  abstract); the AI sentence ends "this paper, too, was produced with AI tools". All four of Johnson's preprints cite
  the repository (P1 refs 24, 25; P2b ref 43; P3 ref 42; P4 ref 25).
- O3 (Table 16): this paper first, then by date (date under each source), First record (cases, sets) after the
  source, "Claimed only" beside Decides (Johnson's `\johnsonClaim` leaves the Evidence column), total row
  (`\ourRows`, `\ourExists`; census.py asserts the rows add up), new caption. Moved to right after C.4's first
  paragraph: at its old place, after the longer C.4 text, it floated into Appendix D (floatcheck).
- O4 (Table 15): seven rows of `data/existence/credits.tsv` reworded as the review's F5 proposes; table note in
  `existence.py` points to Table 16 and `data/cases.tsv`. C.3's "gave them before" clause cut (O10: duplicate credit).
- O5: the eight further results of Johnson as bare "see also" pointers (counting, characters x2, technical x2,
  multipliers, lines, primeonce); the repeated citation of Ex. 7.5(ii) at multipliers.tex goes.
- O10 at statements: duplicate credits cut (multipliers.tex third statement of the special cases of Theorem 7.11;
  primeonce.tex second "also in 4ndrxxs"); technical.tex "first appeared in his dataset" -> "see also"; Example 10.1
  "decided first" -> "version 2.0 and Masselot's dataset also decide".
- O6 and O10 (10.3, 10.4): 10.3 claims against version 2.0 "or in a published result (Table 6)": version 2.0
  alone would not give 141, since for (243,82,1) the only other set is He, Chen and Ge's (a published result that
  version 2.0 lists as open); 141 = 146 minus the five of `\exTriplesElsewhereList`. C.4 gets the sets' first records
  (28 ours, 110 Johnson, 2 Gokanakonda, 1 ProofXiv A; existence.py asserts no other source) and the 519 of 532
  agreement; "not checked by a person" leaves 10.4. Not added: the review's count of 24 (Johnson's verified sets on
  other groups), which O10 does not list.
- O7 (Table 8): column "Other sources", entries "Johnson [57]: none, claimed without public evidence" (13) and
  "...: none, formal proof, compiled here" (2); census.py maps the evidence to Table 5's words with an assert. The
  wrapped entries pushed the table two pages from its reference; script size (as the other generated tables) keeps
  each row on one line.

## Checks

- Build: 127 pages (was 128), 0 errors, 0 undefined; no overfull box; floatcheck 0 of 20 misplaced. Pages 3 to 7,
  66 to 70 (10.3, Tables 5, 6, 8) and 110 to 114 (Tables 15, 16, C.4) looked at in 60 dpi renders. Page 4's white
  space below Table 1's lead-in is as before (Table 1 is [H]).
- Final search outside C.4 and Table 16 ("first public", "public first", "first appeared", "decided first", "before",
  "earlier", "later", "unrefereed", "AI"): left on purpose: the abstract's "no earlier public answer is known to us"
  (our records, M1); 10.1's "For 60 of the 124 our repository was the first public record" (against Gordon's version
  2.0, out of scope); 1.1's credit rule "whoever stated its answer in public first (Table 16)" (M2); the 1.4
  sentence (O2); 10.3's and Table 15's pointers to C.4 / Table 16; "AI" only for this paper's own work (Use of AI,
  1.4, the E' label's AI review). Other hits ("earlier multiplier theorems", "later sections", "before the
  constructions") are not about sources. Table 1's "(for H = G, j = 1, in [33])" stays (D6 was not decided).
