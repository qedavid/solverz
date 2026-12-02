# P2 roadmap: from draft to release

Every remaining step to release, in order, with its dependencies and status. The decisions behind each item are in
`drafts/completeness-decisions.md` (WP1–WP5), the paper's rules and section plans in `frame.md`, the merged work list
in `drafts/completeness.md`. Tick an item when it is committed; add the commit.

Status: `[ ]` open · `[~]` running · `[x]` done.

## 0. Where we are (end of 2026-12-01) and where tomorrow starts

- Done today: §9 restructured; §10 written; §11 open problems; appendices A-D (B1); credit and bibliography checks; support audit and its evidence records (E26-E33); records cleanup (WP3); Johnson v1.0 credits; Gordon's stored sets (real v1.2 errors, fixed in v2.0); lit checks (FMX 2016 for the O35/O36 series; E6's four signed sets unknown in print); PDS lookup (N28227 reachable); McFarland's M-form proved on paper (not new); root README on main has a Papers table.
- `build/main.pdf` (85 pp.) is current up to B1.
- **For the user to review** (since §9's first version): §9 pp. 40-50, §10 pp. 50-53, §11 pp. 53-54, App. A-C pp. 57-80; small credit changes in §4 (thm:turyn heading, thm:rigid), §5 (4ndrxxs), §6 (Theorem A sentence), §8 (Gokanakonda, prop:exp27, Ebert).
- **Open decision:** the 47 'float' cases (35 + 12 of the 65 E->N downgrades; float enumeration with 1e-6 slack, judged safe by R53/R58): N now with an exact re-run, or E (529 vs 576).
- **Next, tomorrow:** fold in the night's results; then B2 (main-text edits: WP1 items, the audit's U items, the evidence log's 15 wording items incl. the four false 'only this criterion' examples, B1's pointer list, the lit-check sentences); then step 4 (baseline).
- Optional fetches for the user (DOIs in drafts/credit-checks-log.md): FLSS 2014, Davis-Jedwab 1997, Dillon 1985, Arasu-Dillon 1999, Gordon 2022 JACO.

- §9 titled 'Application to Gordon's table' (the user, 2026-12-01); §9's draft accepted for now. The unsure or unchecked points (open labels, one-engine results, unread sources) can be finished during submission and review, not necessarily before Gordon gets it.

- §10 Formalization accepted as a draft (the user, 2026-12-01).

- §11 Open problems accepted as a draft (the user, 2026-12-01); its items update after the night's results (4ndrxxs, Theorem A) and B2's Lander fix.

- **End of night 1 (2026-12-01 evening), where we are:** §9 (titled 'Application to Gordon's table'), §10, §11 and the appendices accepted as drafts; the structure review (drafts/structure-review.md) and the refuter pass on the 11 new cases run; then the appendix reorder and B2. Night results: drafts/night1-results.md; decisions: drafts/completeness-decisions.md (end); new claims C113-C115, reviews R122-R128.

- **Handoff 2026-12-01 ~21:40:** `drafts/handoff.md` (current step, decisions, inputs of the fix pass, waiting results).

- **2026-12-01 22:45:** the structure review is fully decided; the fix pass has started (`drafts/fix-plan.md`): the draft is frozen (tag `signed-difference-sets/P2-pre-fix`), §2 is rewritten and waits for the user's feedback (`build/main.pdf` pp. 4-8); after §2, agents write the other sections in waves with the user's go. Line tomography recorded as E38 (lists certified for the 29 rows, no row built).

- **2026-12-02 01:15:** §2 accepted by the user as the working standard; the writing guide (`drafts/writing-guide.md`), the statement map and the per-section item lists exist; wave 1 (§3, §4, §5) is rewritten and in the paper, under the user's review; wave 2 (§6 Field descent, §7 Multipliers, §8 Combining several quotients) is being written. 4ndrxxs' repository compiled; our 21 rows follow from their theorem (R130 SURVIVES); the census change is open.

## 1. Running now (started 2026-12-01)

- [x] A: §10 Formalization (C9), Fable (d6888b63). Output `sections/method.tex` or `formalization.tex`, log `drafts/c9-log.md`.
- [x] C: credit and bibliography checks, Opus (committed; open: FLSS number, the fold's first source, Davis-Jedwab, Dillon, ALMNR, Lander §4.4, Gordon 2022 'Lemma 1'; Tan Result 2.3 vs 2.6 in thm:selfconjvalue and the printed almnr06 note go to B2). Log `drafts/credit-checks-log.md`; the user may need to fetch the
  unread sources (DOIs in the log).
- [x] Johnson's 232 sets in Lean (D3; 4b711658): all certified, root build --wfail passed; still open 3,330 -> 3,098. The text's \ifJohnsonCertified branch is now active: check its wording in B2. `lean/SignedDifferenceSets/JohnsonSets/`,
  `data/census/johnson_certified.tsv`; the root build may move to the night.
- [x] PDS lookup for the 49 thm:pds targets (WP2.9), Opus (02c26194; N28227 via Koval ready for Lean, N28317 needs a download). `scratch/pds-lookup/report.md`.
- [x] Gordon's source for the O35/O36 family and the E6 credit (WP1.8, WP1.11), Opus (cd543a0d; FMX 2016). `scratch/lit-checks/report.md`.
- [x] McFarland's M-function form for SDS, paper proof (WP2.8), Fable (proved on paper, not new, 0 new multipliers; §6 sentence after a refuter pass, no Lean). `scratch/mcfarland-m/proof.md`; a refuter after.
- [~] Overnight plan table, Opus. `drafts/overnight-plan.md`.
- [x] Support audit (d6888b63), Opus: every claim in P2 classed L/C/P/X/S/U (Lean, cited, on paper, computed, standard, unsupported); `drafts/support-audit.md`. Its U items get fixed in B2; its P items ranked for Lean join the night list. Re-run briefly after B1/B2.
- [x] Evidence records (support-audit decisions 1a-1d; 3f9889a6), Opus: re-audit the 553 E labels; the reach scan as an experiment and the eight 'only this criterion' examples made exact; the four Z110 sets through the test battery; real computations recorded as experiments. Log `drafts/evidence-log.md`; its wording list goes to B2; the full scan of rules T, C91, halving goes to the night list.

Each result is handled when it arrives: recorded (review, claim, experiment), committed, its paper consequence noted
below.

## 2. Writing that is not overnight work

- [x] B1 (done 2026-12-01, log `drafts/b1-log.md`; its pointer list for B2 is in the log): appendices (C10) with the WP1 appendix items: App. A rerun (`appendix.py`: res:onezero, C42, C45,
  C52, C86's place); App. B: C42 Proposition, C45 Example, C7 integer sentence, C86 sentence, C63 label, rem:sc2 (if
  the Lean matches), (27,14,5) credit, `moved-to-appB.tex` merged; App. C: Baumert's method, contraction then lift,
  the searches on open cases with labels, the twins' program (E24); App. D stays. Sieve labels for C42's 52 and C45's 2
  cases.
- [ ] B2 (after B1): main-text WP1 edits: §2 fold remark and (9,8,−1) sentence; §4 Christian–Shader credit; §5
  slice-lemma wording; §6 Hall sentence (WP4.4), McFarland sentence (WP1.16), pointer to Baumert; §8 E6 method clause;
  §9.2 closing F15 sentence; §9.4 frontier sentence and negative-result clauses; §9.5 partial-scan clause, RDS(469)
  sentence; §11 Lander fixes, one-minus-sign sentence; the small-fixes batch with the Wilbrink refuter pass (WP1.21);
  the v = 343 twins clause in rem:c7c49.
- [ ] From the support audit (`drafts/support-audit.md`) into B1/B2: its 10 U items (label the reach-scan claims in the examples or record the scan; 650 vs 646 validated; label §9.4's Ma-congruence claim; Eades/Seberry source; thm:cube's sharpness numbers; the (99,49,24) citation; CW(195,100) 'halving' -> McFarland's descent; soften §9.2's cost wording; rule P's hypotheses in §5's opening; prop:spike's Tan citation; the intro's slice/ruleP pointer; 'proved once for every group'); the 'not in Lean' mismatches; App. A rows for thm:main, res:onezero and the examples; ~20 sec:method pointers in §4-§7 and App. B retargeted to app:searches; §10's E-number list vs the scripts the computed claims rest on; list L shrinks to C111(a), rem:sliceh, rem:defect; duplicate AJMP bib entry.
- [ ] Waiting on a check: O35/O36 family remark (lit-checks), E6 beyond-table sentence (lit-checks), WP1.10 PDS
  sentence (PDS lookup), N51446/N53236 labels (re-run, WP1.20), DDG sentence (WP4.10b), Theorem A remark (orbit tests,
  WP2.4).
- [ ] Unread sources: the user fetches what C lists; the sentences are confirmed or fixed after.

## 3. Nights

- [ ] Before each night: pick that night's items from `drafts/overnight-plan.md` with the user; the rest waits.
- The list (decisions in `drafts/completeness-decisions.md`): WP2.2 builds (27 + 5 fixes), WP2.3 line tomography on
  Z_p², WP2.4 Theorem A orbit tests, WP2.5 E-pattern theorem, WP2.6 ramified Turyn lemma, WP2.7 C112 in Lean
  (multi-night), WP2.8 McFarland in Lean, WP2.9 PDS builds, WP2.10a/b (C34, C58, C41; C78 G2, C57, C50, C54),
  WP2.11 doubling targets and N24175, WP2.12 C88 bundle and C71 count, WP4.8 4ndrxxs compile, WP4.10b DDG check,
  WP1.20 re-run, Lander test (maybe), Johnson root build if not done. From the evidence records (drafts/evidence-log.md): finish the E26 scan (C91S and Q2 on the 15,140 single-criterion cases, about one night); Q2 on N785, N789, N839, N851 (about 5 GB each); the E28 gaps run (about 1,000 runs); E30's C4^3 and C2xC4xC8 checks; a Review of E32. Also: the three E6 sets as objects + Lean; the signed-Lehmer characterization; N28227 via Koval's PDS; McFarland's refuter pass.

## 4. Fold in the results

- [ ] Per result: claim/experiment/review recorded; new settled cases proposed as Solutions (the user approves);
  credits; the paper consequence applied (statement, remark, count).
- [ ] New baseline tag (`signed-difference-sets/p2-baseline-5` or later); every number regenerated (`latexmk`);
  `build/main.pdf` rebuilt; frame.md's stale numbers fixed.

## 5. Introduction and abstract (C11), last

- [ ] Final numbers and framing ("settled in Lean by us; earlier public answers exist for part", \oursFirst, tab:state);
  prior-work paragraph naming Gordon 2022, He–Wu, Masselot, Gokanakonda, ProofXiv A/B, Johnson, 4ndrxxs; the
  contribution list checked against the credits (rule P not ours first; hyperoval families Gokanakonda's); Figure open
  and the family table moved in, `moved-from-s2.tex` deleted; sec:tables alias removed; organization paragraph; the AI
  statement; the date.

## 6. Refuter checks

- [ ] One refuter round per section or group of sections: each numbered statement against its Lean theorem, each
  number against its data file, each credit against its source; the pre-refuter notes in frame.md per section.
- [ ] Fixes; recorded as Reviews; `_papers.md` status `draft` → `checked`.

- [ ] Final night: clean timed full build and full axiom scan at the final tag; rerun size.py and keycheck.py (incl. Johnson's sets); §10's numbers follow.

## 7. Approval

- [ ] The user approves; `P2-v1.pdf` committed, tag `signed-difference-sets/P2-v1`; `_papers.md` status `approved`.

## 8. Release (the user decides each)

- [ ] Venue: arXiv first, which journal (revision decision 45).
- [ ] Zenodo archive (code, Lean, data at the tag) with a DOI; cite it in §10.
- [ ] Contacts with the preprint: Gordon (co-author question, the 14 corrections still open in v2.0, the v1.2 stored-set
  confirmation, the RDS(469) and cross-table results), Johnson, Masselot, Gokanakonda.
- [ ] Root README on main (Papers table, done 2026-12-01: title links to the P2 folder): switch the link to `P2-v1.pdf`, drop "(draft)", update the summary's numbers.
- [ ] Push and merge into main.

## Outside P2

- Follow-up (P3 candidates): C62's 249 cases, C68, C74, C79, C84, C76 at p = 2, 3, the one-minus-sign structure, the
  Lander link if the test shows a route, NL family in Lean, Theorem A's Lean lemma if not done for P2.
- Main-folder maintenance: the RAM watchdog into the repo's tools; the refuter agent's rule "paper texts stay in
  scratch".
