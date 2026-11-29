# P2: everything open (written 2026-11-29 before the overnight session; updated 2026-11-29 after decision 39)

The single list to go through with the user. Decisions so far: [revision.md](revision.md) (1–39, findings F1–F25 placed);
plan: [plan.md](plan.md). Status markers: **[user]** needs the user's decision; **[work]** work with a decided outcome;
**[night]** in the overnight session of 2026-11-29 (only: unbuilt builds + axiom checks, integration build, stage 2 cheap rules, §3 Lean-match check, full axiom check).

## 1. Paper sections

- **§1 Introduction, abstract, discussion: not written yet.** Placements decided (revision.md, findings F1–F25).
- **§2 Preliminaries: done**, user read it ("looks good for now"). Both changes after the import **done**: Ma's lemma
  without (C), printed with p ∤ |K| (General/Ma.lean, 22a3f029); the inertia part is thm:inertia in §3, citing
  General.no_autocorr_inertia. Statement → Lean table: drafts/prelims-lean.md.
- **§3 New results: rewritten (commit cf284b97), to go through with the user point by point** (drafts/results-notes.md):
  1. **Lean-match of §3 and the technical appendix: done** (drafts/results-lean.md 5c0e13e8, results-lean-d.md b5d4c04):
     - fixes (a), (b1–b13), (c) (sc2 a remark) and the targeted check (d1–d7) applied, decisions 35, 37 (288a58f3,
       drafts/batch35-log.md);
     - thm:ma with p ∤ |K|, and the 5 statements on it (cor:macomb, prop:divided, cor:mod8, thm:defect, prop:halvedjoin)
       say so (22a3f029); prop:divided's General wrappers ma_exists_divided, ma_exists_divided2, ma_dvd_contract_quot_sub (288a58f3);
     - prop:ownership in the exact form of its two Lean theorems, prop:fibreres cites false_of_varCheck (78a2c631, decision 38);
     - refuter R108: FLAWED in wording only (crosslink, orbitfibres: coordinatewise quotients; fibreres: Lean's single a;
       ω counts points); ownership and ex:ruleR SURVIVE (rules R and W settle it; rule T also does) (ef8d9e31);
     - **[work, running]** R108's fixes (decision 39, b0026bb0): an agent applies them now;
     - left out of the decisions: cor:mod8's CLOSER (not_hasSDS_of_maDescent), optional wordings (ruleR, box, rulee, modqsplit).
  2. [work] Stale pointers: data/scope.tsv (thm:leungschmidt, thm:arasuma gone; new labels missing; prop:ownership,
     prop:fibreres describe the old texts); tables.tex, method.tex and data/reach.tsv point to old places (§4;
     thm:turyn/thm:ma for marked counts and divided contraction); appendix and method intros say "at the tag p2-baseline"
     (now p2-baseline-3; General/ is imported); results.tex thm:inertia comment still says "root import pending"
     (appendix.py's notes removed, 288a58f3); §2's intro says quoted results live in §2 (Tan, ILS, Leung–Schmidt are now quoted in §3).
  3. [user] Length: §3 is pages 5–19, not shorter (examples, remarks, newly stated rules offset the moves).
  4. [user] The doubling is only pointed to from the halving text; F14 places it in §5 (now a Lean theorem, isSDS_double).
  5. Examples per main theorem (drafts/results-notes.md table): complement bounds uses (54,52,16) (the user, decision 35);
     **[user]** the others: the user is reading them in the PDF.
- **§4, §5, §7 drafts: [user]** the same Lean-match check before they are merged (proposed, decision 38; not decided).
- **§4 Verification**: draft drafts/method.tex (to merge); todos: fresh full axiom check at the final tag (§2 below), the Lean-side
  cross-check of case statements vs database keys (A10b), the archive DOI (user).
- **§5 Constructions**: draft drafts/constructions.tex + patch (to merge). Doubling is now a Lean theorem (isSDS_double,
  isSDS_double_quot, isSDS_double_prod, hasSDS_prod_iff; Doubling.N448.hasSDS): Remark → Theorem; wording points in the
  doubling report (integrality: Lean takes k', λ', k'' with 4k' = k+λ, 2λ' = λ, 4k'' = k−λ; ρ any onto map with kernel ⟨u⟩;
  only the needed direction of the split). Transfer theorem now a Lean theorem (Transfer.isSDS_comp_symm,
  hasSDS_of_quotientEquiv, hasSDS_of_flat): carries a stored set to 330 other exists rows (R111; 406 counted a set's own row), 0 open; F17: §5 theorem with Davis–Jedwab credit
  if reviewed [work: review]. It could certify 3 exists rows without Lean: N669, N3242, N16937.
- **§6 Results**: settled table + reach table with unique column (done); to restructure: corrections subsection (14 + 1,
  plus 3 OneZero: N15206, N15360, N15361), "beyond SDS" subsection (CW(195,100) + cross-table hits after review), flow table
  (decision 4), F20 agreement in the caption.
- **§7 Open cases**: draft drafts/open.tex (to merge); its counts to update to p2-baseline-3 (3,334 open).
- **Figures** (decision 21): table map, reach chart, lines-and-fibres diagram.
- **AI statement**: short (decision 11) — the user's input wanted.
- **Layout**: EJC style (decision 11b) at the end.
- **Then**: the refuter's full pass (D1), the user's approval.

## 2. Lean and data

- **Integration build: done** (425657c9, ad6e054b Z102–Z104 + the C107 correction, e81547ac; tag p2-baseline-2).
- **13 cases recorded as Solutions Z105–Z109: done** (291ccac5, approved by the user); baseline tag
  signed-difference-sets/p2-baseline-3, numbers.py points to it (e88fc3ae): 109 Solutions, ourNone 18,605, stillOpen 3,334.
- **Unbuilt row files**: all built ones done (the 13 above). Still open: Klein3Rows Parts 12–14 (N37218, N37219, N58697,
  N69551, N69552, N69576, N69577, N69686, N69687, N69736, N69737; need ~16 GB free), QuotSplitRows.Part30 (7 open cases,
  ~10 GB) skipped.
- **Not attempted** (reasons in progress.md): JoinCosetRows Part36/37 (broken generated files), KleinJoinRows Part05
  (N58697 certificate false), several too heavy (ImageRows, FibreQuotRows P07, RMRows P15/P16, KleinJoinRows P06/P15, …).
- **N16721, N41357**: only a RuleT script kill, no Lean file.
- **1,290 untracked Lean files** for already-settled cases (leftovers; nothing deleted) **[user]** whether to clean up.
- **A10b**: Lean-side check that case statements match database keys (decision 20) [work].
- **Fresh full axiom check** [work]: done at p2-baseline-2 (A5, 75e4ef29); General/Ma.lean changed after p2-baseline-3
  (22a3f029, 288a58f3; its new theorems axiom-checked one by one), so again at the paper's final tag.

## 3. Cross-table results (decision 22; stage 2 paused, scratch/crosstables2/stage2/progress.md "PAUSED 2026-11-28 23:31")

- **Arasu–Hollon's 68 open group-invariant weighing matrices: 14 hit** (t1/summary.txt): [2,2,17] k=36 (C5, C14, C7, C23,
  C29, RuleT); [3,5,5] k=16 (C14, C7, C91S); [2,3,16] k=49 (C14, C7); C91L0: [2,2,2,9], [2,3,9], [2,4,9], [3,3,9] k=49;
  C91S only: [2,16] k=25, [2,32] k=25, [2,2,2,11] k=81, [2,4,11] k=81, [2,3,3,5] k=49, [3,3,11] k=49, [3,3,5] k=16.
  The strongest candidates (published open list); review not started.
- **Gordon's CW table: 1,176 of 2,622 open hit** (t2/summary.txt); 80 by cheap reviewed rules alone (e.g. CW(155,12) by C8);
  most rest on C91S/RuleT/C26halfOrb (need review). Belongs also to the CW problem.
- **Gordon's DS table directly (t4, v ≤ 100k): 3,771 open hit** by cheap rules (C13/C14 2,712, C23 1,243, C21 555, C7 242
  partial, C96 143, …) + C91L0 19 on t4h (DS(343,171,85,[7,49]) smallest; DS(675,337,168), DS(1029,257,64), …).
  Hand-checked: DS(416,166,66,[2,2,104]). C7 scanned only to row 7,600 (times out above). Left: t4h heavy rules.
- **DS fold (t5): 2,832 open hit** so far (C21 2,415, C29 325, C35 244, C32 82, C27 24, C89 6); 2,300 with v > 100k;
  25 new only via the fold (DS(2484,573,132,[2,1242]), …). Left: 8 cheap rules, t5h heavy.
- **Small lists**: Golay transversals don't reduce; (v,k,3) DS no hits; DDGs: 219 of 239 abelian (G,N) ruled out.
- **Duc's BH list** downloaded (data/duc/, 2,687 pairs; a = h, b = n). E1 is not ours (R106), so no use planned.
- **[user]** The agent fetched Gordon 2021 (arXiv 2007.07292) for the (v,k,3) table — outside the download approval.
- **Stage 3 planned for 2026-11-29 after A5 (the user):** bridge lemmas (DS → SDS, group-invariant weighing matrix → SDS λ = 0, the fold; ~3–5 h), then the 14 Arasu–Hollon cases (~1–2 h), then a sample of ~100 DS hits (~1–2 h); all DS hits (~6,600) only if the sample holds (~3–6 h more); CW: only the ~80 cheap-rule hits. Nothing in the other tables is proven yet (Python runs only).
- **[user]** Stage 3's go is given for tomorrow; and how to present: in P2 ("beyond SDS"), to the
  CW problem, a separate note, or to Gordon.

## 4. Gordon (the user decides whether anything is sent; scratch/p2-notes.md)

Reference and title of his forthcoming paper and which of the 105 cases it proves; his 148 failing stored sets; the
RDS(469,…) cases; N63319/N14604/N31832; CW(195,100); possibly involvement and an arXiv endorsement; P1 sent 2026-11-09,
promised write-up "by end of next week" on 2026-11-19 (he is fine with "the next few weeks"; retires 2026-12-04, keeps
access until at least year end). Now also: our cross-table hits on his DS/CW tables (after review).

## 5. Research topics for later (main folder problems.md / candidates.md, uncommitted there)

- own/nl-pds-family: NL family open from m = 7 (R104).
- own/lander-lms-2009: the Lander case behind the full spike rule H0 (R107: still open).
- Cross-table follow-up as its own project (CW, DS, weighing matrices) if P2 doesn't take it.

## 6. Housekeeping

- Remote Control: interrupting a turn from the app stops all background agents (observed several times).
- Main folder has uncommitted changes of another session (CW problem setup) plus our two candidate rows.
- state.md "Running" list is out of date (the overnight session updates it).

## 7. Agent results index (every run of 2026-11-27/28/29: result, what is open, where the full report is)

Paths are relative to the problem folder; scratch/ is git-ignored but stays on disk.

| Agent run | Result in short | Still open | Full record |
|---|---|---|---|
| Completeness audit | FLAWED: credits (Gordon update, N2996), counts not closing (25 rows), doubling absent, open cases unexplained, no-loss Ma, unstated big criteria, invalid stored sets, construction credits | all turned into decisions 1–25 | papers/P2/reviews/completeness.md |
| Senior referee read | main result is a count, §3 a catalogue, new criteria's share unshown, existence thin, open cases unanalysed, scope beyond SDS, verification scope, no figures; minor: undefined macro, CW(195,100) "halving", accounting, notation | all turned into decisions; points 6 (beyond SDS) and the "length" remain topics | papers/P2/reviews/referee.md |
| NL-family literature (R104) | open from m = 7; m = 3, 4 Calderbank–Kantor, m = 5 Dissett, m = 6 Kohnert 2007 | research topic (candidates) | reviews/R104.md, R104/ |
| O33 Lean | (4096,2146,1122) SDS on Z₂¹² in Lean (O33.hasSDS) via XorCube (8 s kernel) | equality with Kohnert's set unknown | lean/…/O33/, scratch/o33-lean/ |
| Reach scan | reach per criterion, 34 complete scans; no firing on exists rows | 4 partial scans (C91S, RuleT ×2, halved row with orbit search) | papers/P2/data/reach-scan/ (report.md) |
| A4/A5/A7 | N2996 out of Z50; 105 cases Gordon's update also decided (87 none, 18 exist); unique-reach column | — | scratch/p2-work/a457/progress.md |
| A8 existence side | methods per set (477), 162 triples (25 cyclic), structure: all signed, 348/475 trivial multiplier, −1 multiplier of 44; multiplier conjecture and Hall fail (O63, O448, O500); Johnsen half carries over; literature: partly known (λ = 0 by CW product), λ ≠ 0 examples not in print | — (placed as F1, F7, F16) | scratch/p2-work/a8/ (structure.md, literature.md), papers/P2/data/existence/ |
| A9 open cases | typology (3 types for gcd 1, 6 for gcd > 1), searches by kind (648 exhaustive, 494 no proof), worked case N280 (45,33,2); 72 open rows hit by validated rules (70 with Lean outside the root) | decision 27: searches stay computation | scratch/p2-work/a9/, papers/P2/data/open/ |
| A10a verification scope | 15/18/31 (as stated/special/checker) of 64; stats (2,934 files, ≥ 80.5 h, median certificate 81 B, longest 2.8 h); worked certificate N290 | decision 26 | scratch/p2-work/a10a/ (scope.md, stats.md, certificate.tex) |
| A12 negative results | no-loss Ma false ((9,8,−1), 441 exists rows); quotient pairs too weak (hand proof + exhaustive, 13 cases) | — (placed F4, F9) | scratch/p2-work/a12/ (progress.md, drafts.tex) |
| Appendix fixes | citations fixed, closer lemmas cited (15/18/31 → 24/35/5), 153 names checked | scope column dropped (decision 31) | scratch/p2-work/appendix-fix/progress.md |
| Formalization (General/) | all 8 main theorems in general form in Lean (slice, rule W, rule R, Sylow, cube, inertia, point mass, complement) + cyclo_cert for all p, J | — (root import done, 425657c9; wording points applied in §3) | scratch/p2-work/general/progress.md |
| Non-multiplier Lean | O63 (2), O448 (2, 7), O500 (2), CW(91,36) (2, 3) not multipliers; also not up to sign | — (root import done, 425657c9) | scratch/p2-work/nonmult/progress.md, lean/…/Multipliers/ |
| Doubling Lean | isSDS_double (general; covers twisted), quot, prod, hasSDS_prod_iff; all 8 doubled sets meet it; N448 derived | §5 Remark → Theorem with the wording points (root import done, 425657c9) | scratch/doubling/progress.md |
| Transfer Lean | signed building-set transfer; carries a stored set to 330 other exists rows, 0 open (computed; R111); could certify N669, N3242, N16937; random transfer search found nothing on open rows | reviewed: R111 FLAWED in counts only (root import and Tests/Transfer.lean done, 425657c9); read Hagita–Schmidt 2001 before (b), (c)(i) count as ours | scratch/transfer/progress.md |
| Claims C104–C107 + R105 | all SURVIVE; C107 known (Delsarte–Goethals–Seidel 1971, Arasu–Jungnickel–Ma–Pott 1994) → its 3 rows are corrections | — (integration done: Z102–Z104, C107 a correction, ad6e054b) | claims/C104–C107.md, reviews/R105.md |
| Unbuilt Lean files | 90 open rows built and axiom-clean (IndexQ 64, IndexQSign 23, OneZero 3); more built (RigidRows, QuotSplit Part27, OrbitRows 134/135), axiom check pending; N16721, N41357 no Lean | 13 more done as Z105–Z109 (291ccac5); Klein3Rows 12–14 (§2 of this list) | scratch/unbuilt/progress.md, claims-draft.md |
| Cross-table stage 0 (2026-11-23) | carried settled cases over: CW(195,100), 4 RDS(469,…) | RDS(469) on the Gordon list | main folder scratch/crosstables/work/ (notes.md, hits/summary.md) |
| Inventory (stage 1) | tables reducing to SDS; 68 Arasu–Hollon weighing matrices best; boundary list | — | scratch/crosstables2/inventory.md |
| Survey "theorems beyond SDS" | what each proof uses; slice lemma over Z[ζ_h]; E1/E2/E4 | refuted/deflated (R106) | scratch/crosstables2/theorems-beyond.md |
| Broad web search | 27 finds (G1–G27): BH(Z_n,h) 2,687 open (Duc), Golay transversals ~44, Legendre pairs, … | — | scratch/crosstables2/broad-search.md |
| R106 E1/E2/E4 | S_h SURVIVES; energy rule and near-Butson REFUTED at v = p (fix |V| ≥ 2); E1 Butson true but not ours (public, stronger); E2 survives, reach overstated (2 leftover cases); E4 vacuous | decision 30 (one remark) | reviews/R106.md, R106/ |
| Stage 2 scans | §3 of this list | rest of the scans | scratch/crosstables2/stage2/ (progress.md, t1–t5 summary.txt) |
| Findings draft | F1–F25 with paper sentence, plain explanation, evidence, status | all placed (revision.md); F25 corrected (H0 unproved) | papers/P2/drafts/findings.md |
| Drafts §4, §5, §7 | method, constructions (+ patch), open cases | to merge; Lean-match check first proposed to the user (decision 38) | papers/P2/drafts/*.tex, *-notes.md |
| §2 rewrite + its Lean check | statements as Lean proves them; 17 match, 2 stronger, 1 mismatch (descent, fixed) | — (Ma without (C), 22a3f029; inertia now thm:inertia in §3) | drafts/prelims-notes.md, prelims-lean.md |
| §3 rewrite (Fable xhigh) | tiered, General/ names, rules stated, examples, technical appendix | §1 of this list | drafts/results-notes.md |
| Lander literature (R107) | LMS 2010 Thm 1.3 (i), (ii) still open; case (i) = 2 ∥ λ; where the proof stops = H0's W | research topic | reviews/R107.md, R107/ |
| 13-Solutions recorder (2026-11-29) | 13 Lean-clean open rows as Z105–Z109 (instances.csv, solutions.md); tag p2-baseline-3; numbers.py: 109 Solutions, ourNone 18,605, stillOpen 3,334 | — | 291ccac5, e88fc3ae |
| Ma fix | General/Ma.lean: ma_dvd_contract_sub, ma_le, ma_dvd_lam_mul without (C) (cyclo_cert); root build, axioms standard; thm:ma with p ∤ \|K\|, the 5 statements on it say so | — | 22a3f029 |
| Targeted check (d) | check definitions of 9 technical statements read (joins' 'complete for', oddfibre, join8, modqsplit, orbitfibres, ruleD, halvedjoin, spike); wordings proposed | — (decision 37 d1–d7, applied 288a58f3) | drafts/results-lean-d.md (b5d4c04) |
| Batch 35/37 | (a), (b1–b13), (c), (d1–d7) applied; General wrappers for prop:divided; appendix.py cites new names; build clean; ownership skipped | cor:mod8 CLOSER, optional wordings (not decided) | drafts/batch35-log.md, 288a58f3 |
| Ownership/fibreres writer (decision 38) | prop:ownership in the exact form of its two Lean theorems; prop:fibreres cites false_of_varCheck | data/scope.tsv rows of both stale | drafts/batch35-log.md "Decision 38", 78a2c631 |
| Refuter R108 | FLAWED in wording only: crosslink, orbitfibres (coordinatewise quotients), fibreres (Lean's single a, t′ need not be prime to v, f divides cycle lengths), ω counts points; ownership and ex:ruleR SURVIVE (rules R and W settle it; rule T also does) | fixes → decision 39 | reviews/R108.md, R108/ (ef8d9e31) |
| R108 fix writer | done (2026-11-29, ca1a29d1): decision 39 applied; Lean integer a printed as r (a is the coset-sum vector) | — | drafts/batch35-log.md |
| Tables (decision 40) | done (2026-11-29, 62f2d05d): tab:known in §2 (23 rows), tab:overview in §3 (27 rows, absorbs tab:reach), overview.py | inertia: reach.tsv 45 vs \zrows{Z77} 44 (table uses 44), find why; overview ~2.5 pages, the user to judge | drafts/tables-log.md |
| Figures (decision 40) | done (2026-11-29, 9535d66a): fig:contraction (§2, checked CW(6,4)), fig:lines (§3), fig:open (end §3, may move to §1), figures.py | the text has no Figure~ef to them yet | drafts/figures-log.md |
| Stale pointers | done (2026-11-29, 82b3214b): aselineTag, labels in tab:settled/tab:tests, scope.tsv and reach.tsv current, 205 \lean names exist | drafts/method.tex prints '0 … special form'; drafts/numbers_method.py needs stats.py rerun at p2-baseline-3; cor:mod8 cites HalfCert.not_hasSDS; refs.bib: 21 entries miss pages/publisher | drafts/pointers-log.md |
| §3 first attempt, transfer/unbuilt earlier runs, stage 2 first runs | stopped (Remote Control) or superseded | — | their progress files above |

## 8. Overnight session 2026-11-29 (log)

- **A4 §3 Lean-match check: done** (see §1 above, drafts/results-lean.md).
- **A3 stage 2 cheap rules on the fold (t5): done** except C19 rows 33,000+ (stopped when Claude Code's low-memory reaper
  killed the RAM guard at 10:05; not restarted). No rule fired on an existing entry. t5 now kills **4,140 open fold keys**
  (one open DS each); **3,340 new vs t4** (3,307 with v > 100,000; 33 with v ≤ 100,000 only via the fold: DS(2484,573,132,
  [2,1242]), DS(3600,1770,870,[2,1800]), DS(18392,3817,792,[2,9196]), …): t5/new_vs_t4.tsv. Per rule tonight: C23 828,
  C14 759, C5 303, C72 68, C76 11 (C13, C20, C70: 0). Remaining: t5 C19 rows 33,000+, t4 C7 rows 7,600+ (practically out of
  reach), t4h heavy rules (C91S at row 200; 7 not started), t5h heavy rules, t4 rows with v > 100,000. All in
  stage2/progress.md "FINAL STATE".
- **A1 unbuilt builds: 7 more modules clean** (--wfail): RigidRows.Part15 (+ S21–S25) → N35517; KleinJoinRows.Part12 →
  N52950 (19 linter lines got `-- large literal lists and kernel decide` comments: tracked file modified, not committed);
  CosetRowsI25.Part22 → N19857 (CosetRowsI25 form); TomographyQuotRows.N36167; N15414 (clean while paused). Earlier:
  RigidRows Parts 07–11 (N7767, N19411, N35547, N7766, N48649), QuotSplitRows.Part27 (N19857, N44146, N44169),
  OrbitRows.Part135 (N7829). **Failed (RAM):** Klein3Rows Part13, Part14 (watchdog at ~10.5 GB; need ~16 GB free).
  **Klein3Rows.Part12 (N37218, N37219, N58697): grew to 12.9 GB with only 1.9 GB free at ~10:10, its watchdog gone (Claude
  Code's reaper killed the lane wrapper); the researcher SUSPENDED it (lean PID 7712; killing was refused by the auto-mode
  classifier). Then A1 stopped it (its own build) and recorded it "too big for this PC (> 12.9 GB)"; Klein3Rows Parts 12–14 skipped (need ~16+ GB free for Lean).** The resource monitor was stopped by Claude Code's low-memory reaper and, per its note, not restarted; AxRigid must be run from scratch (A1's partial run was stopped). explorer.exe held ~9.8 GB (the
  user's machine; a restart of Explorer would free it).
- **A1b axiom checks: both clean** (AxRigid 18 theorems, AxChainD 1000; scratch/unbuilt/progress.md "Axiom checks (sixth agent)").
  **13 more open cases with a clean Lean proof (approved: Z105–Z109, 291ccac5):** N7767, N19411, N35547, N7766, N48649, N35517
  (RigidRows), N19857 (CosetRowsI25 and QuotSplitRows), N44146, N44169 (QuotSplitRows.Part27), N52950 (KleinJoinRows.Part12),
  N7829 (OrbitRows.Part135), N15414, N36167 (TomographyQuotRows). Still open (Klein3Rows, need more RAM): N37218, N37219,
  N58697, N69551, N69552, N69576, N69577, N69686, N69687, N69736, N69737.
- **A2 integration build: done** (scratch/overnight/a2.md). 53 root imports (General/ has 9 modules, not 10), root build
  --wfail 11,980 jobs clean; IndexQ family axiom re-check clean (261). Commits 425657c9 (Lean, 94 files), ad6e054b (data:
  Z102 C104 62 rows, Z103 C105 23, Z104 C106 2; the 3 C107 rows a correction), e81547ac (numbers). **New baseline tag
  signed-difference-sets/p2-baseline-2**: ours 19,069, none 18,592, open 3,347, Solutions 104. Transfer tests now
  Tests/Transfer.lean (its namespace still SignedDifferenceSets.Transfer.Tests: rename later?). The 13 newly cleared cases
  are now Z105–Z109 (291ccac5). The two §2 changes waiting for the import: done (Ma 22a3f029, p ∤ |K|; inertia in §3).
- **A5 full axiom check: done, clean** (scratch/overnight/a5/result.md; committed copy papers/P2/data/method/axioms/):
  114,731 constants (89,667 theorems) in 2,933 modules at p2-baseline-2, axioms only propext, Classical.choice, Quot.sound;
  0 sorryAx, 0 axiom/unsafe/opaque/extern/implemented_by declarations; detection tested on sorry and native_decide
  probes; source scan of all 3,045 tracked .lean files clean. Resolves the method draft's 	odo (drafts/method.tex l. 38).
- **Overnight session finished** (A1–A5 all done). Not done (out of scope or need the user): heavy cross-table rules,
  t5 C19 rows 33,000+, Klein3Rows 12–14 (need more RAM), stage 3, all [user] items above.
