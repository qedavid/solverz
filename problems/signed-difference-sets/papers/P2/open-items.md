# P2: everything open (written 2026-11-29 before the overnight session)

The single list to go through with the user. Decisions so far: [revision.md](revision.md) (1–34, findings F1–F25 placed);
plan: [plan.md](plan.md). Status markers: **[user]** needs the user's decision; **[work]** work with a decided outcome;
**[night]** in the overnight session of 2026-11-29 (only: unbuilt builds + axiom checks, integration build, stage 2 cheap rules, §3 Lean-match check, full axiom check).

## 1. Paper sections

- **§1 Introduction, abstract, discussion: not written yet.** Placements decided (revision.md, findings F1–F25).
- **§2 Preliminaries: done**, user read it ("looks good for now"). Two changes wait for the integration build:
  Ma's lemma drops condition (C) once General/ (cyclo_cert) is imported; the inertia part cites General.no_autocorr_inertia
  (now in §3). Statement → Lean table: drafts/prelims-lean.md.
- **§3 New results: rewritten (commit cf284b97), to go through with the user point by point** (drafts/results-notes.md):
  1. [user/work] The unsure list: 14 rules written from module doc-strings (marked counts, block B/M/Z/quot, orbit fibres,
     rule D, rule T (condition 3 = reading of "gaps"), joins 2/4/8 (Z4×Z2 sentence vague), halved join, odd fibre, mod-q
     split); 11 statements printed as structure where Lean has search soundness or special hypotheses (fibreres, crosslink,
     ownership, periodpair, sc2, levels, intchannel, lineblocks, spike, edge, edgeblocks); test forms (box: MomentsOk not
     read; smallexp: reachMod/gaussX/eisTraces not read); combinations/narrowings (ramified last sentence, planar drops a
     derivable gcd hypothesis, mod8 reads DescentCert.Kills, block narrower than Cls, halving part 2 needs K odd order,
     divided prints pΣZ = s vs Lean's squared form). 
     **[night] result: drafts/results-lean.md** (all 64 statements of §3 and the technical appendix): 40 match, 3 Lean
     stronger, 14 printed stronger (§3 body: only halving part 2; 13 in the technical appendix), 2 no Lean (sc2, ownership),
     5 not verified (join2/4/8, oddfibre, modqsplit's last test: definitions unread). Proposed wording per mismatch in the
     table. **New §2 finding: thm:ma is printed stronger** (Lean assumes p^i x = −x on K, i.e. p ∤ |K|; the printed
     self-conjugacy allows p | |K|): fix "with p ∤ |K|"; inherited by cor:macomb, prop:divided, cor:mod8, thm:defect,
     prop:halvedjoin. cor:mod8's CLOSER should cite not_hasSDS_of_maDescent. 17 General.* names await the root import.
  2. [work] Stale pointers: data/scope.tsv (thm:leungschmidt, thm:arasuma gone; new labels missing); tables.tex,
     method.tex and data/reach.tsv point to old places (§4; thm:turyn/thm:ma for marked counts and divided contraction);
     appendix intro says "at the tag p2-baseline" while General/ is not imported; §2's intro says quoted results live in §2
     (Tan, ILS, Leung–Schmidt are now quoted in §3).
  3. [user] Length: §3 is pages 5–19, not shorter (examples, remarks, newly stated rules offset the moves).
  4. [user] The doubling is only pointed to from the halving text; F14 places it in §5 (now a Lean theorem, isSDS_double).
  5. Examples chosen per main theorem (drafts/results-notes.md table) — to confirm with the user.
- **§4 Verification**: draft drafts/method.tex (to merge); todos: fresh full axiom check at the new tag, the Lean-side
  cross-check of case statements vs database keys (A10b), the archive DOI (user).
- **§5 Constructions**: draft drafts/constructions.tex + patch (to merge). Doubling is now a Lean theorem (isSDS_double,
  isSDS_double_quot, isSDS_double_prod, hasSDS_prod_iff; Doubling.N448.hasSDS): Remark → Theorem; wording points in the
  doubling report (integrality: Lean takes k', λ', k'' with 4k' = k+λ, 2λ' = λ, 4k'' = k−λ; ρ any onto map with kernel ⟨u⟩;
  only the needed direction of the split). Transfer theorem now a Lean theorem (Transfer.isSDS_comp_symm,
  hasSDS_of_quotientEquiv, hasSDS_of_flat): explains 406 exists rows, 0 open; F17: §5 theorem with Davis–Jedwab credit
  if reviewed [work: review]. It could certify 3 exists rows without Lean: N669, N3242, N16937.
- **§6 Results**: settled table + reach table with unique column (done); to restructure: corrections subsection (14 + 1,
  plus 3 OneZero: N15206, N15360, N15361), "beyond SDS" subsection (CW(195,100) + cross-table hits after review), flow table
  (decision 4), F20 agreement in the caption.
- **§7 Open cases**: draft drafts/open.tex (to merge); counts change after the integration.
- **Figures** (decision 21): table map, reach chart, lines-and-fibres diagram.
- **AI statement**: short (decision 11) — the user's input wanted.
- **Layout**: EJC style (decision 11b) at the end.
- **Then**: the refuter's full pass (D1), the user's approval.

## 2. Lean and data

- **Integration build** [work, approved decision 29]: import into the root: the 87 C104–C106 rows (IndexQRows/,
  IndexQSignRows/, IndexQSign.lean, IndexQSplit.lean) and OneZero (3 corrections), General/ (10 modules),
  Doubling/General + N448, Transfer/Basic (+ move Transfer/Tests.lean to Tests/), Multipliers/ (5), Tests.sds981_isSDS
  (built); one root build (`lean-slot.sh root`, alone); then instances.csv (87 Solutions in three Z entries, 3 corrections),
  solutions.md, corrections.md; new baseline tag (A13); numbers.py regenerated.
- **Unbuilt row files** (scratch/unbuilt/progress.md, "Paused (fourth agent)"): built clean, axiom check written not run:
  RigidRows Parts 07–11 and 15 (S00–S20) (N7766, N35547, N7767, N19411, N48649; N35517 needs S21–S25 + Part15),
  QuotSplitRows.Part27 (N19857, N44146, N44169), OrbitRows Part134/135 (N7829). To build: chainB3.txt (S21–S25, Part15,
  TomographyQuotRows.N36167 at 10 GB), chainC2.txt (TomographyQuotRows.N15414 if its log is not clean, Klein3Rows Parts
  13, 14, 12 at 9 GB, CosetRowsI25.Part22). One lane unless ≥ 16 GB free. KleinJoinRows.Part12 (N52950) fails --wfail only
  on 19 maxHeartbeats-linter warnings (needs `-- reason` comments). QuotSplitRows.Part30 (7 open cases, ~10 GB) skipped.
  New Solutions from these: **[user]** approval after their axiom check (criteria all have claims).
- **Not attempted** (reasons in progress.md): JoinCosetRows Part36/37 (broken generated files), KleinJoinRows Part05
  (N58697 certificate false), several too heavy (ImageRows, FibreQuotRows P07, RMRows P15/P16, KleinJoinRows P06/P15, …).
- **N16721, N41357**: only a RuleT script kill, no Lean file.
- **1,290 untracked Lean files** for already-settled cases (leftovers; nothing deleted) **[user]** whether to clean up.
- **A10b**: Lean-side check that case statements match database keys (decision 20) [work].
- **Fresh full axiom check** at the new baseline [work].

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

## 7. Agent results index (every run of 2026-11-27/28: result, what is open, where the full report is)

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
| Formalization (General/) | all 8 main theorems in general form in Lean (slice, rule W, rule R, Sylow, cube, inertia, point mass, complement) + cyclo_cert for all p, J | root import (integration); wording points applied in §3 | scratch/p2-work/general/progress.md |
| Non-multiplier Lean | O63 (2), O448 (2, 7), O500 (2), CW(91,36) (2, 3) not multipliers; also not up to sign | root import | scratch/p2-work/nonmult/progress.md, lean/…/Multipliers/ |
| Doubling Lean | isSDS_double (general; covers twisted), quot, prod, hasSDS_prod_iff; all 8 doubled sets meet it; N448 derived | root import; §5 Remark → Theorem with the wording points | scratch/doubling/progress.md |
| Transfer Lean | signed building-set transfer; 406 exists rows explained, 0 open; could certify N669, N3242, N16937; random transfer search found nothing on open rows | review (F17), root import, Tests file to Tests/ | scratch/transfer/progress.md |
| Claims C104–C107 + R105 | all SURVIVE; C107 known (Delsarte–Goethals–Seidel 1971, Arasu–Jungnickel–Ma–Pott 1994) → its 3 rows are corrections | integration | claims/C104–C107.md, reviews/R105.md |
| Unbuilt Lean files | 90 open rows built and axiom-clean (IndexQ 64, IndexQSign 23, OneZero 3); more built (RigidRows, QuotSplit Part27, OrbitRows 134/135), axiom check pending; N16721, N41357 no Lean | §2 of this list | scratch/unbuilt/progress.md, claims-draft.md |
| Cross-table stage 0 (2026-11-23) | carried settled cases over: CW(195,100), 4 RDS(469,…) | RDS(469) on the Gordon list | main folder scratch/crosstables/work/ (notes.md, hits/summary.md) |
| Inventory (stage 1) | tables reducing to SDS; 68 Arasu–Hollon weighing matrices best; boundary list | — | scratch/crosstables2/inventory.md |
| Survey "theorems beyond SDS" | what each proof uses; slice lemma over Z[ζ_h]; E1/E2/E4 | refuted/deflated (R106) | scratch/crosstables2/theorems-beyond.md |
| Broad web search | 27 finds (G1–G27): BH(Z_n,h) 2,687 open (Duc), Golay transversals ~44, Legendre pairs, … | — | scratch/crosstables2/broad-search.md |
| R106 E1/E2/E4 | S_h SURVIVES; energy rule and near-Butson REFUTED at v = p (fix |V| ≥ 2); E1 Butson true but not ours (public, stronger); E2 survives, reach overstated (2 leftover cases); E4 vacuous | decision 30 (one remark) | reviews/R106.md, R106/ |
| Stage 2 scans | §3 of this list | rest of the scans | scratch/crosstables2/stage2/ (progress.md, t1–t5 summary.txt) |
| Findings draft | F1–F25 with paper sentence, plain explanation, evidence, status | all placed (revision.md); F25 corrected (H0 unproved) | papers/P2/drafts/findings.md |
| Drafts §4, §5, §7 | method, constructions (+ patch), open cases | to merge | papers/P2/drafts/*.tex, *-notes.md |
| §2 rewrite + its Lean check | statements as Lean proves them; 17 match, 2 stronger, 1 mismatch (descent, fixed) | 2 changes after the import | drafts/prelims-notes.md, prelims-lean.md |
| §3 rewrite (Fable xhigh) | tiered, General/ names, rules stated, examples, technical appendix | §1 of this list | drafts/results-notes.md |
| Lander literature (R107) | LMS 2010 Thm 1.3 (i), (ii) still open; case (i) = 2 ∥ λ; where the proof stops = H0's W | research topic | reviews/R107.md, R107/ |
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
  **13 more open cases with a clean Lean proof, [user] approve as Solutions:** N7767, N19411, N35547, N7766, N48649, N35517
  (RigidRows), N19857 (CosetRowsI25 and QuotSplitRows), N44146, N44169 (QuotSplitRows.Part27), N52950 (KleinJoinRows.Part12),
  N7829 (OrbitRows.Part135), N15414, N36167 (TomographyQuotRows). Still open (Klein3Rows, need more RAM): N37218, N37219,
  N58697, N69551, N69552, N69576, N69577, N69686, N69687, N69736, N69737.
- **A2 integration build: done** (scratch/overnight/a2.md). 53 root imports (General/ has 9 modules, not 10), root build
  --wfail 11,980 jobs clean; IndexQ family axiom re-check clean (261). Commits 425657c9 (Lean, 94 files), ad6e054b (data:
  Z102 C104 62 rows, Z103 C105 23, Z104 C106 2; the 3 C107 rows a correction), e81547ac (numbers). **New baseline tag
  signed-difference-sets/p2-baseline-2**: ours 19,069, none 18,592, open 3,347, Solutions 104. Transfer tests now
  Tests/Transfer.lean (its namespace still SignedDifferenceSets.Transfer.Tests: rename later?). The 13 newly cleared cases
  are in the root but still `open` in instances.csv (await approval). The two §2 changes waiting for the import (Ma's (C),
  the inertia citation) are not applied yet: Ma's statement also has the new p ∤ |K| question (results-lean.md) — decide
  together.
- **A5 full axiom check: done, clean** (scratch/overnight/a5/result.md; committed copy papers/P2/data/method/axioms/):
  114,731 constants (89,667 theorems) in 2,933 modules at p2-baseline-2, axioms only propext, Classical.choice, Quot.sound;
  0 sorryAx, 0 axiom/unsafe/opaque/extern/implemented_by declarations; detection tested on sorry and native_decide
  probes; source scan of all 3,045 tracked .lean files clean. Resolves the method draft's 	odo (drafts/method.tex l. 38).
- **Overnight session finished** (A1–A5 all done). Not done (out of scope or need the user): heavy cross-table rules,
  t5 C19 rows 33,000+, Klein3Rows 12–14 (need more RAM), stage 3, all [user] items above.
- **Next: A2 integration build, then A5 full axiom check** (after A1b).
