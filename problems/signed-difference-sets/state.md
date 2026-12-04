# State

**Focus (2026-12-01).** P2 from draft to release. Every remaining step, its order, dependencies and status: `papers/P2/roadmap.md`; the decisions behind each item: `papers/P2/drafts/completeness-decisions.md`.

**Now (2026-12-02 19:30): read `papers/P2/drafts/handoff.md` first** (rewritten this evening): the whole paper except the Introduction is in the new style (111 pp.); six decisions were made this evening (`papers/P2/drafts/review-decisions.md`, end) and are NOT yet applied to the text; the open list has ten items in order; the user goes through it one by one. Target: about 100 pages (core 60, appendices 40), one paper; the trim proposal is recorded but not to be applied yet. No agent is running.

**Now (2026-12-02 00:30): read `papers/P2/drafts/handoff.md` first.** The fix pass runs by `papers/P2/drafts/fix-plan.md`. §2 is rewritten and accepted by the user as the working standard (second version). The writing guide (`papers/P2/drafts/writing-guide.md`), the statement map (`papers/P2/drafts/fix-map.tsv`) and the writers' brief (`papers/P2/drafts/fix/README.md`) exist.

**Done (2026-12-02 01:00):** wave 1 of the fix pass: §3, §4, §5 rewritten, read line by line by the main session, in the paper (`build/main.pdf`, 113 pp.) and sent to the user for review; reports `papers/P2/drafts/fix/s03-report.md`, `s04-report.md`, `s05-report.md`; what the appendix still needs: `papers/P2/drafts/fix/appA-carry.md`.

**Done (2026-12-02 05:40):** wave 2: §6 Field descent, §7 Multipliers, §8 Combining several quotients rewritten, read line by line by the main session, in the paper (`build/main.pdf`, 120 pp.: §6 pp. 27-30, §7 pp. 31-40, §8 pp. 41-49) and sent to the user; reports `papers/P2/drafts/fix/s06-report.md`, `s07-report.md`, `s08-report.md`. `sections/descent.tex` is replaced by `fielddescent.tex` and `multipliers.tex`.

**Done (2026-12-02 08:30):** §9 Constructions (Fable), §10 Application to Gordon's table, §11 The Lean formalization, §12 Open problems (Opus, xhigh): all inside their strict budgets, checked by the main session (§9 line by line), in the paper (`build/main.pdf`, 111 pp.: §9 pp. 48-55, §10 pp. 56-61, §11 pp. 62-65, §12 p. 66); reports `s09-report.md`, `s10-report.md`, `s11-report.md`; what the assembly and the Introduction inherit: `papers/P2/drafts/fix/appA-carry.md`.

**Done (2026-12-02 10:40):** Appendix A part 1 (Fable; 3,736 words, 13 per cent over its budget; new Theorem `thm:epattern` for C113; the main session checked the statement list and the new theorem, NOT yet every proof line), Appendix B Computer searches and Appendix C Tables (Opus): in the paper. The appendices now stand before the references in the order A further criteria, B searches, C tables, D index; `data.tex`, `reach.tex` and the holding file `moved-from-s2.tex` are gone; Table 5 is no longer generated. Reports `appA1-report.md`, `appBC-report.md`.

**Done (2026-12-02 10:40):** Appendix A part 2 (Fable; 6,286 words, 43 per cent over its budget, no shorter than the old text) is in the paper. THE WHOLE PAPER EXCEPT THE INTRODUCTION IS NOW IN THE NEW STYLE: 111 pages (`build/main.pdf`); the baseline is in `papers/P2/roadmap.md` §1. No agent is running. **Next:** the user decides where the length comes from (the appendices are 38 pages); the main session's line-by-line check of Appendix A (the rewritten hypotheses of part 2 first); the script edits for the generated tables; then the Introduction (C11), the refuter checks, the final build. The heavy Lean lane and E26's pool run as before.

**4ndrxxs' 21 rows:** R130 SURVIVES (statement check); to do: move them into the census sub-class 'formal proof elsewhere, compiled here' (census.py; `papers/P2/drafts/open-items.md`).

**Done (2026-12-02 night):** item 1 of the open list (the evening's six decisions are in the text; the user has the changed pages, `papers/P2/build/item1/P2-item1-changed-pages.pdf`); item 2: Appendix A checked line by line by the main session, no mathematical error found (details in the handoff); the rest of §10 and §11 read too, nothing wrong: item 2 is done. Next: item 3 (the decided sentences that were never written), with the user.

**Lander round 2 (2026-12-04, the user's go; the paper audit waits until the paper is finished).** Notes and board in `scratch/lander/round2/` (`shared.md`). Home since 2026-12-04 17:14: its own problem `problems/lander-lms` (set up on main, commit 1713b82d; worktree `.worktrees/lander-lms`, scratch copied there at 17:14); the reviews R114, R133 to R136 stay here and are cited from there. When COMPUTE2 finishes, copy `scratch/lander/round2/` there again. Done: GLOBAL (Lemma S, R1, R2: m = 1 reduces to (N); R133 SURVIVES, m = 1 closed for t <= 60 in every abelian group), ADIC (Theorem R; R134 SURVIVES with ord[P] > t, 14 rows at t = 14, 15, 18 closed), COMPUTE (table to t = 20: t = 3, 4, 5, 7, 8, 9, 13 closed; 1 + 8 capped sets at t = 6, 10, 11, 12; 62 groups open at t = 14..20), GLOBAL2 (V1-V6 with global.md s.7: m = 1 closed for t <= 149 in every abelian group; R136 SURVIVES, also COMPUTE's table and its 39 rigid kills; fp_enumerate is no proof at large offsets, no kill rests on it), FAM2 (LMS (ii) closed for 3 <= t <= 84 in every abelian group; R135 SURVIVES; La Jolla already had t = 3, 4, 6, 7; fp_enumerate undercounts from t = 13, so divlift is no independent check at t >= 13). **Running since about 15:50:** COMPUTE2 (close the general family for t <= 20; `compute2.md`, `status2.tsv`). The main session leads. FABLE (Fable, the user's exception to the Opus rule) finished about 16:50 (`fable.md`, unreviewed): no uniform proof; Lemma E (Z = XW* = 0 mod 4), Lemma D', the biplane type table, Theorem MC reducing m = 1 for all t to the t-free statement (N*) (implies global2's (N5), so the searches to 2^37 apply; range stays t <= 149); V1-V6 cannot give a lower bound on s; H0 under 1%, m = 1 all t under 2%.** **2026-12-04 04:45: Johnson's package built completely in its own environment (v4.33.0-rc1, his Mathlib from the cache, his flags with warnings as errors; 4,127 jobs, no error; throttled to 2 threads after the first run exhausted the RAM). 04:45: the bridge compiles for all 70 cases, standard axioms: R131 SURVIVES for all 70 (addendum). For the baseline: Johnson's 70 and 4ndrxxs' 21 into the class 'formal proof elsewhere, compiled here'.** **2026-12-03 22:45: round 1 of the clean pass is committed (a29edc05); its 12 changed pages are on the user's desktop (`P2-round1-changed-pages.pdf`) for review. R132 SURVIVES, N31416 approved (enters with the new baseline). Johnson's build: the first run started about 14 Lean processes, exhausted the RAM and crashed this session (22:27); restarted throttled (`F:/WIN_DATA/lean/johnson/build2.sh`: LEAN_NUM_THREADS=3, a 4 GB watchdog). Next: the user reads round 1; then round 2 (the 23 fixes and Appendices B and C).** Earlier: **2026-12-03 evening, running:** the refuter on C116 and N31416 (`reviews/R132.md`); Johnson's environment being set up and built in the background (`F:/WIN_DATA/lean/johnson/setup.sh`, logs `setup.log`, `build.log` there: his toolchain v4.33.0-rc1, the prebuilt Mathlib of his revision, his sources unchanged). Done this evening: the needed untracked files committed (99), the main folder's circulant-weighing-matrices setup committed on main (732bf069). Next: the clean pass of the paper TOGETHER with the user. Earlier: **2026-12-03 20:30: no agent running; all of today's agents reported (C116, C117-C119, C111 (a), R131, the untracked-files list, the sources: 31 fetched into `scratch/lit-p2/`, 27 for the user in `papers/P2/drafts/item5-fetch.md`). Only the RigidRows lane runs. Waiting for the user: the sources to fetch, Johnson's 15 cases (download, patch or leave), N31416 as a Solution, the untracked-files list, the pruning search for Theorem A's three cases.** Earlier: **Running (started 2026-12-03 about 17:30, the user's go; the user at the gym, the paper's text waits for the user):** three Opus agents: (1) DONE 19:10: R131: Johnson's 70 Lean statements are right; 55 compile here (v4.36, warnings-as-errors off) and are bridged to our `HasSDS` in Lean; 15 do not build on v4.36 (USER: download his toolchain v4.33.0-rc1, about 0.5 GB plus a Mathlib build, or patch two of his files, or leave them 'not compiled'); (2) DONE 18:35: Johnson's Theorem A (a) verified in Lean (claim C116), N31416 settled (a Solution waiting for the user); N9542, N33768, N33766 need a pruning orbit search in Lean (next step in `scratch/theoremA/notes.md`); the modules go into the root with the new baseline; (5) DONE: the inventory of the untracked files (`papers/P2/drafts/audit/E-untracked.md`: 116 to commit, 1,192 leftovers, 168 unsure; the root needs none; acting on it waits for the user); (3) DONE 18:45: the four small results are verified in Lean (C117 descent in standard form, C118 cyclic Sylow, C111 (a) pairs of quotients, C119 McFarland's general step; McFarland's M' theorem itself stays cited); into the root with the new baseline. Builds: `scratch/night2/laneRc` (the 23 unbuilt RigidRows parts). **2026-12-03 afternoon: all audit decisions made (`papers/P2/drafts/review-decisions.md`, end). Now (the user at the gym): the clean pass by the main session; Lean builds restarted.** Earlier: **paused by the user (15:40)** (no agent, no build, no experiment; `scratch/night2/STOP` set). Left unbuilt: the RigidRows parts in `night2/laneRb.txt`, `laneR2b.txt` (minus those done; ask lake with `--no-build`). Restart only on the user's word. The plan for the audit list: the 18 decisions first in dialogs, then the clean pass (the user, 15:35); the first dialog was interrupted by the pause. **2026-12-03 15:30: the 7 saved Claude sessions are reopened (`/load`); the other 11 closed ones the user reopens by hand (`~/.claude/open-sessions-all-2026-12-03.json`).** **Night result (07:04-15:30):** built: the ten approved cases' axioms check (all clean), the LIBRARY ROOT (`lake build --wfail`, 12,160 jobs), N36257, QuotSplitRows.Part30, Klein3Rows 05-10, about 40 of the 70 RigidRows modules (the rest still building, lanes `Rb`, `R2b`). Failed on a wrong certificate row: Klein3Rows 11, 12 (N18641 and a case on `[2, 2, 114]`; generator fault, to look at). Do not fit this PC: MFGRows 10, 09, 03 (peaks above 15 GB; the watchdog stopped them alone); so `ax_batch2` (needs them) fails. Not attempted: Klein3Rows 13, 14, the 17 E38 rows. **ASK THE USER FIRST THING on 2026-12-03 (the user: 'ask me tomorrow, write it down'):** how to work through the merged audit list (`papers/P2/drafts/audit/README.md`): (a) the 18 decisions first in dialogs, then the clean pass (recommended); (b) the clean pass first; (c) another order. The dialog was put on 2026-12-03 about 01:35 and deferred by the user. **Night of 2026-12-03 (the user): Lean builds only, no agents, as few tokens as possible, 8 to 10 hours, by importance and time, nothing very long.** **Running since 2026-12-03 07:04 (unattended, `scratch/night2/night.sh`):** four lanes through `scratch/lean-slot.sh` (4 GB stay free): A the axioms check of the ten approved cases (`r-batch11/Batch11.lean` -> `night2/Batch11.out`); H the heavy modules, each waiting for its RAM (N36257, MFGRows 10/09/03, QuotSplitRows.Part30, then `ax_batch2`); R RigidRows Part16 and Part17 (68 parts of about 3 minutes); K Klein3Rows 05 to 10 (17 to 60 minutes each); the root build now runs after lanes H and K (`night2/after.sh`, `night2/root.log`), then Klein3Rows 11 to 14 (`laneK2`); the RigidRows lanes R and R2 (Part17's second half) continue around it. 09:45: built without error: N36257, QuotSplitRows.Part30, Klein3Rows 05 to 10, 18 RigidRows parts; the LIBRARY ROOT BUILD PASSED (09:28, `lake build --wfail SignedDifferenceSets`, 12,160 jobs). Not built: MFGRows 10, 09, 03, killed by the RAM watchdog (they peak at about 14 GB; my lowered estimate let them start beside other jobs, and `lane.sh` logged the kills as exit 0); 14:45: `mfg4.sh` built nothing (started from PowerShell, Git's shell tools were not on PATH; about 50 min lost); `night2/run5.sh` runs its steps from bash: MFGRows 10, 09, 03 alone with 14 GB booked each (18.8 GB is available when nothing runs, so 16 never fit; if one peaks above about 14.8 GB the watchdog stops it and it does not fit this machine), then the axioms scan, Klein3Rows.Part10, then the RigidRows lanes (23 + 7 parts left). 13:50: Klein3Rows.Part12 FAILED the same way (rows of `[2, 2, 114]`, n = 100, l. 2903); lane K2 stopped, Parts 13, 14 not built (each about 2 h and likely the same generator fault). `night2/mfg4.sh` (replacing mfg3) now: RigidRows lanes paused after their running build, then alone the MFGRows modules not built, the axioms scan, the Klein3Rows parts 05 to 10 not built, then RigidRows resumed. 12:45: Klein3Rows.Part11 FAILED after 2 h: Lean's `decide` found the generated certificate row of N18641 false (`CosetRow [2, 2, 66] [1, 1, 33] 8 104 4 5 34` and `... 100 0 5 10`, `Klein3Rows/Part11.lean` l. 1441; an untracked generated file, not in the root). So N18641 is not certified by this file, and the other rows of Part11 are unchecked; for tomorrow: the generator's row for N18641. `mfg3.sh` replaces `mfg2.sh` and does not rebuild a part that failed on an error. Part12 running since 11:43; RigidRows Part16 through, Part17 at S02. 11:45: Klein3Rows.Part11 has run since 09:38 (7.5 GB, still working); RigidRows Part16 at S23; the second RigidRows lane is through its list (8 of its 18 parts killed, rebuilt later by mfg2.sh). 10:45: the watchdog also killed Klein3Rows.Part10 and two RigidRows parts (logged as exit 0 by the old `lane.sh`); `night2/mfg2.sh` (replacing `mfg.sh`) asks lake what is built and builds alone, after Klein3Rows 11 to 14, every killed MFGRows and Klein3Rows module (pausing the RigidRows lanes), reruns the axioms scan (`ax_batch2`, which failed for want of these files), then resumes RigidRows (`lane2.sh` now marks a killed build). Logs `night2/lane?.log`. Stop after the running jobs: `touch scratch/night2/STOP`. Not queued (unknown or very long): the 17 E38 rows, Klein3Rows 11 to 14. Lane A's first run (07:11): the five checked theorems (N28227, N16674, N16721, N41357, N61286) show only the standard axioms; two checks (N51446, N60368) were written with a stray argument (`… _`) in `Batch11.lean`, a fault of the check file, not of the theorems (their axioms are clean); fixed and queued again as lane A2 (`night2/Batch11.out`; first run kept as `Batch11-run1.out`). Lane A2 (07:14): all ten approved cases check, each theorem with only the standard axioms, no error; the controls fail as they should (step 1 of item 6 done; next: the root build, then `solutions.md`). **Audit done (2026-12-03 01:30): `papers/P2/drafts/audit/README.md` is the merged list of everything decided or lying around** (inventories A to D beside it): 23 text fixes that need no decision, 3 decided contents never written, 18 decisions for the user, the Lean and compute list, what items 6 to 10 inherit, 24 stale record entries. Next: one plan from it, with the user. No agent is running. **PAUSED by the user (2026-12-02 about 21:00): no build or experiment is running.** Stopped: E26's pool (`experiments/E26/pool.py scratch/night1-a3/queue`; two Q2 cases were left; its `runs.tsv` is committed as of the pause; restart with the same command from the problem folder) and the heavy Lean lane (`scratch/night1/chain2.sh` / `heavy.sh`: still to build N36257 (rerun), QuotSplitRows.Part30, MFGRows 10/09/03, then `ax_batch2.out`). Do not restart either without the user's word. **Agents:** none. (The Opus agent on He and Wu's count finished 2026-12-02 night: the three cases are their three constructions, N669, N3242, N16937; our number stands; `scratch/hewu3/report.md`.) Items 3 and 4 are done (handoff): the five sentences are in the text; the generated tables, the figure, the bibliography and the Lean index are assembled; `build/main.pdf` has 112 pages, no undefined citation, no overfull box. Next: item 5 (the sources never read: the user fetches them; the DOI list was given 2026-12-02 night). **Item 3 decisions so far (the user):** what doubling does not reach: a short paragraph in Appendix B.3 with macros, a one-clause pointer in §9.3; the sets with one coefficient -1: a sixth open problem in §12 (macro `\oneMinusOpen`); the existence frontier: one sentence in §10.5 'Types' with a macro; the He-Wu difference: find the three cases first (the agent).

**Needs the user (2026-12-02 19:30):** going through the open list of `papers/P2/drafts/handoff.md` one by one (ten items; the first: apply the six decisions of the evening); the call on sources never read (fetch, or 'see' citations for classics); the review of the section PDFs (`papers/P2/build/sections-pdf/`); whether the two jobs waiting for memory keep waiting. No slimming of the paper yet (the user).

**Older notes below** (2026-11-19 to 11-30) are history; the roadmap supersedes their plans.

**Resumed (the user, 2026-11-20 12:20)** after a pause from 2026-11-19 23:13 (lat's runner kept retrying until 06:21; the watchdog killed each build, nothing changed). Heartbeat cron 21959921 hourly at :23 (session-only).

**Overnight (the user, 2026-11-23 ~05:00): researcher work resumed; the user runs ideators in another session (targeted segments, family structure).** Here: refuter → Lean → settle for the round-3 angles (my search-trace on G2 `scratch/ideator/2026-11-23-0430.md`, cross-family `2026-11-23-0358.md`; the other session's G6, contrast, literature in the main folder `scratch/parallel/round3/`), then the half-built rows (N207, KleinJoinRows, ChannelPowSearch, L1 Part50/51), max 3 agents, no new ideators here. Earlier: Table 94.37% (open 3970). Rules verified since 2026-11-21: C64–C84 (S8, G2, L1, L2, G6, G3 P/W/R, S8′, confinement, integer channels, halving, coset ownership, Tan 3.4 at prime order (C77) and at prime-power order and composite V (C82), orbit fibres on an enumerated image (C78, with `OrbitImageSplit`), rule T (C79, C83), channel joins over a rigid 2-group (C80), cross-link (C81), centre dichotomy (C84)). Waiting for the user: 110 undecided rows with Lean proofs (`scratch/w19/settle-*-new.tsv`), not settled. Resume points (progress files in `scratch/w19/`): `l1b-progress.md` (40 big C78 rows, split search; Part50/51), `tanj-progress.md` (N207 slices S2–S21, N16674's 160 modules, long rows), `tanpk-progress.md` (the C82 row search: `ChannelPowSearch.lean` drafted, not built; a single quotient kills few p = 2 rows — the joins need several channel orders), `l2r2-progress.md` (10 cross-link long rows), `g2b-progress.md` (KleinJoinRows Part02–12 not in the root until clean), `g45b-progress.md`, `g3r-progress.md`. Unreviewed: G6 round 2's 9 rows (`scratch/ideator/2026-11-22-1700.md`). Earlier: The PC froze 2026-11-20 ~20:24 until a hard reset at 01:40 (no events logged; likely memory exhaustion after the margins were lowered: RESERVE 3 GB, watchdog 1.5/0.6 GB, `lake env` checks outside the watchdog). Commits up to 529cb18 are safe; agents L (`oz`) and N (`lay`) were cut off (resumable). Family report (agent `fam`): `scratch/w19/fam/families.md`: the 2,173 decided-open rows fall into ~10 families (L1+L3+L5 499, L2+L4+L10 362, G2 292, G6+G7+G9 260, G4+G5 231, G1e+G0 219, G3 119); S8 (reviewed, not in Lean) covers 75; 193 rows already have settle lines. Proposed to the user: restore margins, settle the 193, a Lean agent on S8, then an ideator round per top family (lifting "no new ideators"); the long build queues stay off.

**Focus (the user, 2026-11-19).** Record and check in Lean what the rounds decided in exploration: the baseline for the paper P2.
Backlog: the hand-over (main folder `problems/signed-difference-sets/scratch/handover/`: `summary.md`, `inventory.md`/`.tsv`, items
H1–H271, rows in `rows/H<n>.tsv`); about 3,087 open rows decided in exploration (2,615 none, 416 sets + N7891, 56 tomography rows the
merge missed), 2,631 undecided (not ours). Table 92.76% settled (none 64,919, exists 518, open 5,106; 2026-11-19 22:21). Unsupervised overnight from
13:12: never stop until everything below has finished.

**Rules of this backlog (the user, 2026-11-19).**
- NO NEW IDEATORS, no new exploration. Anything new found along the way goes to "For the user" below and is not pursued.
- Lean is the check: no second engines (H103–H113 dropped). Settle only through Lean, a Review and a claim.
- Refuters run in a second session (`scratch/parallel/round2/` in the main folder: README, `state.md`, reports `H<n>/report.md`;
  queue H88, H89, H90, H91, H92, H95, H99, H100, H94, H93, H97, H96+H192, H98, H6). Lean on a rule whose report is pending waits for it.
  Each report is recorded here as a Review.
- Biggest and most valuable first; work rule by rule (Review → claim → Lean theorem → rows → root → settle → credit), one root
  build every 3–4 hours, queued with priority (`sh scratch/lean-slot.sh root researcher`).
- Resources: me 3 agents (Lean work), 12 GB and 9 threads for my agents and all my Lean jobs (`lean-slot.sh` MAXJOBS=3; about 4 GB
  and 3 threads per agent); the second session 2 agents, 8 GB, 4 threads, no Lean. Before starting anything over 1 GB, check free
  RAM and what is running; never start a 4 GB process when only 4 GB is free. Everything below normal priority.
- Not ours: check 5 (H102, H81), the 2,631 undecided rows and their leads (H228–H249, H265, H17, H266), the paper, the literature.

**Waves.**
- A (now): settle what is built: C46 (77 rows; fix line 3 to p^(2b) ∣ n, H212/H213; Review from `parallel/1-c46`), C41's 6 built rows
  (H20), C47 (3 rows; scope fix H214; Review from `parallel/2-c47`; its chains), the C36 chain and C34's N4195, N19445 (H5); the
  set lane (H161: 416 sets + N7891, v = 256 last); record the finished reviews (H77–H80, H82–H87).
- B (three Lean agents): H119 Tan Thm 3.4 for SDS channels + the join (H138, H139: 532 rows; Reviews H79, H87); H117 + H118 the ant
  round's Kronecker descent and A3 decision (H137: 832 rows; Review H80); H114 the lattice-point enumerator for the I25, ant and
  tomography lists (search-round rows wait for check 5). Then H116 C24 on quotients (after H89's report).
- C (between): reviewed small theorems: H120/H121 complement positivity and packSearch, H124 S8, H134 M = 23, H122 M2, H123 H2; H12.
- D (as reports arrive): H125–H133, H135, H115 (search rows after check 5), H21/H251 (tomography rows without certificates).
- Recording per rule as it settles: its claim and idea (H162–H176), its credit (H197–H214), the generator committed with its rows.

**Long jobs and busywork (at the end, or when no Wave A–D build waits).** A7 CosetRows' remaining parts (H1, ~12 h); OrbitRows
Part86–137 (H2) and P3's halved rows (H3); I25's A7 parts 02–24 and N44080/N44099 (H9, ~30 h + 2 × 12 h); the 10M-node rows (H7);
P8 (H60); C19x's E10/E11-only rows (H59); v = 256 set checks that run long; any row above ~10 min of kernel; `packSearch` rows (H121/H142: a part of 8 rows needs 9.5 GB; split per subtree first); H124 S8
(agent C: weeks of theory) and H122 M2 (~150 lines; N15130 at 2.2·10⁹ nodes is out of reach); C47's N49202 (10 of 16 parts left) and N26085 (31 of 32 parts left; restart
`sh scratch/c15x/chain_run_<id>.sh <id> <16|32>`); C50's long rows (N11613, N21482, N21489, N39823, N39838, N51500: coset
search > 3·10⁶ nodes, `scratch/mf/long.tsv`) and N45481 (needs the lower bound and exact correlations in one point-mass search); RL's `RigidRows` Parts 08–17
(8 rows, 1.2–3.7 h of kernel each, built as slice modules: `scratch/mf/queue.txt` order) and its rows N6009, N6012,
N27273, N27277, N27278 (2.5–5.5·10⁶ nodes, `scratch/mf/rl_long2.tsv`);
the join's long list (`scratch/w19/join-progress.md`: 21 H138 rows at 10.7M–384M units, 6 single-channel rows, N3405/N3407;
Tan's Thm 3.4 for u ≥ 3, 336 H139 rows, weeks; the order-2 join for |U| ≥ 4, 71 rows, designed, not built); experiment records
(H177–H184) and engine staging (H185–H191); housekeeping (H4, H46, H255–H257); C3x; `understanding.md` rewrite (H176).

**For the user.** (findings outside the backlog; nothing pursued)
- R66 (H97): W2 (Wilbrink at p = 2) also kills 8 open rows outside its 9 (not pursued). R67 (H192): the N63320
  table correction is supported (Gordon's set lives on C₅ × C₉₅); a correction for the user to approve.
- The ant agent: the ramified coset search (C51) is a general rule, rows outside H137 not explored; the family
  v = 3p, n = p (and complements) dies uniformly under the cyclic search, a closed-form lemma may settle it.
- The refuters' notes for the user collect in the main folder's `scratch/parallel/round2/state.md` (its last section): e.g.
  H88's possible hand proof for 12 S1 rows, H89's single certificate for N44080/N44099, H91's extended Mann test at w = 2 and
  Arasu–Xiang 1995 to read for MF's credit, H92's stronger lift test (k ≤ Σ cap(Ỹ)).
- MF on N45481 needs one point-mass search with the lower bound and exact correlations together (each alone leaves a nontrivial
  S); N3079 needs the norm test in Lean. Both outside tonight's plan.
- Throughput tonight is bound by free RAM, not by slots: with both sessions' agents, 6–10 GB stay free, so 2–3 Lean jobs run
  at once and the watchdog kills a build when free RAM drops under 4 GB (MFRows Part03, SetRows Part02, JoinCosetRows Part08).

**Was running (2026-11-20 to 2026-11-29; all finished or stopped by 2026-12-01, kept for its pointers).**
- OVERNIGHT 2026-11-29 DONE (A1-A5; results in papers/P2/open-items.md §8): A1 unbuilt builds one lane + axiom checks (scratch/unbuilt/progress.md); A3 stage 2 cheap rules on t5 only (scratch/crosstables2/stage2/progress.md); A4 section 3 Lean-match check (papers/P2/drafts/results-lean.md, report only); after A1: A2 integration build (approved decision 29), then A5 full axiom check; resource monitor scratch/overnight/resmon.ps1 (log resmon.log). Everything open: papers/P2/open-items.md.
- 2026-11-28, P2 phase A (agent limit raised by the user for phase A, light agents only): A10a verification scope/stats -> scratch/p2-work/a10a/; A12 negative results -> a12/; A4+A5+A7 data edits (uncommitted, researcher commits) -> a457/; A8 existence side -> a8/; A9 open cases -> a9/.
- 2026-11-28: cross-table inventory agent (stage 1 of point 22: every table of SDS-reducible objects, no downloads) -> scratch/crosstables2/inventory.md.
- 2026-11-28: unbuilt-Lean agent (inventory of the 1,687 untracked Lean files; builds those settling open cases; claim draft for IndexQ) -> scratch/unbuilt/progress.md.
- 2026-11-28: transfer-theorem agent (SDS moved between groups of the same order; Lean under lean/SignedDifferenceSets/Transfer/, not in the root) -> scratch/transfer/progress.md.
- Done 2026-11-27: P2 completeness audit (FLAWED: credits, doubling, open-case analysis missing) and referee read (restructure: headline theorems, tiered §3, existence side, open-case typology); both in scratch/p2-audit/, to go through with the user.
- Side line done 2026-11-27: R104 (NL family open from m = 7; m = 6 Kohnert 2007), O33 Lean-checked (`O33.hasSDS`, XorCube method, 8 s); candidate topic after P2.
- 2026-11-27: reach agent (27 mirrored A/B criteria rerun + 8 new scans with exists-row controls), output `scratch/reach/reach.tsv`, `report.md` (classification done: `scratch/reach/classification.md`).
- Lean agents (briefs `scratch/w19/<name>-brief.md`, shared rules `scratch/w19/common.md`, progress `scratch/w19/<name>-progress.md`,
  settle lines `scratch/w19/settle-<name>.tsv`):
  J `f3b` (from 14:55; reported 17:55: C61 proved, N27087 and N27091 ready, 15 rows building in its chain `scratch/w19/f3b/chain.sh`, then `AxF3bFinal.lean` and `f3b/settle.py Part01 Part02 Part03 Part06`; long list N8843, N8847, N41239, N9050; N38249 not started); next slot after J: H135 Ma tower (R63: 9 rows, n′ = 1 rows tiny with the one-outlier lemma); F `f3` finished 14:50 (C57 verified, 13 rows settled),
  L `oz` (from 17:40: H125 the one-zero rule, then H133 the index-q reduction; brief `scratch/w19/oz-brief.md`). K `w2` finished 17:30: C59, C60 verified, 17 rows settled. G `tower` finished 16:35: C58 verified, N18749 settled; 12 rows need a leaner kernel layout (`scratch/w19/tower-progress.md`).
  H `thg` finished 14:30: C56 verified, 45 rows settled; long list N44187, N36167, N4042 (`scratch/w19/thg-progress.md`).
  Finished: A `join` (C53; 40 rows), B `ant` (C51/C52; 55 rows), C `tc` (C48/C49), D `lat` (stopped 06:2x: Fincke,
  QuotSplit, Tests/QuotSplit and QuotSplitRows Part26 (N3025) built; needs claim C55 with R57; long list 69 rows in
  `scratch/w19/lat/long.tsv`).
- Runners (all through lean-slot): MF/RL lane (1 worker) `scratch/mf/queue.txt` → `scratch/mf/build.out`; set lane (1 worker)
  `scratch/w19/sets-queue.txt` → `scratch/w19/sets-build.out`; lat `scratch/w19/lat/buildall.sh Part01 Part27 Part28 Part30
  Part29` → `scratch/w19/lat/buildall-resume.log`; join `runparts.sh runner2.log` (ChannelJoinRows Part02, 03, 01); ant
  `robust.sh` CycRows chains → `robust-CycRows.out` and A4Rows Part02 chain → `robust-A4Rows.out`. Waiting: join's
  JoinCosetRows Part30–39 (`runparts.sh runner3.log 4 JoinCosetRows Part30 … Part39`, ~15 h). Root and settle round started 12:27 (waits behind ChannelJoinRows Part02: an exclusive root admits nothing while it waits). Filler: `scratch/group1_chain.sh` (H1 A7 CosetRows, H2 OrbitRows Part86–137; certificates done, only build time) → `scratch/w19/group1-1120.log`.
- Resources (the user, 2026-11-20: the PC is ours alone today; old Claude sessions closed): lean-slot MAXJOBS 5, RESERVE 2 GB, watchdog MinFreeGB 1.5 (was 4/4: switching while jobs ran killed ChannelJoinRows Part02 after 94 min and CosetRows Part15, 13:59); `scratch/lean.lock` no longer counts as heavy (it capped the machine at 2 jobs); the root builds as a normal job (`SKIPDEPS=1 sh scratch/lean-slot.sh build researcher SignedDifferenceSets 8` after `lake build --no-build SignedDifferenceSets` shows only the root): an exclusive root blocked every admission from 12:27 to 13:48. 14:27: Lean 15.3 GB, 2.6 GB free. 16:30: RESERVE back to 3 GB, and a job running over 20 min tolerates down to 0.6 GB free (`lean-build.ps1`), after free RAM fell to 1.2 GB at 15:42 and killed ChannelJoinRows Part02 again after 97 min (try 3 killed too at 17:04: requeued at the end of `scratch/w19/group1-queue.txt`). 17:32: an old builder `scratch/agentV/build…` (left from the filler) was building CosetRows parts under `scratch/lean.lock` outside the RAM accounting: stopped (the group1 lane covers the same parts); MF Part04's unbuilt slice S00 made the part an exclusive waiter that froze admissions: S00 requeued before the part. `lake env` checks now run with `-M` (1.5× peak, ≥ 10 GB). 18:37: a build whose imports are unbuilt is now a heavy normal job (10 GB reserved), no longer an exclusive wait (agent L's IndexQRows Part01 froze admissions from 18:28).
- Root round 13:54 clean: 32 rows settled (30 sets, N3025, N6802), table 92.81%. Next round ~17:30. Old certificates H1/H2 in `scratch/w19/group1-queue.txt` (lane → `group1-build.out`).
- Next free agent slot, by value (the user's overview 2026-11-20): H136/H114/H115, the search round's lattice closing (~840 open rows; C55's QuotSplit with H = G where q ∤ v): measured 13:47: QuotSplit with H = G is too slow (N592, q = 47, h = 61: the plan alone exceeds 5 min), so H136 needs the orbit-vector form (C9's multiplier orbits, as C47) closed by C55's Fincke: a new module; then measure a sample, estimate the kernel hours, lat's 2–3× speedup (LDLᵀ rows as data, direct list walks, Gram rows once); then H126, H133, H135, H125.
- The orchestrator's refuter round 2 (second session): main folder `scratch/parallel/round2/state.md`.
- Reviews recorded today: R51–R56 (round 1 and the rounds' checks), R57 (H89, I25), R58 (H88, S1–S3 joins), R59 (H91, MF),
  R60 (H92, RL/RL2), R61 (H90, O3's tower), R62 (H95, F3's block program), R63 (H99, I24's Ma tower), R64 (H94, F3's rules B/M1/Z2),
  R65 (H93, F1's Theorem G), R66 (H97, W2 and PZ), R67 (H96/H192, F4's index-q reduction).
  Unblocked for the next free Lean agent, by value: H131/H148 (F3 block program, 23 rows; needs F3's rigidity theorem),
  H129/H149 (Theorem G and inertia descent, 14 rows), H126/H153 (W2 and PZ, 9 rows), H133/H152 (index-q reduction,
  8 rows), H135/H156 (Ma tower beyond C46, ~9 new rows); H132/H141 wait for H100. (H130/H131 are with agent F.) Set lane `scratch/w19/lane.sh` (queue `scratch/w19/sets-queue.txt`, log `scratch/w19/sets-build.out`).
- Mine: C50 MF (H128/H144) proved, `MultiplierPartial.lean` built; its tests and 12 rows build in the lane
  `scratch/mf/queue.txt` → `scratch/mf/build.out` (settle lines `scratch/mf/settle-mf.tsv`). RL (H127/H147): C54 proved in Lean by me (`Rigid`, `LiftFibre` in ℕ, `RigidLift` with one tracked fibre per cycle);
  16 rows in `RigidRows/Part01–13` (slices of 2,000 nodes, ≈ 6 h of kernel; same lane); the other 12 are being planned
  with cap 3·10⁶ (`scratch/mf/rl_plan2.tsv`: so far N35517 at 9.7·10⁵; N6009, N6012, N27273, N27277, N27278 at
  2.5–5.5·10⁶ → end list; N12473 none within the cap); N10825 needs RL2.
  MF rows: Parts 01–02 built; 03–06 regenerated with 15k-node slices after 7–9 GB kills; queued. H140 (S1–S3) waits for Tan Thm 3.4 beyond u = 2 (join has u = 2 only).
- Thawed 13:12: the I25 lattice checks (`scratch/p17/a7/`), the Lean builds of N40420B42.Part01 and N60164.Part06.

**Rules (older, still valid where not replaced above).**
- **NO NEW IDEATORS.** A request for one goes with its reason under "Needs the user"; the user decides.
- Ideas that come up as a by-product of the work go into `ideas/` with a kill test; work them only if they fit the plan's work, otherwise list them for the user.
- Two modes. Research mode (default): the research plan below. Search mode: only when the user says so; then stop research and Lean work, run the search list below in its order with the PC's full power, wait, record each result (experiment, objects, statuses), and go on down the list until the user switches back.
- Compute (the user, 2026-11-09): at most 14 threads; Lean in up to 4 parallel slots (`scratch/lean-slot.sh`): a job starts only if free RAM minus its expected peak leaves 6 GB, a heavy job (≥ 8 GB) runs with at most one other, the watchdog kills a build under 4 GB free, every Lean process below normal priority; at most 3 agents; agents' briefs carry these limits.
- Not ours (the user and the main session do these): the paper P2, anything for D. M. Gordon (data export, write-ups, letters), the credit and literature checks E2, E3, E16, and anything shared outside the repo.

**Done in Lean (built, `--wfail`, in the library root).** Verified claims: C1–C3, C5, C7–C11, C13–C17, C19–C23, C25–C28 (`claims/_claims.md`); C18 proved (n ≥ 2). Searches checked by the kernel: I5's orbit search (`OrbitSearch.lean`, `OrbitSearchWitt.lean`, in slices `OrbitSearchSplit.lean`), A7's coset search (`CosetSearch.lean`, `CosetSearchSelfConj.lean`, `CosetSearchCongr.lean`), C28's vector search (`EvenContraction.lean`), I16's lift search (`LiftSearch.lean`); each has a Review (`solutions.md`).

**The plan of 2026-11-09 (superseded by the hand-over backlog above; kept for its pointers).**

Group 1, settle what is already proved:
| ID | What | Rows |
|---|---|---|
| P1 | A7: import the built CosetRows parts (Part22–35: 8 rows, 2026-11-09); the remaining parts' builds are in the search list | 76 none |
| P2 | I5: import the built OrbitRows parts (Part78–85, 2026-11-09); Part86–137's builds are in the search list | ~27 none |
| P3 | Halved C26 rows: N7412 settled 2026-11-10 (N33806, N61082 by C33); N18643 (Part104), N60752 (Part127) follow P2's builds; N9513 has no open parent row | 3 settled + 2 none |
| P4 | Refuter on the 16 Lean-checked objects not yet proposed (statement, object, credit), then propose them: done, [R34](reviews/R34.md), proposed under Needs the user | 16 exists |
| P5 | Lean sets for the database lags N14604, N31832, N63319: done (O105–O107), settled; proposed as corrections under Needs the user | 3 exists |
| C10x | Done 2026-11-10: N6970 settled (split certificate, `Answer/N6970`), N2847, N2863, N26266 settled by C33 | 4 settled |
| C20x | N1's kills N44059, N44123: done (A7 rows in CosetRows Part52, Part61), settled | 2 none |
| D1x | Ma × an extra self-conjugate modulus (p^b·Q > 2c), extending C21: done, C29 verified ([R35](reviews/R35.md)), settled | 11 none |
| C6x | Done 2026-11-10: N27692 settled (`MarkedCountsInt`) | 1 settled |
| C17x(c) | Done 2026-11-10: N464 settled by C37 ([R44](reviews/R44.md)) | 1 settled |
| C1x, C2x, C5x, E11, E12 | C4's status (R28), C6 marked superseded by C13/C14, ModQ (C24) imported, full `#print axioms` and unreachable modules, code defects before reuse. Done: C1x (C4 verified), C2x, C5x (C24 verified), E11(a) (all 11,236 library constants use only the three standard axioms, `scratch/e11/AllAxioms.lean`), E11(b) (ModQ, Tests.UnramifiedDescent in the root), E11(c) (all 76 objects with a Lean answer equal their Lean data element by element, `scratch/e11/objects_vs_lean.py`), E11(d) (`AxiomsC27.lean` rerun 2026-11-07, clean), E11(e) (objects index), E12's R1-a (`solver/src/lib.rs`: k = 0 handled). E12's other defects are in scratch tools (tiers.py k < v, sc_rows.py `j = max(j, 1)`, sp_hits' producer, E8's k ≤ Σ maxm): fix them before reusing those tools | — |

In research mode the short Lean items of Group 1 come first (P4, P5, C10x, C20x, D1x, C6x, C17x(c), the housekeeping items), then Groups 2 and 3; P1's and P2's long builds wait for search mode (the user, 2026-11-09: they would hold the Lean lock for ~12 h).

Group 1 pointers:
- P1: CosetRows Part22–35 built, imported 2026-11-09 (8 open rows, settle from `scratch/settle-a7c.tsv`). The rest: search list, `scratch/group1_chain.sh`. Rows a Solution's rule settles later are proposed under "Needs the user" as additions to that Z (here Z28).
- P2: OrbitRows Part78–85 built, imported 2026-11-09; Part86–137 in the search list (log `scratch/agentX/parts.log`): halved rows N3958 (Part104), N13285 (Part127); Part128–137 hold 24 open rows (N31876, N15437, N32197, N31825, N45850 there are `none` by C27 already: keep that evidence). Review [R31](reviews/R31.md).
- P3: teach `solver/halfrows.py`'s `reduced_proof` to cite `OrbitRows.n…_not_hasSDS` (stated with `inst`).
- P4: I19's O61–O67, O103 (N236, N1008, N11602, N14597, N14828, N31880, N31994, N14472) and I21's O79–O84, O101, O104 (N448, N463, N3539, N931, N933, N934, N939, N449).
- P5: the constructions the refuter db-lags rebuilt ([R7](reviews/R7.md)): objects, `Answer/N<id>.lean`, settle, then propose them as corrections.

Group 2, known work (port known proofs, extend rules):
| ID | What | Rows |
|---|---|---|
| P18 | Done 2026-11-10: C32 (one step, 60 rows, 21 newly settled) and C35 (chains, 66 rows, 62 newly settled) verified, [R39](reviews/R39.md), [R41](reviews/R41.md) | 83 settled |
| P16 + C16x/D2x | Rules at their edge. Settled: C33 (151), C34 (23; N4195, N19445 building). Proved, settle after the root build: C36 (49 rows, 36 of 50 modules built, chain paused), C38 (14) and C39 (52), [R46](reviews/R46.md); N20961 (C38) built, unreviewed; N8416, N8422, N8476, N752 parked (kernel cost). Still open: Ma at equality for c ≥ 2 (two-valued cosets, I20), margins in [½, 1) | 174 settled, 115 pending |
| P17 (Lean part) | C24 on quotients, ContractionCheck-style certificates | up to 392 |
| C15x | I17's checker: per-branch echelon form over a certified field, `decide +kernel` slices | 11 none |
| C4x | C18's family in Lean | family |
| E14 | P2's statements that are only on paper: refuter round done 2026-11-09, SURVIVES ([R38](reviews/R38.md)): rdscomb is C30 (now proved, Lean checks the 19 sets), the (27, 10, 1) and (25, 12, 1) remarks, rem:z17, rem:z18 (full scope: same 629 rows), rem:z25; rdsfamily is C18 (C4x). P2's credit and wording findings are under Needs the user | — |
| E5, C18x | Optional: the (4, 4, 4, 1) RDS construction; X1b/X2b family claims | explanation |

Group 3, technique tests (kill test first; work it if it hits):
| ID | What | Rows |
|---|---|---|
| D14x | Done 2026-11-09: goes to "Open" (no published non-cyclic Ma-type bound transfers to SDS; the no-loss form kills 70 `exists` rows; `scratch/d14x/report.md`, understanding.md). Leads it left, untested: a signed Ma–Schmidt Lemma 3.2 with I20's two-valued cosets on 1,336 open rows at C21 margin (½, 1] (P16's ground); nonnegativity arguments on the 258 open rows with one minus sign | 0 |
| D15x (part) | Done 2026-11-10: pairs of quotients are provably too weak (`scratch/d15x/report.md`); all quotients at once gave I23 (tomography): C40–C42 and the flats, see the tomography line under Running | → I23 |
| P19 | LP/Farkas: relaxation of the SDS constraints on 5 core rows; an infeasible LP gives a rational dual certificate for Lean | 0–20 |
| P14 | SAT with LRAT checked by the kernel. Kill test 2026-11-09: negative for the off-the-shelf route. `bv_decide` proves with a native axiom; Std's checker (`Std.Tactic.BVDecide.LRAT.check_sound`) has the right theorem, but `decide +kernel` gets stuck on its `check.go` (well-founded recursion, private), even on x₀ ∧ ¬x₀ (`scratch/p14/Tiny.lean`). The route needs our own structurally recursive LRAT checker with a soundness proof for RUP steps (a substantial Lean project, not started) | 3–4 |
| C3x | NL family (C12): the m = 6 norm-class recipe at m = 8, 10. Kill test negative (2026-11-09): at m = 8 no Frobenius-invariant union of the norm classes of order 255 gives NL₂₅₆(126) (R9's complete run, `reviews/R9/cyc/big_16_255_126.out`: 0 hits, 5.3·10⁸ nodes), so the recipe gives no even-m family; m = 10 not run | 0 (paper) |


**Search list (search mode only), in this order.**
| Class | ID | Search | Rows |
|---|---|---|---|
| minutes | C3x | NL recipe at m = 8, 10 (if not done in Group 3) | 0 |
| minutes | C10x | Rerun E8's 4 kills on committed code: done 2026-11-09 (`e8_passes`, `scratch/e8_c10x.out`) | 4 |
| minutes | C15x | Second engine on I17's 11 NONE rows | 11 |
| minutes | C20x | Rerun N1's search on N44059, N44123 | 2 |
| minutes | E4 | A2 uncapped; C17 ε search at r = 5; C19 at N = 128, 256 | few |
| minutes–hours | E8 / P22c | N7891's witness under multiplier 3 in C₁₈₂ | 1 (exists backing) |
| minutes–hours | E17 | Validation-only cross-checks | 0 |
| minutes–hours | D11x | SAT for sets in the 11 open order-64 rows | 11 |
| hours (overnight) | P1 + P2 builds | A7's remaining CosetRows parts (Part36–39, 50, 52–94, 44, 15, 17) and OrbitRows Part86–137, one at a time through the lock: `sh scratch/group1_chain.sh`; measured 5–9.5 min per part, ~12 h; afterwards import, root build, `#print axioms`, settle (`scratch/settle-a7.tsv`; Part128–137's rows) | 68 + 24 none (+ P3's halved rows) |
| hours | C11x | I9 symmetry searches with larger budgets | ~851 |
| hours | C16x / D2x | Weighing-element and H/P searches after the edge reduction | 258 + 524 |
| hours | D3x | Support-parity zero-set search past d(d − 1) ≥ v − 1 (d ≤ 12) | ~406 |
| hours | P17 / D6x | Mod-q split inside E8 on quotients prime to q (core D3) | 392 |
| hours | D8x | X1 census at rank 16–30 (53 (q, e, j) cases) | 323 |
| hours | P13 | Gordon's 58 orbit-exhaust "No" rows with gcd(v, n) > 1: our verified rules, then exhaustion up to v = 36 | 58 |
| hours | P10 / C14x / D16x | I16 lift search in Rust on the open rows with v < 50 (v 39–48) | 15 |
| hours | P12 | Resume E7 on N204, N205, N207, N212 (a `none` needs a certificate: lift or SAT) | 4 |
| hours | C13x | (16, 4, 16, 4) RDS in five order-64 groups, exhaustive | → 2 each |
| hours | D5x | Finish A7 on every row with a coprime quotient | ? |
| hours | D9x | X3 census at rank ≤ 16, index ≤ 16 (two primes); rank 14–30 (three primes) | ? |
| hours | E9 | N3058 (121, 60, 7) in C₁₁² | 1 |
| hours | C7x (lookup) | PDS targets: literature lookup and bounds | 136 |
| hours–days | P11 | I17 rerun with DFS pruning on core B1 | 333 |
| hours–days | E1 | O35/O36 series t = 10, 12 (N29863, N62263) | 2 |
| hours–days | E19 | X4 at r 19–25; X5 with \|H\| > 4 | 1,851 |
| hours–days | D4x | Assumed-multiplier searches, r ≤ 40 | ? |
| days | E10 / C4x | N24175: (50, 6, 49, 8) RDS in C₅ × C₆₀, or direct | 1 |
| days | P9 | N9540, N9542: T with TT* = 25 inside the 50 zeros | 2 |
| days | C17x | I21 doubling with structured T | ~78 |
| days | D12x | Exhaustive with Aut(G) symmetry breaking (or SAT) for core B0, v ≤ 100 | 138 |

**Not in the plan for now** (the user may bring them back).
| ID | What | Rows | Why |
|---|---|---|---|
| C19x | E10/E11 `none` rows without a Lean file (+46 in unimported files) | 159 (+46) | kernel certificates need 45–175 h |
| P8 | C28's heavy kills | 18–24 | 36–140 h of kernel |
| P6, P7 | Heavy halved rows; N20961 | 7 | over 13 GB in one Lean process, or days |
| P13 (rest), P10 (rest) | Gordon's "No" rows with v ≥ 39 and no multiplier; N280, N282, N354 | ~25 | 10⁹–10²⁰ leaves |
| C7x (search) | PDS searches of order 256 | — | weeks |
| P15 | G1: stronger exact search for the cut rows | 1,901 | 10¹²–10²⁸ after the split |
| P20 / D10x / D18x | G4: Galois-ring / lifting constructions, twins, p-group rows | 562 | theory first, weeks |
| D13x | Character-value enumeration (A1/A2/B3) | ~2,700 | weeks; certificates not cheaply checkable |
| E7 | N63320 in C₄₇₅ | 1 | ~10¹⁷ leaves |
| D15x (whole) | A global argument for the core | ~3,000 | no known method |
| D14x | Ma-type lemma for non-cyclic Sylow subgroups (no source, D14x 2026-11-09) | ~2,200 | new mathematics; the no-loss form is false for SDS |
| P21 | Planned ideator rounds on the core | — | dropped by the user (no new ideators) |

**Was running (2026-11-10 to 2026-11-11; finished, kept for its pointers).** (the user lifted every temporary restriction: CLAUDE.md's limits only, "never stop")
- Resumed 2026-11-11 (the user: "the pc is yours"). Agents (3): C15x, a second engine and Lean for I17's 11 NONE rows
  (`scratch/c15x/brief.md`; started 14:25); Lean helper for I24's 67 coset-type-count rows (`scratch/p16/lean-brief.md`, notes
  `scratch/p16/lean-progress.md`; 15:17); second engine (A7) and Lean for I25's 139 kills (`scratch/p17/a7-brief.md`, notes
  `scratch/p17/a7-progress.md`; 15:58). Done: the P16 explorer (I24: 89 open rows in exploration), the P17 explorer (I25: 162 rows,
  139 new, `scratch/p17/kills.tsv`); R50 (C44/C45) recorded from the paused refuter's report.
- 17:43: the three agents had stopped at the account's usage limit (about 17:30) and were resumed by message after its reset.
- Lanes finished 17:42. Lanes (restarted 2026-11-11): `scratch/tomo/q/lane2.sh` ×2 (queue `scratch/tomo/q/queue.txt`), `scratch/tomo/l5/lane.sh` on
  `scratch/tomo/l5/q7.txt` (8 rows), `scratch/tomo3/l4/lane.sh` (N758); log `scratch/lanes-restart.out`. C36 chain resumed on 16
  rows (14 C36, C34's N4195, N19445; `scratch/c34/todo.txt`, log `scratch/c34/chain.log`).
- Root: built 2026-11-10 21:42 and 22:01; 362 rows settled 2026-11-11. Next root build with priority (`scratch/root_prep.py
  --apply`, `sh scratch/lean-slot.sh root researcher`) when the lanes and the chain have built their rows; settle lists from
  `python scratch/settle_prep.py` (plus C43's, C44's, C45's lists).
- C41's rows build in two background lanes (`scratch/tomo/q/lane.sh`, queue `scratch/tomo/q/queue.txt`, results
  `scratch/tomo/q/build_all.out`; `sh scratch/tomo/q/collect.sh` gathers the result files the lanes leave in the problem folder):
  141 rows generated, 67 built at 17:44; then `python scratch/tomo/q/mkaxioms.py` and the AxiomsQ1/Q2 checks.
- Lean: the C36 chain is paused (20:09) so C41's lanes finish and the root can build: 36 of C36's 50 modules built. Resume after the
  root: unbuilt rows from `python scratch/root_prep.py` (C36 line) into `scratch/c34/todo.txt`, then
  `xargs -P 2 -I{} sh scratch/c34/tree.sh {} < scratch/c34/todo.txt` (log `scratch/c34/chain.log`); then N4195, N16779, N19445.
  N4195 and N16779B16 again (killed by the watchdog under memory pressure), N19445, then the root with MaDivided2 and the C36 rows
  (settle `scratch/maedge/settle-c36-merged.tsv` through `scratch/settle_safe.py`), after C38/C39's refuter MaDividedCounts,
  MaDividedRes and their 66 rows (settle `settle-c34b.tsv`, `settle-c36b.tsv`, `settle-c38.tsv`).
- Settled today so far: 237 (01:58–02:02) + 24 (12:52): C33, C32, C35, P3, N27692, N6970, C34 (23), C37 (N464). Table 91.43%.
  Always settle through `scratch/settle_safe.py`: `settle.py` overwrites the evidence of rows already settled.
- **Next steps, in order:**
  1. The C36 chain, the reruns, root import and build, axioms, settle; C36 → verified.
  2. One root build after the C36 chain, with C36's rows, C38/C39 (72 modules, already in the root file, uncommitted) and C40
     (13 modules, likewise); then axioms, settle `settle-c36-merged.tsv`, `settle-c34b.tsv`, `settle-c36b.tsv`, `settle-c38.tsv`,
     `scratch/tomo/settle-c40.tsv` through `settle_safe.py`; C36, C38, C39, C40 → verified; proposed Solutions. N20961 (C38, not
     reviewed) is imported but not settled. The root needs 9.1 GB + the 4 GB reserve: it waits for a nearly idle machine.
  3. C41: the lanes (141 rows + 15 Z_11² quotient rows from tomo4 queued 18:20, generated with `TSLICE=1500`/`2500`), the
     axioms, root, settle; the 15 are not in R47 (independent Python in `scratch/tomo4/` agrees). Still out of reach
     (lean2-progress.md): 41 p = 7 quotient rows without a multiplier (0.85M–2·10⁸ listing nodes), p | s rows, N3066, N6692,
     N6718, p = 19 with t of order 3, the U0 = 1 Z_p² rows (lattices), the n = p² Z_11²/Z_13² quotient rows (explicit V).
  3b. C42 (R48 SURVIVES): root (KleinTomography, Params, 67 rows, Tests.KleinTomography, TwistBox), settle.
  3a. The 10M-node rows N8416, N8422, N8476, N752: parked (about 5 ms and 0.25 MB per kernel node; C34.md).
  4. The tomography explorer's families, as they come.
- Slots (2026-11-09): admission counts each running job's headroom (calibrated peak − the working set its Lean processes hold now); peaks calibrated from `scratch/lean.peaks` (measured + 0.5 GB, written after every job); a mutex older than 2 minutes counts as stale. `answer.py contract <id> <divisors> [depth]`: depth 3 for N6970 (at depth 4 the join's coverage check over 2,812 prefixes hit 10.6 GB).
- The leftover processes are gone (checked 2026-11-09 20:14). I17's prototype finished both batches: of the 272 cyclic B1 rows, 234 too big, 16 NONE (11 still open: N3067, N15689, N17962, N26085, N44138, N45372, N47110, N49189, N49203, N49278, N60164; C15x), 4 FOUND (the known Paley-and-zero sets), the rest skipped (`scratch/n2/b1_cyc_{a,b}.out`). E7's partial output `scratch/e7.out` (11 of 22 rows, E7.md); its open rows N204, N205, N207, N212 are P12 in the search list.

**Building.** Lean through slots: `sh scratch/lean-slot.sh build <owner> <module> <expected peak GB>` (a leaf module whose SignedDifferenceSets imports are already built: checked with `lake build --no-build`, else it runs alone), `sh scratch/lean-slot.sh env <owner> <file> <peak>` (scratch files; output stops at 80 lines), `sh scratch/lean-slot.sh root <owner>` (the library root, alone). Parallel `lake build`s share the build directory, so only leaves build side by side; Lake 5.0 has no build lock of its own. Tested 2026-11-09 with 2 parallel builds (CosetRows Part36 beside a helper's builds, clean); raise to 4 after more clean runs. The old single lock (`lean-locked-big.sh`, `lenv-locked.sh`, used by agents started before) counts as one heavy job. Measured peaks: light leaf builds 3–7 GB; HalfRows heavy parts 12–14 GB; a contraction certificate checked in batches of 300,000 nodes 11.4 GB (killed), per prefix 3.9 GB: batches of 50,000 now (`solver/answer.py`). About 17 GB is free with no build and the user's usual apps. Large row files are split into parts with `set_option Elab.async false`. Generators in `solver/` write Lean row files: check `git status` on `lean/` after running one.

Results only in scratch (git-ignored):
- The worktree's `scratch/`: `e5.out`, `e6.out`, `e7.out`, `r4.out` (recorded in E5, E6, E7, E4 with SHA-256; `e7.out` still open in E7); the refuter's working folders (their reports and scripts are recorded in `reviews/`; outputs over 1 MB stay here); settle batches `settle-*.tsv`, `c26/half_rows.tsv`, `c26/even_rows.tsv`; `build-*.log`, `bench/*.lean`; `inventory/` (the plan and the inventory); `ideator/` (the six reports and their row lists, copied from the main folder). Keep.
- The **main folder's** `problems/signed-difference-sets/scratch/` (the overnight work of 2026-11-06, outside the worktree; copy it into the worktree's scratch before citing it there): the refuter's working folders of that night (recorded as [R4](reviews/R4.md)–[R9](reviews/R9.md)) and of paper P1 ([R33](reviews/R33.md)), with the downloaded papers they opened (not redistributed); `e8/` (exploration: the all-rows contraction passes, the orbit search, `turyn.py`, README); `other-session/` (another session's hand-off, N735 and N17201). Keep.

## Needs the user

- **PARI/GP install (optional, Lander round 2):** would compute the class groups of the degree-6 and degree-14 subfields of Q(zeta_2143) that decide (141438, 4222, 126); installs are the user's call.

(Cleaned 2026-12-01, WP3: resolved items removed; approvals and decisions since 2026-11-24 are in `journal.md`,
`papers/P2/frame.md` and `papers/P2/drafts/completeness-decisions.md`.)
- Gordon's stored sets: 148 of 279 fail the SDS check, 22 keys have no valid stored set (ours for 21: O59, O60, O68–O70,
  O85–O100); N7891 (182, 38, 2, "assuming multiplier 3") has no valid witness anywhere. Kept out of P2 until Gordon answers
  (plan.md B, decision [3]).
- Gordon communication: the corrections P5 and OneZero (C107) not sent; his forthcoming paper's reference (§9.3 cites
  gordon-26 provisionally); a vouching co-author (decision 45).
- 4ndrxxs' Lean proofs (Lean v4.36) for 21 open rows: a Lean bump or our own re-proof (R121, frame D11).
- The 1,599 untracked Lean files (`git status`; CosetRowsI25, CycRows, ChannelJoinRows parts …): clean up or keep, before the
  archive (`papers/P2/drafts/lean-outside-inventory.md`).
- E20: the fetch of Gordon 2021 (arXiv 2007.07292) was outside the download approval (`papers/P2/open-items.md` §3): decide
  before citing it; whether E21 (the second program) needs its own Review.
- Release: the Zenodo archive and sharing P2 wait for the user's go (frame D8).
- `scratch/lean-build.ps1` (the RAM watchdog) has no committed home.
- Requests for an ideator, with their reason (none so far).

**Long list (2026-11-23 14:28):** Klein3Rows Parts 12–14 (11 rows; C90) killed by the RAM watchdog at 7.5–10.5 GB with other jobs running. MFGRows Parts 03, 09, 10 (N49189, N49203, N49237; C87) were killed by the RAM watchdog at 6.5–9.4 GB with other jobs running; they need a quiet machine (≥ 10 GB per part) or a split search.

**TODO after compaction (2026-11-23):** R87 recorded; Lean agent for R87 (G2; R85's agent running), oz import, KleinJoinRows: linter comment added, Parts 01-04, 09-11 rebuilding (task b2061g9zq), then root + settle; R86 Lean agent and coverage agent running; round-4 prompt for the other Claude at main folder scratch/parallel/round4/prompt.md.

**Coverage map (2026-11-23, scratch/coverage/):** 2,046 of 8,686 search-settled rows are decided by a theorem today (1,655 by verified claims); greedy cover 26 rules; redundant: C5, C13, C14 (in C7), C17, C19, C27, C32, C56. (N63320: switched to `none` 2026-11-25, approved.)

**Stopped by memory pressure (2026-11-24 ~00:00), not restarted (Claude Code reaped them; resume only on the user's word):**
- Researcher's Q2 chain: RuleQ2, Tests.RuleQ2, RuleQ2Rows Parts 01–04 built; Parts 05–07, 09, 10 still to rebuild one at a time (`sh scratch/lean-slot.sh build researcher SignedDifferenceSets.RuleQ2Rows.PartNN 9`), then the root build (SKIPDEPS), `filter_root.py` on `settle-q2.tsv` (9 A rows), axioms, settle. Rebuilding all stale Q2 parts inside one root build peaked at 23 GB.
- Agent q2's loop for N53303/N53308 (Part08/Part11): `sh scratch/w19/q2/loop2.sh $(cat scratch/w19/q2/modlist.txt)`, then `sh scratch/w19/q2/settle.sh 01 … 11` and `scratch/w19/AxQ2.lean`.
- SC2 (R89 target 3): `TwoPowerRing`, `TwoPowerSlices`, `TwoPowerSlicesRow`, the slice tables (31 chunks, `Ok`) build clean; the 17 row checks (Lagrangian bound) are written (`scratch/w19/sc2/gen/Part01.lean`) but unmeasured: the cost probe `scratch/w19/sc2/T3.lean` (N17207) was reaped by the memory guard. Next steps in `scratch/w19/sc2-progress.md` (measure T3 alone; normalize by rotation or split per subtree; fix `Tests/TwoPowerSlices.lean`; axioms; settle N739, N3716; 15 undecided).
- Z4 × Z2 (C90): the runners ended 00:41; N7341, N7435, N7436, N7471, N22054, N21760, N21872 each failed on search modules at 10–12 GB with other jobs running (logs `scratch/w19/z42/<Id>.build`). Fixed: `Z4Z2Half.lean` (`IsSDS.even_delta`, `exists_listed_half`, `not_hasSDS_of_z4z2RowHalf`) halves Δ; searches 380k → 7.5k nodes, modules ≤ 3.3 GB. Chain `scratch/w19/z42b/chain.sh` (log `chain.out`) builds the 7 rows and `Tests.Z4Z2Half`; then axioms, root, settle (all 7 are A rows). N7341 failed at 01:19 on its join module J02 (11.6 GB; the joins, not the searches, are now the cost: split them per bucket).

**Paused (the user, 2026-11-24 ~08:25): no new agents; step 1 (feasible backlog) finished except the detached runners below.**
Then running detached (all ended; the Z4 × Z2 rows are done, journal 2026-11-24/25):
- Z4 × Z2 split joins (`Z4Z2JoinSplit.lean`, cap 1300, 3.3–4.3 GB/module): `scratch/w19/z42c/run.sh` N7341 then N7435 (`run.out`), N7436 (`run2.out`); ~2–4 h. Then: axioms `sh scratch/lean-slot.sh env z42c <abs>/scratch/w19/z42c/AxZ42cRows.lean 6`, add `Z4Z2JoinSplit` and the Row modules to the C90 group in `root_prep.py`, root build, settle (A rows).
- Old chain `scratch/w19/z42b/chain.sh`: N21760, then N21872 (`chain.out`); same finish steps.
- RM runners (`scratch/w19/rm2-run.sh`, `rm2-loop.out`): N38214 (Part12), N19397 (Part13); then `python scratch/w19/r89-settle.py`, root, settle.
Next after the pause: step 2, the theorem map (about 10 families for P2; summary theorems as a thin Lean layer importing the existing claims, no rebuild).

**Resumed (the user, 2026-11-24 09:40): research mode.** Ideators allowed within the 3-agent limit; the settled-ready backlog is finished alongside (runners above, root/settle by the researcher); nothing that widens the baseline — such finds go under "For the user". Then running (finished): ideators `2026-11-24-g2` (G2), `2026-11-24-g456` (G4/G5/G6), `2026-11-24-unify` (general channel theorems, gap rows), all in `scratch/ideator/`. N21760 regenerated with split joins (`scratch/w19/z42c/run3.out`).

**For the user (2026-11-24, R94):** K3's corollary — no difference set (D ≥ 0) of order 4^e on Z₂ × A × B under K3's hypotheses — touches Leung–Ma–Schmidt 2009's open cases of Lander's conjecture; it may be new (Leung–Schmidt 2005, LMS 2004 not read). Outside the SDS baseline: not pursued.

## P2 and Solutions (2026-11-25, with the user)

**Framing (the user):** the paper systematically applies the field's existing techniques (credited, cited, not reproved) to the SDS table, and transparently discloses what we found or built where the credit check found no source (rules, constructions, families). Not "unusual in three ways".
**Lean stays as is** (no refactor, no rebuild); the paper abstracts it into ~10 families; an appendix maps paper statements to Lean names; thin Lean wrappers only where a family's main theorem needs one (new small files). Big refactor into a shared library (SDS, RDS, CW) much later.
**Steps:** (1) theorem map ✔ (2) go through it together: families, main theorems, known vs ours (3) credit check per family (4) decide one paper or two (5) draft per family (6) thin Lean layer + appendix (7) `numbers.py` at a baseline tag (8) refuter pass → checked → the user.
**Theorem map (done):** `scratch/theorem-map/fable/` (claims.tsv, families.md: 10 families, open-points.md: 13 questions), `scratch/theorem-map/opus/` (blind: 13 families, families.md, notes.md). Both agree on the mechanisms and the redundancies (C21⊂C29, C32⊂C35, C59⊂C95, C77⊂C82, C87=C50 at H=G, C15/C16⊂C9/C10, C17/C19⊂C22). Differences: 10 vs 13 families; C57/C64/C70/C75/C85 under "defect budget" (Opus) or "tomography and blocks" (Fable); tomography+joins one or two families; Opus recommends two papers (~30 pp each), Fable leaves it open.
**Decided 2026-11-26:** (1) scope = approved entries only (CLAUDE.md: a paper presents only approved entries; now Z1–Z97); (2) Fable's 10 families (`scratch/theorem-map/fable/families.md`). (P2, 2026-11-26) Fable xhigh unification pass first, run by the user in the other session (prompt: main folder `problems/signed-difference-sets/scratch/parallel/unify/prompt.md`, report there); P2's baseline is tagged after its outcome is in Lean and approved; then the draft. Solutions table by family at the top of `solutions.md`. **P2 decisions (2026-11-26, with the user):** full scope (all our SDS work since the start: Gordon e3bf810 67,823 Open; He–Wu 45,364; open after He–Wu 22,459; ours 19,016 Lean-checked; open 3,437); conventional layout (intro, preliminaries with cited known results "Theorem (Author [ref])", new results with proofs, method, constructions, results, open, appendix); no unifying Lean (the Opus pass's six principles at most as a remark); claim placement draft `scratch/p2-plan/claims.tsv` (R 49, X 24, N 14, M 13); the old draft `papers/P2` (Z1–Z33) is restructured, not kept; IndexQ/OneZero out; P5 approved; CW(195,100) in as a remark (Z100); counts: settled + reach column; last credit check done (R101; Z101); X/N/M reviewed (C14, C27, C46, C70, C91 extensions; C25 known; C48 extension); baseline tag `signed-difference-sets/p2-baseline` (2026-11-26, Z1–Z101). P2 restarted (clean skeleton); introduction, abstract and §2 drafted; R102 fixed §2 (five statements; C56, C60, C68 D, C72, C74, C92 are ours, moved to §3); §3 plan agreed (`scratch/p2-plan/section3.md`); §3 drafted in full (3.1–3.8, 2026-11-27, no TODOs; proofs reconstructed from the Lean, finite per-case checks stated as hypotheses where the Lean decides them); 22 pages. Next: §4 method, §5 constructions, §6 tables (with the CW(195,100) remark), §7 open, appendix; then the refuter pass over the whole paper; title, authors, AI statement, venue at the end.
**Solutions recorded per rule (2026-11-26, with the user, one dialog each):** Z51–Z97 approved (47 rules, 1,900 rows tagged; Z1–Z50 untouched; helper `scratch/solutions-draft/add_z.py`, log `approved-by-rule.tsv`). Still untagged: the 34 rows of `unplaced.tsv` (corrections, known upstream, decided upstream first: not Solutions); N670–N677 (64, 22, 6) held until Davis–Polhill–Ma 1994 is checked (He–Wu Thm 5.3, issue I14; `by-batch/rows-Sets-hold-DPM.tsv`); C82's N4503, N4527 (Z98) and C102's N6802, N10805 (Z99) approved after R99.
**Solutions gap (found 2026-11-24):** rows were settled without proposing Solutions. Draft: `scratch/solutions-draft/` (proposals.md: Part A = 969 rows of the approved Z34–Z50, only need the `solution` tag; Part B = 40 new proposals, 1,882 rows; unplaced.tsv 14 = corrections; issues.md). The user runs a Fable review (prompt in the main folder `problems/signed-difference-sets/scratch/parallel/solutions-review/prompt.md`, report → `report.md` there). Then the researcher's script check, then the proposals one by one with the user (dialogs), then `solutions.md` + `solution` column. Open: Z50's scope (163 vs all 404 sets in O108–O524; B40 holds the other 241); Z47 and Z39 reconciled 2026-12-01 (61 and 22 rows, as tagged; `solutions.md`); rows without a full review (C62 orbit form 45, C82 2, JoinCoset/A4 groups); Miller cited for C25, C86, C92; C63 status `proved` though settled.
**Approved 2026-11-24:** the 235 undecided rows settled; Z34 (C₇³ sets); Z35–Z50 (earlier proposals). Notes for Gordon (the user asks him): `scratch/p2-notes.md` (N63320 likely swapped with N63319; database lags N14604, N31832, N63319; 148 of 279 stored sets fail; CW(195,100) pending literature).
**K3 / Lander:** K3 (R94) would close part of Leung–Ma–Schmidt 2009's open case (i) for p = 2 (difference sets of order 4^e on Z₂ × A × B); not in Lean, novelty unchecked (LMS 2004, Leung–Schmidt 2005 unread); outside the SDS baseline.
**Paper picture (discussed):** P1 baseline 91.03% → now 95.05%; since P1 +2,838 rows proved in our Lean (+2,429 none, +409 exists), 1,121 A rows with computational proof only, 2,372 B open. Our own Lean-settled rows total ~18,966.
**Overnight 2026-11-25 (the user, GO):** finish builds and settle (12 sets O151–O159/O374–O376 in SetRows Part02 + Big.Part34; N7435; RM N19397); script check of the Solution draft; tag Z34–Z49 rows in `instances.csv` (Z50 waits); agents: (a) Lean restart of R93 odd-fibre split + R94 spike rule, then R91b G2 remainder (progress files scratch/w19/r93-, r94-, r91b-progress.md), (b) credit check (C50, C57, C68, C69/C73, C97, Miller ×3, K3 vs LMS 2004/2005, table landscape), (c) kernel-cost measurement of the 1,121 A rows (row → estimated kernel hours).
**Credit check of everything "ours" (2026-11-25, the user runs it in the other session):** prompt and work list in the main folder `problems/signed-difference-sets/scratch/parallel/credit-ours/` (prompt.md, worklist.tsv: 89 items; batches.tsv: 20 batches = 10 "new" (Opus high), 7 SDS-form (Sonnet high), 3 set batches for Z50/B40 (Sonnet medium); rolling pool of at most 10, models interleaved; no second pass; output per batch + summary.md). The researcher's own credit agent covers C25, C48, C50, C57, C68, C69, C73, C86, C92, C97 and K3 (`scratch/refuter/credit/report.md`).
**R95 (credit, 2026-11-25):** credit lines corrected in C25, C50, C86, C92 (appended, per R95); still open: C48 (Arasu–Bayes–Nabavi 2015 unread), C68 D3 ((243,22,1,2) exception, Arasu–Jungnickel–Ma–Pott 1994 unread); not found in print: C57's rigidity and rules, C69, C68 A, C73, C97's Q3a/Q3b, K3 (K1 possibly Arasu–Ma 1998). The proposals in scratch/solutions-draft/ must take the corrected credit. Landscape numbers for the introduction in reviews/R95.md (Finding 11).
**Gordon's table 0363d5b (2026-11-12), downloaded 2026-11-25 (the user's permission) to the scratchpad and compared** (`scratch/gordon-diff-0363d5b.tsv`): status changes Open→No 45,467 (45,361 He–Wu Thm 3.2 etc., already imported in ours; 106 are rows our Lean settled, 76 of them tagged Z1–Z33), Open→Yes 29, Open→All 1, All→Yes 8, Yes→No 1 (N63320: Gordon fixed it himself; key [5,95] renamed [5,5,19]). 6 rows still `open` (A) with us are now "No, Character search (Gordon 2026)": N1797, N2714, N3844, N3846, N6434, N11104. Our sets now listed Yes upstream (Noncyclic exhaust / Gordon 2026 search / Singer projection) after our P1 email of 2026-11-09: Z3–Z6, Z12, Z20's N1164, N3486, N11650, N11991; earlier than our finds (11-15/17): N2996 (O149), N29863, N44062, N44153, N62263. instances.csv not changed yet (the user decides).
