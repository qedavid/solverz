# Handoff (2026-12-01, ~21:40): where we are, what must not be lost

Read first after a context reset: this file, then `papers/P2/roadmap.md` §0, `drafts/review-decisions.md`,
`drafts/open-items.md`, `drafts/completeness-decisions.md` (end), `state.md` (top).

## Working mode (the user)
- One by one, decisions in AskUserQuestion dialogs; explain in prose when asked "why/what"; do not rush.
- Agents: only with the user's go (currently: NO new agents except those the user starts explicitly). Fable for hard
  writing/maths, Opus otherwise. Keep 4 GB RAM free; one heavy Lean build at a time.
- "The field's way" is the standard for presentation decisions (Gordon, Leung–Schmidt, Tan, He–Wu as models).
- Commit after every step; pushes and Solutions need the user.

## Current activity: going through the structure review (`drafts/structure-review.md`, 108 findings)
- MUSTs: all decided (see review-decisions.md). SHOULDs: accepted as one batch except six choices:
  St5 split §6 (DONE: §6 Field descent, §7 Multipliers), St14 (DONE: notation paragraph, no glossary),
  St10 (DONE: appendices before references), Cv15 (DONE: classes 91/94/3/1,976/934), Vo8 (DONE: cite AI
  sources by account/platform), Cv30 (DONE: the group-ring equation aa^(−1) = n + μH in statements, δ for formulas on values, [g] only for
  group elements, no Iverson brackets).
- TASTE findings: DONE (16 as a batch; Cv1 title and Hd8 Introduction headings decided at C11; Cv21 Figure 1 dropped;
  En15 'Theorem 5.3 (slice congruences)'). The FIX PASS runs by `drafts/fix-plan.md` (its choices decided: §2 first,
  written in the main session and iterated with the user; then Fable agents in waves of at most three, each with
  the user's go; the user reviews each rewritten section when it is done).
- **Now:** §2's first version is in `build/main.pdf` pp. 4–8 (`drafts/fix/s02-preliminaries.md` records what was
  applied and four points of judgment); the user reads it and gives feedback; we iterate until style and frame are
  right, then the writing guide is fixed. Frozen draft: tag `signed-difference-sets/P2-pre-fix`,
  `build/main-pre-fix.pdf`. Statement list: `python drafts/fix/fixmap.py list`. Still to write in step 0: the
  destinations (`drafts/fix-map.tsv`), the work orders of the other sections, the guide (the user fetches
  Leung–Schmidt 2016, DOI 10.1016/j.jcta.2015.11.005, and Nelson–Swartz, arXiv:2507.23039).

## Decided shape of P2 (St1)
- ONE research paper (not a survey), Leung–Schmidt 2016 / Nelson–Swartz 2025 shape, EJC first; about 45–60 EJC
  pages (~20,000–30,000 words, about half of today's ~60,000). Now in EJC layout: 112 pages (main 1–72,
  appendices 77–112). Classical transfer compact (Results quoted as published + "Corollary (the form we use)";
  † for not formalized), new results in full, application to Gordon's table short, verification ~2–3 pp,
  ledger and per-case data in the archive. Writing guide = field best practice (model papers), no rigid rules.
- Order of work agreed: content/structure fix pass written in the new style from the start (no separate style pass),
  then a final polish; introduction + abstract (C11) planned together at the end and written by a Fable agent.

## Inputs the fix pass must apply
- `drafts/review-decisions.md` (all structure decisions), `drafts/source-check.md` (exact citation corrections and
  new credits: FMX 2016 first for O34, O35/O36, (399,313,192); Arasu–Davis–Jedwab for rem:defect; Turyn for
  prop:maedge's method; ALMNR Thm 2.3 = doubling, Type II in almnr06; "covering extended building sets"; Pott
  citations), `drafts/completeness-decisions.md` (WP1 items, night decisions: Theorem A full remark with the 4
  conditional cases; McFarland sentence R122; DDG sentence R125; signed-Lehmer remark C114/R126 wording; He–Wu
  credit for thm:pds (R129)), `drafts/evidence-log.md` (15 wording items, four false "only this criterion"
  examples), `drafts/support-audit.md` (U items), B1's pointer list (`drafts/b1-log.md`), the appendix order
  (A further criteria, B searches, C tables, D Lean index), St3/St7/Mt10 moves, En5 counterexamples printed.
- Fold: state as a standard lemma with proof, no first-source claim (Arasu–Dillon 1999 unobtainable).
  thm:rigid: claim only the signed form (Lander §4.4 unobtainable).

## Results waiting to be recorded
- Ten new settled cases approved as four Solutions (N28227; N16674, N16721, N41357, N61286; N51446, N60368;
  N23549, N23579, N3985), R129 SURVIVES. Before solutions.md: run `lake env lean
  problems/signed-difference-sets/scratch/r-batch11/Batch11.lean` from the worktree root (needs ≥ 8 GB free) and
  a root `lake build --wfail`. Then new baseline tag.
- New claims: C113 (E-pattern, 4 rows in Lean, 23 to go; N341 rerun: `FREE_MB=9216 sh scratch/epattern-lean/b.sh
  SignedDifferenceSets.MaEPatternFullRows.Part01 5`), C114 (signed-Lehmer), C115 (Arasu–Ma non-cyclic, Lean 4–5 d).

## Running (detached) at handoff
- 4ndrxxs compile (scratch/night1/4n/, ~350/498 modules) → cases4n.out (21 cases) → heavy lane chained
  (N36257, Part30, MFG ×3) → ax_batch2.out.
- Line tomography agent (lists; 17 heavy rows queued for a quiet night; E38).

## Everything else open
- `drafts/open-items.md` (compute/Lean list, paper steps, user decisions, release, maintenance).
