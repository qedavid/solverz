# Overnight plan (2026-12-01)

Read-only planning from the records; nothing run. Sources: `completeness-decisions.md` (the overnight list),
`lean-outside-inventory.md` (= **inv**), `completeness-a.md` (= **ca**), `completeness-b.md` (= **cb**), `ideas/I23.md`,
`claims/C112.md`, reviews R63, R89, R109, R116, R120, R121, `scratch/tomo/*-progress.md`, `scratch/overnight/a2.md`,
`scratch/crosstables2/stage2/progress.md`, `scratch/johnson-cert/rows.tsv`, `scratch/pds-lookup/targets.out`.

**Budget.** 32 GB − 4 GB spare = **28 GB**; 16 − 2 = **14 threads**; one GPU job (nothing below needs the GPU). Each agent
process ~0.5–1 GB. Lean kernel checks of one module are ~1 thread. Measured hazards: the user's VS Code Lean server ~6.5 GB,
Explorer once ~9.8 GB (inv §4); leftover Python PID 14996 (`exists_ctl.py`, since 2026-11-23) still listed in state.md:
check it before the night.

Kinds: **T** thinking (agent reasoning, little compute), **C** computation, **L** Lean build. Lanes: **H** the one heavy
Lean lane (> 6 GB), **l** a light Lean lane (≤ 6 GB, paused while H is above 8.5 GB), **cpu** Python/Rust.

## 1. Items

| Item | What, in one line | Expected result | Peak RAM / threads / disk / wall (source) | Kind | Shares with | Needs first | Model | Value per hour |
|---|---|---|---|---|---|---|---|---|
| Johnson 232 (WP2.1, D3) | generate `JohnsonSets/` from his sets (232 of 232 pass `cert.py`), build, axioms, root | 232 cases `exists` (his); open 3,330 → ~3,098; new baseline tag | unknown per module (split at v ≥ 200, `SHIFT_OPS` bounds it; guess ≤ 6 GB); 1 thr; 2–4 h incl. root (cb 44); root alone 80 s, 2.7 GB (a2.md) | L (H) | everything but MFG | running now (slot 3); finish tonight if not done | Opus | ~60–115 cases/h; headline number |
| WP2.2a QuotSplitRows.Part30 | build the untracked part (7 rows) | +7 cases | 6–10 GB, 1 thr, 40–80 min (inv §2) | L (H) | l, cpu, T | none | Opus | **~7 cases/h** |
| WP2.2b KleinJoinRows.Part05 fixed | regenerate without N58697's false certificate; best split: N23549+N23579 / N3985 | +3 (N23549, N23579 minutes; N3985 2.4 h) | ≤ 6 GB, 1 thr, ~2.6 h + ~30 min fix (inv §2, cost.tsv) | L (l) | H (not MFG), cpu, T | regeneration (edit of an untracked generated file) | Opus | 2 cases in ~0.3 h, then 0.4/h |
| WP2.2c TomographyQuotRows.N36257 | build the tracked row (twin of N36167) | +1 | ~8.5 GB, 1 thr, ~50 min (twin: 2,790 s, 8.3 GB) | L (H) | l, cpu, T | none | Opus | ~1.2 cases/h |
| WP2.2d MFGRows Part10, 09, 03 | three orbit exhausts | +3 (N49237, N49203, N49189) | 10–11 GB, 1 thr, ~1.5–2 h; killed twice beside other jobs: **quiet machine** (inv §2) | L (H) | cpu ≤ 4 GB, T only (pause l) | none | Opus | ~1.5–2 cases/h |
| WP2.2e JoinCosetRows Part36, 37 fixed | drop the duplicate row theorem from S11/S16, build slices then part | +2 (N51446, N60368) | ≤ 5 GB (slices 4.1 GB), 1 thr, ~1.2 h + ~1.7 h (inv §2) | L (l) | H (not MFG), cpu, T | 10-min fix | Opus | ~0.7 cases/h |
| WP2.2f Klein3Rows.Part07 | 3 rows, 30–90 min each | +3 (N33765/6/8; also in WP2.4's 15 and the PDS targets) | ~6 GB, 1 thr, 1.5–3 h (inv §2) | L (H or l) | l/H, cpu, T | none | Opus | ~1.3 cases/h |
| WP2.2g RigidRows Part16, Part17 | 33 + 37 slice runs | +2 (N35519, N64824) | ≤ 6 GB, 1 thr, ~4.5 h + ~5 h; stoppable between slices (inv §2) | L (l) | H, cpu, T | none | Opus | ~0.2 cases/h; good filler |
| WP2.2h Klein3Rows Part05, 06 | 2 + 2 rows, 1.3–1.5M join tries each | +4 | ~6 GB, 1 thr, 7–15 h (inv §2) | L (l) | H, cpu, T | none | Opus | ~0.3–0.5 cases/h |
| WP2.2i Klein3Rows Part08, 09, 10 | 7 rows, 1.7–1.8M tries each | +7 | ~6 GB, 1 thr, 17–34 h (inv §2) | L (l) | H, cpu, T | none | Opus | ~0.2–0.4 cases/h |
| WP2.3 line tomography, Z_p² | certified line lists (DFS / U0 orbits / lattices), rows through C40/C41, build | **29** open, not 10 (I23 status: p = 11: 5, 13: 5, 17: 2, 19: 17); also lifts rem:localglobal's "no proof" | lists: cpu, p = 19 lattice parts ~6 h each, 3 parts for N35706/N35778 (I23); rows: 2.5–8 GB, 1–10 min each, p = 13 heavier (mirror 8.66 GB; N6692/N6718 ~964K nodes, split needed) (tomo/lean*-progress); RAM of the lattice runs unknown | C then L | cpu with all; rows in l (p = 11/17) or H (p = 13/19) | none (C40–C45 in Lean) | Opus | ~0.3–0.6 cases/h over 3–5 nights; largest bulk |
| WP2.4 Theorem A orbit tests | test whether Johnson's extra multipliers kill the 15 rows (R120 §6) | decision: full remark + our Lean lemma or not (WP4.4); kills here are exploration only | small RAM; 2–8 thr; 2–4 h (cb 37); held off by day for CPU | C | all | none | Opus | decision; high per hour |
| WP2.5 C63 E-pattern | new theorem (N341 at j = b = 1, n′ = 4) → refuter → Lean → certificates | up to 6 (N341 (48,42,6), N1824, N6058, N6059, N20958, N16721); N341 is among the smallest open; N6058/N6059 would replace two infeasible ImageRows builds | thinking first; then 10⁵–10⁷ kernel nodes (R63), RAM unknown; 1–2 days (ca C63) | T then L | all | none | **Fable** | ~0.2–0.4 cases/h, high for tab:smallest |
| WP2.6 ramified Turyn (Lean) | Lean Turyn lemma for ramified p, then T-A7q rows | +2 (N10153, N33149); serves thm:ramified | light; a day or more (cb 16) | T + L | all | none | Opus | ~0.1 cases/h; low priority |
| WP2.7 C112 in Lean | R116's route: FieldDescent `hfix`, Kronecker inversion, Tomography line sums; 1,200–2,000 lines | +7 (N31881 … N32097, v = 343 twins) | light builds (library-style, ~3 GB guess); 3–6 days (C112, R116) | T + L | all | after the cheaper items (decision) | Opus (paper proof done) | ~0.1 cases/h; multi-night |
| WP2.8 McFarland in Lean | M-function form (n₁ < n), reusing MultiplierWitt; needs LMS Thm 3.2 | decision value (§6 wording); no case counted | light; "days" for LMS 3.2 (cb 26), 1–2 days (decisions) | T + L | all | the paper proof (running, Fable) and its refuter | Opus (Lean) | decision only |
| WP2.9 PDS builds | build sets from matched PDS, Lean-check as set modules | unknown: the lookup lists **58** open rows on 17 parameter sets (`targets.out`; the decisions say 49); WP1.10's text | set checks ~minutes each, ≤ 6 GB (guess, as Johnson) | C + L (l) | all | the lookup (running) finds constructions | Opus | 0 to tens of cases; unknown until the lookup |
| WP2.10a C34 | cheaper leaf check, then kernel per row | +2 (N8416, N8422) | > 6 GB per batch, 6–10 h kernel per row as is; 1–2 days dev + ~1 day kernel per row (ca C34) | T then L (H) | after dev: H only | dev first | Opus | ~0.05 cases/h |
| WP2.10a C58 | leaner kernel layout (per-check running sums) for 12 image-search rows | up to ~10 (N2447, N45034 …; check open count first) | unknown; 1 day + kernel (ca C58) | T then L | all, then l/H | count still-open | Opus | ~0.2–0.4 cases/h |
| WP2.10a C41 + U0 | C41 with the larger multiplier group | up to 34 exploration kills (count still-open first) | light; ~1 day (ca 11) | T + C + L | all | count first (minutes) | Opus | up to ~1 case/h if most still open |
| WP2.10b C78 G2 | formalize rule G2 (R81) | ≤ 6 (check open) | light; ½–1 day (ca C78) | T + L | all | none | Opus | ~0.3–0.5 cases/h |
| WP2.10b C57 N38249 | rule B on PG(2,5)'s 31 lines + "6-point blocking set is a line"; ~250 lines | +1; needs a refuter first | light; ~1 day (ca C57) | T + L | all | refuter on the paper argument | Opus | ~0.1 cases/h |
| WP2.10b C50 N3079 | MF's norm test in Lean | +1 (121,81,12), smallest v of its group | light; ~1 day (ca C50) | T + L | all | none | Opus | ~0.1 cases/h |
| WP2.10b C54 N10825 | RL2 (two contractions; R60) in Lean | +1 | light; ~1 day (ca C54) | T + L | all | none | Opus | ~0.1 cases/h |
| WP2.11 doubling targets | structured searches for T (N9540/42 in the (99,49,24) zeros; N16017/18, N16152; N9799/9829; N963) | constructions (`exists`) or recorded failures; 0–8 cases | CPU-heavy, days each (ca 12); RAM unknown | C (+T design) | cpu share | none | Fable (search design), Opus (runs) | low, uncertain |
| WP2.11 N24175 | search an RDS (50,6,49,8) in Z5 × Z60 for thm:rdsminus | +1 or nothing | hours (cb 2) | C | all | none | Opus | low |
| WP2.12 C88 bundle | signed Arasu–Ma non-cyclic (S1 on ℤ[ζ_p][H]), with C76/C72 non-cyclic V | up to ~5 (N25493, N25503, N54221; N43541, N54604) | thinking; days (ca 13) | T then L | all | none | **Fable** | low, theory |
| WP2.12 C71 count | count the still-open B rows; do it only if ≥ 10 | decision; then ≈ 1 day | minutes for the count | C | all | none | Opus | count: high per hour |
| WP4.8 4ndrxxs | own Lean v4.36 toolchain + Mathlib cache (approved), `lake build --wfail`, `#print axioms`; our library untouched | up to 21 cases (18 decided nowhere else), as theirs, Lean-checked by us | 498 files, 4,161 `decide +kernel` (R121); cache ~5 GB to F: (~1 min at 100 MB/s); build time and RAM **unknown**: cap Lake's parallelism, watchdog on | L (H) | H alone | download set-up | Opus | potentially ~5+ cases/h; uncertain |
| WP4.10b DDG | finish the 20 of 239 (G, N) pairs (`t3/ddg.py`), record as Experiment, refuter pass | one careful §9.5 sentence | small CPU; ~half a day (cb 54) | C + T | all | none | Opus | decision (one sentence) |
| WP1.20 N51446/N53236 | our own exhaustive re-run of R89's RM search (1.3e7 / 9.3e6 nodes), as an Experiment | label E for 2 cases (still open); moot for N51446 if JoinCosetRows.Part36 builds | small RAM, few threads, 1–2 h (decisions; rm2-progress) | C | all | run after WP2.2e (skip N51446 if it settled) | Opus | decision/labels |
| Lander side quest | integer functions on small quotients of Z2 × V with an odd fibre (validate first) | route dead ~55–65 %, none in range ~20–25 %, partial ~5–10 % | small; half a day to a day (decisions) | T + C | all | none | **Fable** | low expected; "maybe" |

Overlaps: N33765/6/8 (WP2.2f, WP2.4, PDS targets); N6058/N6059 (WP2.5 and the infeasible ImageRows); N2447 (C58 and
ImageRows); N11613 (WP2.2a and C50's long list); N51446 (WP2.2e and WP1.20). Settling one route makes the others moot for that case.

## 2. Tonight (≈ 10 h, 4 agents)

| Agent | Model | Items, in order | Peak RAM | Threads |
|---|---|---|---|---|
| 1 lane runner | Opus | **H:** Johnson's remaining builds + root (if not done) → Part30 → N36257 → MFG 10/09/03 (l paused) → WP4.8 4ndrxxs with what is left (stop at 06:00-ish if unknown RAM grows). **l** (only while H ≤ 8.5 GB): JoinCosetRows 36/37 fixed → KleinJoinRows.Part05 fixed (N23549+N23579 first, then N3985). Axioms after each; import into the root after both. | H ≤ 11 + l ≤ 6 = 17 GB (11 GB alone during MFG) | 2 |
| 2 E-pattern | Fable | WP2.5: the theorem for N341 and its siblings on paper, kill test, certificate sizes; hand to the refuter in the morning | ~1 GB | 1 |
| 3 tomography | Opus | WP2.3: certified line lists for the 29, cheapest first (p = 11, 17, then p = 13 with split searches, then p = 19 lattices); row files generated, builds queued for night 2 | cpu ≤ 4 GB (guess) | 6 |
| 4 small computations | Opus | WP2.4 Theorem A orbit tests (2–4 h) → WP4.10b DDG 20 pairs + Experiment (~4 h) → WP1.20 for N53236 (and N51446 if Part36 failed) (1–2 h) | ≤ 2 GB | 4 |
| **Total** | | | **≤ 24 GB** with agents; 11 GB phase during MFG | **13** |

Expected by morning: Johnson's 232 (if unfinished), +7 Part30, +1 N36257, +3 MFG, +2 JoinCoset, +3 KleinJoin.Part05 (=
**+16** of the 52, all Lean-checked), 4ndrxxs' 21 if its build fits, the Theorem A decision, the DDG sentence, WP1.20's labels,
29 tomography certificates on the way, and the E-pattern theorem drafted. If agent 4 finishes early: WP2.12's C71 count and
WP2.10a's C41/C58 open counts (minutes each).

## 3. The following nights

| Night | H / l lanes | Agents (≤ 4) |
|---|---|---|
| 2 | H: WP4.8 if unfinished; WP2.3's p = 13/19 rows; Klein3Rows.Part07. l: WP2.3 p = 11/17 rows; WP2.2g RigidRows.Part16 | WP2.5 → refuter → Lean (Fable/Opus); WP2.9 PDS builds if the lookup matched; WP2.10b C78 G2 then C50 N3079 (Opus); WP2.7 C112 starts (Opus) |
| 3 | H: WP2.5's certificates; WP2.3 leftovers. l: RigidRows.Part17; Klein3Rows.Part05 | WP2.7 C112 (cont.); WP2.10b C54 RL2 then C57 (refuter first); WP2.10a C41 + U0 (if many open) or C58; WP2.8 McFarland Lean (after its proof and review) |
| 4 | l: Klein3Rows.Part06; H: C58 rows | WP2.7 (cont.); WP2.10a C58 / C34 leaf check; WP2.6 ramified Turyn; Lander side quest (Fable) if wanted |
| 5+ | l/H: Klein3Rows 08–10 (17–34 h; filler); C34's two rows (~1 day of kernel each) | WP2.7 to the end; WP2.12 C88 bundle (Fable) and C71 if ≥ 10; WP2.11 doubling targets and N24175 (CPU, last: lowest value per hour) |

Not on this PC as generated (inv §4): Klein3Rows 12–14 (split per bucket first), N9050, ImageRows ×5 (N6058/N6059 may go via
WP2.5), N18641, N52090, N53236 (Lean; WP1.20 gives it an E label instead).
