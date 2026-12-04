# Lean files outside the root for open cases (inventory, 2026-12-01)

Read-only survey; nothing built, nothing committed. Scripts: `scratch/lean-outside/inv.py` (module closure outside the
root, git, olean, sorry/native_decide, size) and `scratch/lean-outside/untracked.py` (untracked files by the cases they
serve; output `untracked.json`).

## 1. The 52 cases and where the number comes from

`\openLeanOutside` = cases of `data/census/open.tsv` (3,330) whose stage in `data/open/typology.tsv` is
`lean-row-outside-root`. `typology.py` sets that stage when the case is listed in `scratch/unbuilt/inventory.tsv`
(snapshot 2026-11-28 13:59) **and no verified rule kills it** (a rule kill wins: such cases count in `\openRuleFires`).
Rechecked against today's tree: the 51 cases with a named row theorem outside the root plus N36257 (its file proves it
through `tpart_*` lemmas) are exactly the 52; the only other open case with a row file outside the root is N16674
(TanJoinRows.Part06, 162 modules), counted under rule fires (Rule T). N16721 and N41357 (named in completeness-a row
"Klein3Rows 12–14 …") are **not** in the 52: rule stage, and they have no Lean file.

| Case | Key | Module(s) (under `lean/SignedDifferenceSets/`) |
|---|---|---|
| N2447 | SDS(108,92,56,[6,18]) | ImageRows/N2447 |
| N3985 | SDS(132,108,8,[2,66]) | KleinJoinRows/Part05 |
| N6058 | SDS(160,150,50,[2,2,40]) | ImageRows/N6058 |
| N6059 | SDS(160,150,50,[2,4,20]) | ImageRows/N6059 |
| N7338 | SDS(176,44,8,[2,2,2,22]) | Klein3Rows/Part05 |
| N7339 | SDS(176,44,8,[2,2,44]) | Klein3Rows/Part05 |
| N7388 | SDS(176,106,6,[2,2,2,22]) | Klein3Rows/Part06 |
| N7389 | SDS(176,106,6,[2,2,44]) | Klein3Rows/Part06 |
| N9050 | SDS(192,184,120,[2,2,2,24]) | FibreQuotRows/Part07 (+ Q8x2x2a3K14) |
| N11613 | SDS(217,144,10,[217]) | QuotSplitRows/Part30 |
| N18641 | SDS(264,104,4,[2,2,66]) | Klein3Rows/Part11, KleinJoinRows/Part06 |
| N20748 | SDS(279,238,27,[3,93]) | QuotSplitRows/Part30 |
| N20749 | SDS(279,238,27,[279]) | QuotSplitRows/Part30 |
| N20786 | SDS(279,261,50,[3,93]) | QuotSplitRows/Part30 |
| N20787 | SDS(279,261,50,[279]) | QuotSplitRows/Part30 |
| N23549 | SDS(296,256,60,[2,2,74]) | KleinJoinRows/Part05 |
| N23579 | SDS(296,284,88,[2,2,74]) | KleinJoinRows/Part05 |
| N23766 | SDS(297,201,38,[3,99]) | QuotSplitRows/Part30 |
| N23767 | SDS(297,201,38,[297]) | QuotSplitRows/Part30 |
| N33765 | SDS(352,40,4,[2,2,2,2,22]) | Klein3Rows/Part07 |
| N33766 | SDS(352,40,4,[2,2,2,44]) | Klein3Rows/Part07 |
| N33768 | SDS(352,40,4,[2,4,44]) | Klein3Rows/Part07 |
| N33800 | SDS(352,108,8,[2,2,2,2,22]) | Klein3Rows/Part08 |
| N33801 | SDS(352,108,8,[2,2,2,44]) | Klein3Rows/Part08 |
| N33802 | SDS(352,108,8,[2,2,88]) | Klein3Rows/Part09 |
| N33803 | SDS(352,108,8,[2,4,44]) | Klein3Rows/Part09 |
| N33857 | SDS(352,142,42,[2,2,2,44]) | Klein3Rows/Part10 |
| N33858 | SDS(352,142,42,[2,2,88]) | Klein3Rows/Part10 |
| N33859 | SDS(352,142,42,[2,4,44]) | Klein3Rows/Part10 |
| N35519 | SDS(360,303,14,[360]) | RigidRows/Part16 (+32 slices) |
| N36257 | SDS(363,333,54,[11,33]) | TomographyQuotRows/N36257 |
| N37218 | SDS(368,338,14,[2,2,2,46]) | Klein3Rows/Part12 |
| N37219 | SDS(368,338,14,[2,2,92]) | Klein3Rows/Part12 |
| N44802 | SDS(400,310,210,[2,200]) | ImageRows/N44802 |
| N44803 | SDS(400,310,210,[4,100]) | ImageRows/N44803 |
| N49189 | SDS(419,210,7,[419]) | MFGRows/Part03 |
| N49203 | SDS(419,229,54,[419]) | MFGRows/Part09 |
| N49237 | SDS(419,290,17,[419]) | MFGRows/Part10 |
| N51446 | SDS(429,357,249,[429]) | JoinCosetRows/Part36 (+12 slices), RMRows/Part16 |
| N52090 | SDS(432,230,34,[2,216]) | KleinJoinRows/Part15 |
| N53236 | SDS(434,416,160,[434]) | RMRows/Part15 |
| N58697 | SDS(456,116,16,[2,2,114]) | Klein3Rows/Part12, KleinJoinRows/Part05 |
| N60368 | SDS(462,297,72,[462]) | JoinCosetRows/Part37 (+17 slices) |
| N64824 | SDS(480,293,4,[480]) | RigidRows/Part17 (+36 slices) |
| N69551 | SDS(496,220,24,[2,2,2,62]) | Klein3Rows/Part13 |
| N69552 | SDS(496,220,24,[2,2,124]) | Klein3Rows/Part13 |
| N69576 | SDS(496,234,38,[2,2,2,62]) | Klein3Rows/Part13 |
| N69577 | SDS(496,234,38,[2,2,124]) | Klein3Rows/Part13 |
| N69686 | SDS(496,306,110,[2,2,2,62]) | Klein3Rows/Part14 |
| N69687 | SDS(496,306,110,[2,2,124]) | Klein3Rows/Part14 |
| N69736 | SDS(496,334,138,[2,2,2,62]) | Klein3Rows/Part14 |
| N69737 | SDS(496,334,138,[2,2,124]) | Klein3Rows/Part14 |

Every case has a Lean file, so **task 3 (cases with no Lean file) is empty** for the 52.

## 2. The files (30 target modules, 128 modules with their slices)

Common facts, all 128 modules: **none has a current `.olean`** in `.lake/build/lib/lean/` (no stale one either);
**none contains `sorry` or `native_decide`** (comments stripped; the 2026-11-28 scan of their closure also found no
`axiom`, `implemented_by`, `extern`, `ofReduceBool`); **none is imported by the root** (nor by anything the root imports).
Their non-row imports (criteria: Klein3, KleinJoin, QuotSplit, RigidLift, TomographyQuot, MultiplierPartialG,
CosetSearchWitt, FibreQuot, …) are all in the root's closure, so each builds on top of the current library.

Records: `scratch/unbuilt/progress.md` (builds 2026-11-28/29), `scratch/kernel-cost/cost.tsv` (est. kernel hours from
the search's node count), `scratch/build-SignedDifferenceSets.<M>.log` (empty log = killed before Lake printed),
`scratch/w19/{r87,lat,f3b,tower,g2b,r89,rm2}-progress.md`, `state.md` line 290, `scratch/refuter/R5-…`.

| Module | Cases | Git | Size | Earlier attempts | Expected kernel resources |
|---|---|---|---|---|---|
| TomographyQuotRows/N36257 | N36257 | tracked | 102 KB | log 2026-11-11 empty (no result recorded); in progress.md's "left for a long run" on cost.tsv's 12 h (that estimate is the LAT search's, not this file's) | its twin N36167 (101 KB, same structure, 2,611 vs 2,621 lines) built 2026-11-29: **2,790 s, 8.3 GB**. Expect ~50 min, ~8.5 GB |
| MFGRows/Part10 | N49237 | untracked | 1 KB | none | one `decide +kernel` orbit exhaust, cost.tsv 0.02 h; RAM: see Part03 |
| MFGRows/Part09 | N49203 | untracked | 1 KB | 2026-11-23: killed by the RAM watchdog with other jobs running (state.md 290) | cost.tsv 0.5 h; progress.md: "measured 10–11 GB per 2-row part, needs a quiet machine". Expect ≤ 1 h, ~10–11 GB |
| MFGRows/Part03 | N49189 | untracked | 1 KB | 2026-11-23 14:09: empty log, killed by the watchdog at 6.5–9.4 GB with other jobs running | cost.tsv 1.0 h; ~10–11 GB. Built siblings Part01/02/04–08: 31–131 s, 2.9–3.6 GB (much smaller searches) |
| QuotSplitRows/Part30 | N11613, N20748, N20749, N20786, N20787, N23766, N23767 | untracked | 448 KB | 2026-11-20 06:2x: killed at start by the watchdog (machine full, lat-progress.md); 2026-11-28: never started, waited for "~10 GB" free, skipped | lat-progress: ~40 min; cost.tsv 7 rows × 0.13–0.20 h ≈ 1.3 h. Sibling Part27 (526 KB, 15 rows) built 1,580 s, 4.4 GB; Part26 455 s, 6.0 GB. Expect 40–80 min, 6–10 GB |
| RigidRows/Part16 (+S00–S31) | N35519 | untracked (33) | 141 KB total | never attempted | cost.tsv 3.4 h. Sibling Part15 (26 slices, 97 KB) built slice by slice 270–780 s, 5.0–5.7 GB each, the part 52 s, 3.7 GB. Expect ~4.5 h in 33 Lake runs, ≤ 6 GB |
| RigidRows/Part17 (+S00–S35) | N64824 | untracked (37) | 156 KB total | never attempted | cost.tsv 3.4 h; as Part16: ~5 h in 37 runs, ≤ 6 GB |
| Klein3Rows/Part07 | N33765, N33766, N33768 | untracked | 47 KB | never attempted ("long list", r87) | cost.tsv 0.94 h/row; r87: 30–90 min/row. Built Part01–04 (66–161 KB): 996–3,520 s, 4.5–6.2 GB. Expect 1.5–3 h, ~6 GB |
| Klein3Rows/Part05 | N7338, N7339 | untracked | 34 KB | never attempted | cost.tsv 3.6 h/row (1.28M join tries; r87 measured ~5 ms/try → ~1.8 h/row). Expect 3.5–7 h, ~6 GB |
| Klein3Rows/Part06 | N7388, N7389 | untracked | 31 KB | never attempted | 4.0 h/row (1.45M tries). Expect 4–8 h, ~6 GB |
| Klein3Rows/Part08 | N33800, N33801 | untracked | 37 KB | never attempted | 5.1 h/row (1.82M tries). Expect 5–10 h, ~6 GB |
| Klein3Rows/Part09 | N33802, N33803 | untracked | 36 KB | never attempted | 5.1 h/row. Expect 5–10 h, ~6 GB |
| Klein3Rows/Part10 | N33857, N33858, N33859 | untracked | 55 KB | never attempted | 4.8 h/row (1.72M tries). Expect 7–14 h, ~6 GB |
| Klein3Rows/Part11 | N18641 | untracked | 99 KB | never attempted | 27 h (9.8M join tries) |
| Klein3Rows/Part12 | N37218, N37219, N58697 | untracked | 223 KB | 2026-11-23 killed at 7.5–10.5 GB (other jobs); 2026-11-29 09:08–10:15 alone: reached **12.9 GB** (1.9 GB free) and was stopped | search tiny (cost.tsv 0.01–0.05 h): the RAM is the large literal lists. Needs > 13 GB, maybe much more; split per bucket (as Z4Z2JoinSplit) |
| Klein3Rows/Part13 | N69551, N69552, N69576, N69577 | untracked | 251 KB | 2026-11-29: **killed at 10.5 GB after 108 s** (3.8 GB free; explorer held ~9.8 GB) | as Part12: > 10.5 GB within 2 min, growing; needs ≥ 16 GB free or a split |
| Klein3Rows/Part14 | N69686, N69687, N69736, N69737 | untracked | 251 KB | 2026-11-29: killed at 10.5 GB after 108 s | as Part13 |
| KleinJoinRows/Part05 | N3985, N23549, N23579, N58697 | tracked | 150 KB | **2026-11-22 FAILED**: `decide` proved `CosetRow [2,2,114] [1,1,57] (4*2) 100 0 5 10` (and `… 116 16 5 86`) **false** at line 2597, i.e. N58697's certificate is wrong; file unchanged since | broken: regenerate (drop or fix N58697's block). Then N3985 2.4 h, N23549 0.03 h, N23579 0.16 h (cost.tsv); sibling Parts 01–04 peaked ≤ 5.9 GB |
| KleinJoinRows/Part06 | N18641 | tracked | 290 KB | 2026-11-22 21:21: empty log (stopped; no result) | 27 h est. (same search as Klein3Rows/Part11); unchunked parts reached 9–12 GB (g2b) |
| KleinJoinRows/Part15 | N52090 | tracked | **10.3 MB** | never attempted | ~230 h est. (82.7M join tries) |
| JoinCosetRows/Part36 (+S00–S11) | N51446 | untracked (13) | 85 KB | never attempted: **broken generation** — the last slice `Part36S11` also declares `n51446_not_hasSDS` (citing slice theorems it does not import), and `Part36` declares it again: unknown identifiers, then a duplicate name | after removing the theorem from S11: cost.tsv 0.02 h; sibling slices (Part30Sxx) 345–483 s, ~4.1 GB each → ~1.2 h, ≤ 5 GB |
| JoinCosetRows/Part37 (+S00–S16) | N60368 | untracked (18) | 122 KB | same defect (`Part37S16` declares `n60368_not_hasSDS`) | after the fix ~1.7 h, ≤ 5 GB |
| RMRows/Part16 | N51446 | untracked | 1 KB | never attempted | R89/rm2: infeasible as is (1.3e7 nodes) |
| RMRows/Part15 | N53236 | untracked | 1 KB | never attempted | R89/rm2: infeasible as is (9.3e6 nodes) |
| FibreQuotRows/Part07 + Q8x2x2a3K14 | N9050 | untracked (2) | 42 KB | never attempted; f3b-progress: "do not import" | K14 needs ~122k child evaluations; the K9 sibling (~113k) was **killed at 15.9 GB after 154 s**: ≥ 16 GB, needs splitting. (N9050's search verdict itself was not reproducible in R/h95: HiGHS hit its time limit) |
| ImageRows/N2447 | N2447 | untracked | 22 KB | 2026-11-20: module **killed at 7.9 GB after 98 s**; a sixth of its slices reached 21 GB in `lake env` | tower-progress: 5.5M lazy column additions × ~7 KB → ~40 GB as is; ~15 GB per row even after the base-vector change; needs 6–8 slice modules |
| ImageRows/N6058, N6059 | N6058, N6059 | untracked | 26 KB each | never attempted ("each would be killed") | 16M additions each: ≫ 40 GB as is |
| ImageRows/N44802, N44803 | N44802, N44803 | untracked | 115 KB each | never attempted | 34M additions each: ≫ 40 GB as is |

## 3. Groups (by case; a case goes to the cheapest of its files)

| Group | Cases | Which |
|---|---|---|
| (a) built and clean, only needs importing | **0** | no module of the 52 has an olean |
| (b) unbuilt, expected ≤ ~12 GB, runs unattended | **27** | N36257; N49189, N49203, N49237 (MFGRows, ~10–11 GB: needs a quiet machine); QuotSplitRows.Part30 (7); RigidRows.Part16/17 (N35519, N64824); Klein3Rows Parts 05–10 (14: N7338, N7339, N7388, N7389, N33765, N33766, N33768, N33800, N33801, N33802, N33803, N33857, N33858, N33859). Only N36257, MFG, Part30 and Klein3Rows.Part07 are "under a few hours"; Klein3Rows 05, 06, 08–10 are 4–14 h each |
| (c) heavy, broken, or needs splitting | **25** | see below |
| (d) no Lean file | **0** | — |

(c) in three kinds:
- **Broken generation, cheap once fixed (5):** N51446, N60368 (JoinCosetRows 36/37: drop the row theorem from the last
  slice, then ~1–2 h each at ≤ 5 GB); N3985, N23549, N23579 (KleinJoinRows.Part05 fails on N58697's false `CosetRow`
  certificate; regenerated without it: N23549/N23579 minutes, N3985 ~2.4 h).
- **RAM (17):** Klein3Rows Parts 12–14 (11: N37218, N37219, N58697, N69551, N69552, N69576, N69577, N69686, N69687,
  N69736, N69737; > 10.5–12.9 GB, tiny searches: split per bucket); N9050 (FibreQuot K14, ≥ 16 GB); ImageRows (5:
  N2447, N6058, N6059, N44802, N44803; 15–40+ GB per row).
- **Time (3):** N18641 (~27 h, two alternative files), N52090 (~230 h, 10 MB file), N53236 (RMRows, 9.3e6 nodes:
  infeasible as is).

N58697 counts in RAM: its KleinJoinRows certificate is false, its only other file is Klein3Rows.Part12.

## 4. Build plan (one Lake build at a time; ≤ ~12 GB peak so 4 GB stays free with the user's apps)

Each step is `lake build --wfail <Module>` (slices first), then `#print axioms` of its row theorems; import into the root
only after both. Times are kernel estimates from the records above.

| # | Module | Cases | Peak | Time |
|---|---|---|---|---|
| 1 | TomographyQuotRows.N36257 | 1 | ~8.5 GB | ~50 min |
| 2 | MFGRows.Part10, Part09, Part03 (quiet machine) | 3 | ~10–11 GB | ~2 h |
| 3 | QuotSplitRows.Part30 | 7 | 6–10 GB | 40–80 min |
| 4 | Klein3Rows.Part07 | 3 | ~6 GB | 1.5–3 h |
| 5 | RigidRows.Part16 (32 slices, then the part) | 1 | ≤ 6 GB | ~4.5 h |
| 6 | RigidRows.Part17 (36 slices, then the part) | 1 | ≤ 6 GB | ~5 h |
| 7 | Klein3Rows.Part05, Part06 | 4 | ~6 GB | 7–15 h |
| 8 | Klein3Rows.Part08, Part09, Part10 | 7 | ~6 GB | 17–34 h |
| — | (b) total | **27** | | **~40–65 h** |
| 9 | fix + build JoinCosetRows.Part36, Part37 | 2 | ≤ 5 GB | ~3 h + fix |
| 10 | regenerate + build KleinJoinRows.Part05 without N58697 | 3 | ≤ 6 GB | ~3 h + fix |
| 11 | Klein3Rows 12–14 split per bucket | 11 | unknown until split | days of work |
| — | N9050, ImageRows ×5, N18641, N52090, N53236 | 9 | > 16 GB or > 1 day | not on this PC as is |

Steps 1–3 (11 cases, ~4 h) fit one evening; steps 1–8 are ~2–3 days of continuous single-lane kernel time. RigidRows
and Klein3Rows parts at ≤ 6 GB could run two lanes in parallel on a quiet machine (2 × 6 GB + 4 GB spare), roughly
halving steps 4–8; the earlier two-lane attempts (2026-11-28) died when the user's VS Code Lean server took ~6.5 GB.

## 5. The untracked files

`git status` now shows **1,599** untracked `.lean` files (not ~1,290), all under `lean/`. None is in the root's closure.

| Folder | untracked | the 52 | other open (N16674) | settled only | no row (tests) | with current .olean |
|---|---|---|---|---|---|---|
| ChannelJoinRows | 2 |  |  | 2 |  |  |
| CosetRowsI25 | 23 |  |  | 23 |  | 2 |
| CycRows | 35 |  |  | 35 |  |  |
| FibreQuotRows | 6 | 2 |  | 4 |  |  |
| ImagePack (top-level file) | 1 |  |  | 1 |  | 1 |
| ImagePackRows | 1 |  |  | 1 |  |  |
| ImageRows | 24 | 5 |  | 19 |  | 1 |
| JoinCosetRows | 147 | 31 |  | 116 |  |  |
| Klein3Rows | 10 | 10 |  |  |  |  |
| MFGRows | 3 | 3 |  |  |  |  |
| MFRows | 16 |  |  | 16 |  |  |
| ModQSplitRows | 52 |  |  | 52 |  | 9 |
| QuotSplitRows | 1 | 1 |  |  |  |  |
| RMRows | 236 | 2 |  | 234 |  | 232 |
| RigidRows | 121 | 70 |  | 51 |  |  |
| RuleQSignRows | 2 |  |  | 2 |  |  |
| TanJoinRows | 162 |  | 162 |  |  |  |
| Tests | 7 |  |  |  | 7 | 4 |
| Z4Z2JoinRows | 750 |  |  | 750 |  | 75 |
| **total** | **1,599** | **124** | **162** | **1,306** | **7** | **324** |

- **The 52 (124 untracked + 4 tracked modules):** the 128 modules of section 2.
- **Other open (162):** TanJoinRows.Part06 and its 160 slices + Data, for N16674 (Rule T stage; ~days of kernel, Part06S0
  killed at 6.3 GB). Not in the 52 by the stage rule, but a Lean file outside the root for an open case.
- **Settled only (1,306):** every case they prove (87 distinct, all `none` in instances.csv) already has a Lean theorem
  in the root's closure (instances.csv's `lean` column, checked): superseded duplicates and their slices. 324 of them
  even have current oleans (RMRows 232, Z4Z2JoinRows 75, ModQSplitRows 9, …) — built, never needed. Safe to delete or
  archive. This includes all of CosetRowsI25 (23), CycRows (35) and ChannelJoinRows (2) from the git status.
- **No row (7):** Tests/ChannelJoin, CosetRowsI25, G2b, ImagePack, IndexQ, OneZero, PackSearch: test files of criteria
  in the root, not imported (4 built; Tests/OneZero's olean is stale). Keep if wanted as tests, else delete.

## 6. Surprises and corrections

- **No (a) at all.** Every module that was built clean on 2026-11-28/29 (RigidRows 07–11/15, QuotSplitRows.Part27,
  TomographyQuotRows N15414/N36167, OrbitRows 134/135, KleinJoinRows.Part12, CosetRowsI25.Part22) is now in the root.
  The 324 built-but-unimported modules all serve settled cases.
- **N58697's KleinJoin certificate is false** (Lean's `decide` refuted the generated `CosetRow`): the join search or its
  generator mis-recorded that row. Its kill now rests only on Klein3Rows.Part12, unbuilt. Worth a look before anything
  cites the KleinJoin kill of N58697.
- **N36257 is cheap:** progress.md parked it as "~12 h", but that is cost.tsv's LAT-search estimate; its Lean file is a
  twin of N36167 (built in 47 min, 8.3 GB). It is also tracked (commit 7300d725) but not imported.
- **N16674** (TanJoinRows.Part06, 162 modules) is an open case with a Lean file outside the root that the macro does not
  count (the rule stage takes precedence). If the paper's sentence reads "a Lean file exists for \openLeanOutside{}
  more", the true count of open cases with such a file is 53.
- completeness-a.md: row "Klein3Rows 12–14 …, N16721, N41357 (rule T script only) | inside \openLeanOutside = 52" is wrong
  for N16721 and N41357 (rule stage, no Lean file); "1,290 untracked" is 1,599 now; C52's note that unbuilt CycRows parts
  "belong to the Lean file outside the root count" is wrong (all 35 CycRows files serve settled cases).
- The 52 come from a static snapshot (`scratch/unbuilt/inventory.tsv`, 2026-11-28); today's tree still gives the same 52.
- N9050: a Lean build would be a kernel proof, independent of the floating-point MILP whose verdict R/h95 could not
  reproduce; but it needs ≥ 16 GB as generated.
