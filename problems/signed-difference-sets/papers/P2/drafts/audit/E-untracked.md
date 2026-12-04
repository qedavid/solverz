# E. The untracked files of the problem folder (inventory, 2026-12-03)

Read-only. Nothing built, committed or deleted. Scripts and raw outputs: `scratch/untracked-sort/` (`sort.py`, `fqn.py`,
`cases.py` + `inv.py` (copies of `scratch/lean-outside/`), `final.py`, `report.py`; `final.json` per module,
`verdicts.json` per group, `built.txt` / `failed.txt` from `lake build --no-build`).

## Checks and what they found

- **Count.** `git status --porcelain -uall .` minus `scratch/`: 1,476 untracked files, 1,469 `.lean` under
  `lean/SignedDifferenceSets/` and 7 under `solver/`. (D-repository's "1,469 Lean files" matches.)
- **Root.** The transitive closure of `lean/SignedDifferenceSets.lean` (3,113 modules) contains **no** untracked module.
  **No tracked file imports an untracked one.** So the committed root builds from a clone as it is; nothing here is
  needed by the root today.
- **Paper data.** The `lean` columns of `papers/P2/data/cases.tsv` and `instances.csv` name 8,360 distinct theorems;
  every one resolves to a declaration in a tracked file, **none** to an untracked file (fully qualified names, namespace
  stack parsed). `papers/P2/data/method/build_times.tsv` lists some untracked modules (RMRows, Z4Z2JoinRows,
  ModQSplitRows, Tests, ...) because it reads all build logs, but `stats.py`'s `coverage` restricts every paper number to
  the root's closure, so no number rests on them.
- **The 52.** One paper sentence does rest on untracked files: `sections/method.tex` l.128, "For \openLeanOutside{}
  cases of Section 9 a Lean file exists that the library root does not import" (52, from `data/open/typology.tsv`, stage
  `lean-row-outside-root`). Their files (Klein3Rows 05-14, MFGRows 03/09/10, ImageRows N2447/N6058/N6059/N44802/N44803,
  FibreQuotRows Part07, QuotSplitRows Part30, RMRows Part15/16, RigidRows Part16/17) are all untracked, so a reader of
  the clone cannot see them. These are COMMIT (or the sentence goes). Built since the snapshot: Klein3Rows 05-10,
  QuotSplitRows Part30, RigidRows Part16 (Part17 building): once in the root they settle their cases and the open counts
  (and the 52) change.
- **Claims, reviews, experiments.** Cited as evidence: the four tests `Tests/ChannelJoin` (C102), `Tests/G2b` (C74),
  `Tests/IndexQ` (C104, R105), `Tests/OneZero` (C107, R105); the five Rust engines (R57, R63, R84, R91, C55); E38's
  **Commit** line lists `TomographyLatRows/`. Mentioned only as pending work in a claim's status line (not evidence):
  ModQSplitRows N26085/N49202 (C47), MFRows Parts 05-06 (C50), RigidRows parts (C54), Klein3Rows 04, 12-14 (C90). Those
  lines need an edit whichever way the files go.
- **Generators.** Every case file's header names its generator; all generators are tracked (`solver/*.py`) except
  `solver/imagepack.py` (only for the untracked ImagePack group). `solver/mfg_tests.py` generates the tracked
  `Tests/MultiplierPartialG.lean` (R86), so it must be committed.
- **Built.** `lake build --no-build` on all 1,469 modules (four batches, 2026-12-03 ~17:30): 383 built (olean present,
  no failed dependency), 1,086 not. RigidRows Part17 was being built at the time, so its count moves.
- **Settled only.** For every LEFTOVER case file, each case it serves already has a theorem in the root (instances.csv
  `lean`, 1,201 case references checked): superseded duplicates and their slices.

## Tables

### ChannelJoinRows

| folder | files | imported by root? | cited by data / claims / experiments? | built? | verdict | note |
|---|---|---|---|---|---|---|
| ChannelJoinRows/Part01.lean | 1 (60 KB); case N8191 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |
| ChannelJoinRows/Part02.lean | 1 (87 KB); case N10800 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |

### CosetRowsI25

| folder | files | imported by root? | cited by data / claims / experiments? | built? | verdict | note |
|---|---|---|---|---|---|---|
| CosetRowsI25/Part01.lean | 1 (3 KB); case N65507, N65509, N65514, N65517 +6 | no | data: no | 1/1 | LEFTOVER | case settled by another root theorem |
| CosetRowsI25/Part02.lean | 1 (3 KB); case N929 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |
| CosetRowsI25/Part03.lean | 1 (4 KB); case N32521 | no | data: no | 1/1 | LEFTOVER | case settled by another root theorem |
| CosetRowsI25/Part04.lean | 1 (4 KB); case N32514 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |
| CosetRowsI25/Part05.lean | 1 (4 KB); case N32504 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |
| CosetRowsI25/Part06.lean | 1 (4 KB); case N15127 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |
| CosetRowsI25/Part07.lean | 1 (5 KB); case N3288 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |
| CosetRowsI25/Part08.lean | 1 (5 KB); case N45963 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |
| CosetRowsI25/Part09.lean | 1 (6 KB); case N65587 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |
| CosetRowsI25/Part10.lean | 1 (6 KB); case N32571 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |
| CosetRowsI25/Part11.lean | 1 (7 KB); case N65546 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |
| CosetRowsI25/Part12.lean | 1 (7 KB); case N65537 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |
| CosetRowsI25/Part13.lean | 1 (7 KB); case N46013 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |
| CosetRowsI25/Part14.lean | 1 (7 KB); case N32537 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |
| CosetRowsI25/Part15.lean | 1 (7 KB); case N32530 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |
| CosetRowsI25/Part16.lean | 1 (8 KB); case N12483 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |
| CosetRowsI25/Part17.lean | 1 (10 KB); case N3279 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |
| CosetRowsI25/Part18.lean | 1 (11 KB); case N38259 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |
| CosetRowsI25/Part19.lean | 1 (15 KB); case N5028 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |
| CosetRowsI25/Part20.lean | 1 (18 KB); case N8427 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |
| CosetRowsI25/Part21.lean | 1 (17 KB); case N8428 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |
| CosetRowsI25/Part23.lean | 1 (28 KB); case N54432 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |
| CosetRowsI25/Part24.lean | 1 (28 KB); case N54435 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |

### CycRows

| folder | files | imported by root? | cited by data / claims / experiments? | built? | verdict | note |
|---|---|---|---|---|---|---|
| CycRows/Part10.lean | 1 (6 KB); case N473 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |
| CycRows/Part15.lean | 1 (5 KB); case N478 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |
| CycRows/Part16 | 2 (15 KB); case N483 | no | data: no | 0/2 | LEFTOVER | case settled by another root theorem |
| CycRows/Part17 | 2 (25 KB); case N4569 | no | data: no | 0/2 | LEFTOVER | case settled by another root theorem |
| CycRows/Part18 | 2 (28 KB); case N7984 | no | data: no | 0/2 | LEFTOVER | case settled by another root theorem |
| CycRows/Part19 | 2 (28 KB); case N7944 | no | data: no | 0/2 | LEFTOVER | case settled by another root theorem |
| CycRows/Part20 | 2 (29 KB); case N9943 | no | data: no | 0/2 | LEFTOVER | case settled by another root theorem |
| CycRows/Part21 | 2 (29 KB); case N9912 | no | data: no | 0/2 | LEFTOVER | case settled by another root theorem |
| CycRows/Part23 | 2 (31 KB); case N11764 | no | data: no | 0/2 | LEFTOVER | case settled by another root theorem |
| CycRows/Part24 | 2 (30 KB); case N11724 | no | data: no | 0/2 | LEFTOVER | case settled by another root theorem |
| CycRows/Part25 | 3 (30 KB); case N1735 | no | data: no | 0/3 | LEFTOVER | case settled by another root theorem |
| CycRows/Part26 | 3 (31 KB); case N1763 | no | data: no | 0/3 | LEFTOVER | case settled by another root theorem |
| CycRows/Part28 | 3 (31 KB); case N1745 | no | data: no | 0/3 | LEFTOVER | case settled by another root theorem |
| CycRows/Part30 | 4 (50 KB); case N4581 | no | data: no | 0/4 | LEFTOVER | case settled by another root theorem |
| CycRows/Part31 | 4 (54 KB); case N7514 | no | data: no | 0/4 | LEFTOVER | case settled by another root theorem |

### FibreQuotRows

| folder | files | imported by root? | cited by data / claims / experiments? | built? | verdict | note |
|---|---|---|---|---|---|---|
| FibreQuotRows/Part04 | 2 (20 KB); case N8843, N8847 | no | data: no | 0/2 | LEFTOVER | cases settled by another root theorem |
| FibreQuotRows/Part05 | 2 (26 KB); case N41239 | no | data: no | 0/2 | LEFTOVER | cases settled by another root theorem |
| FibreQuotRows/Part07 | 2 (43 KB); case N9050 | no | data: no | 0/2 | COMMIT | the paper's \openLeanOutside (52 cases with a Lean file outside the root, method.tex l.128) counts it (N9050); needs >=16 GB as generated |

### ImagePackRows

| folder | files | imported by root? | cited by data / claims / experiments? | built? | verdict | note |
|---|---|---|---|---|---|---|
| ImagePack.lean, ImagePackRows/Part01, Tests/ImagePack, solver/imagepack.py | 4 (191 KB); case N331 | no | data: no | 1/3 | LEFTOVER | ImagePack.lean (theory, built), ImagePackRows/Part01, Tests/ImagePack.lean and solver/imagepack.py: a second route to N331, which is settled; nothing cites it |

### ImageRows

| folder | files | imported by root? | cited by data / claims / experiments? | built? | verdict | note |
|---|---|---|---|---|---|---|
| ImageRows/N2447.lean | 1 (22 KB); case N2447 | no | data: no | 0/1 | COMMIT | the paper's \openLeanOutside (52 cases with a Lean file outside the root, method.tex l.128) counts it; infeasible as generated (RAM 15 to >40 GB) |
| ImageRows/N331 | 16 (56 KB); case N331 | no | data: no | 1/16 | LEFTOVER | case settled by another root theorem |
| ImageRows/N3710.lean | 1 (42 KB); case N3710 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |
| ImageRows/N3716.lean | 1 (42 KB); case N3716 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |
| ImageRows/N373.lean | 1 (33 KB); case N373 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |
| ImageRows/N44802.lean | 1 (116 KB); case N44802 | no | data: no | 0/1 | COMMIT | the paper's \openLeanOutside (52 cases with a Lean file outside the root, method.tex l.128) counts it; infeasible as generated (RAM 15 to >40 GB) |
| ImageRows/N44803.lean | 1 (116 KB); case N44803 | no | data: no | 0/1 | COMMIT | the paper's \openLeanOutside (52 cases with a Lean file outside the root, method.tex l.128) counts it; infeasible as generated (RAM 15 to >40 GB) |
| ImageRows/N6058.lean | 1 (27 KB); case N6058 | no | data: no | 0/1 | COMMIT | the paper's \openLeanOutside (52 cases with a Lean file outside the root, method.tex l.128) counts it; infeasible as generated (RAM 15 to >40 GB) |
| ImageRows/N6059.lean | 1 (27 KB); case N6059 | no | data: no | 0/1 | COMMIT | the paper's \openLeanOutside (52 cases with a Lean file outside the root, method.tex l.128) counts it; infeasible as generated (RAM 15 to >40 GB) |

### Klein3Rows

| folder | files | imported by root? | cited by data / claims / experiments? | built? | verdict | note |
|---|---|---|---|---|---|---|
| Klein3Rows/Part05.lean | 1 (35 KB); case N7338, N7339 | no | data: no | 1/1 | COMMIT | built 2026-12-03; settles open cases of the 52: add to the root (changes the open counts) |
| Klein3Rows/Part06.lean | 1 (32 KB); case N7388, N7389 | no | data: no | 1/1 | COMMIT | built 2026-12-03; settles open cases of the 52: add to the root (changes the open counts) |
| Klein3Rows/Part07.lean | 1 (48 KB); case N33765, N33766, N33768 | no | data: no | 1/1 | COMMIT | built 2026-12-03; settles open cases of the 52: add to the root (changes the open counts) |
| Klein3Rows/Part08.lean | 1 (37 KB); case N33800, N33801 | no | data: no | 1/1 | COMMIT | built 2026-12-03; settles open cases of the 52: add to the root (changes the open counts) |
| Klein3Rows/Part09.lean | 1 (37 KB); case N33802, N33803 | no | data: no | 1/1 | COMMIT | built 2026-12-03; settles open cases of the 52: add to the root (changes the open counts) |
| Klein3Rows/Part10.lean | 1 (55 KB); case N33857, N33858, N33859 | no | data: no | 1/1 | COMMIT | built 2026-12-03; settles open cases of the 52: add to the root (changes the open counts) |
| Klein3Rows/Part11.lean | 1 (100 KB); case N18641 | no | data: no | 0/1 | UNSURE | FAILED: one generated CosetRow certificate is false (Part11 l.1441, N18641; Part12 l.2903, [2,2,114]); counted in the 52; fix the generator and regenerate, or drop from the count |
| Klein3Rows/Part12.lean | 1 (223 KB); case N37218, N37219, N58697 | no | data: no | 0/1 | UNSURE | FAILED: one generated CosetRow certificate is false (Part11 l.1441, N18641; Part12 l.2903, [2,2,114]); counted in the 52; fix the generator and regenerate, or drop from the count |
| Klein3Rows/Part13.lean | 1 (251 KB); case N69551, N69552, N69576, N69577 | no | data: no | 0/1 | UNSURE | unbuilt (>10.5 GB, ~2 h each); same generator as 11/12, likely the same fault; counted in the 52 |
| Klein3Rows/Part14.lean | 1 (251 KB); case N69686, N69687, N69736, N69737 | no | data: no | 0/1 | UNSURE | unbuilt (>10.5 GB, ~2 h each); same generator as 11/12, likely the same fault; counted in the 52 |

### MFGRows

| folder | files | imported by root? | cited by data / claims / experiments? | built? | verdict | note |
|---|---|---|---|---|---|---|
| MFGRows/Part03.lean | 1 (1 KB); case N49189 | no | data: no | 0/1 | COMMIT | the paper's \openLeanOutside (52 cases with a Lean file outside the root, method.tex l.128) counts it; does not fit this machine (~14-15 GB peak) |
| MFGRows/Part09.lean | 1 (1 KB); case N49203 | no | data: no | 0/1 | COMMIT | the paper's \openLeanOutside (52 cases with a Lean file outside the root, method.tex l.128) counts it; does not fit this machine (~14-15 GB peak) |
| MFGRows/Part10.lean | 1 (1 KB); case N49237 | no | data: no | 0/1 | COMMIT | the paper's \openLeanOutside (52 cases with a Lean file outside the root, method.tex l.128) counts it; does not fit this machine (~14-15 GB peak) |

### MFRows

| folder | files | imported by root? | cited by data / claims / experiments? | built? | verdict | note |
|---|---|---|---|---|---|---|
| MFRows/Part05 | 6 (17 KB); case N59261 | no | data: no | 0/6 | LEFTOVER | settled by OrbitFibreRows / SpikeRuleRows; C50's status line names Parts 03-06 as building (edit) |
| MFRows/Part06 | 10 (27 KB); case N55116 | no | data: no | 0/10 | LEFTOVER | settled by OrbitFibreRows / SpikeRuleRows; C50's status line names Parts 03-06 as building (edit) |

### ModQSplitRows

| folder | files | imported by root? | cited by data / claims / experiments? | built? | verdict | note |
|---|---|---|---|---|---|---|
| ModQSplitRows/N26085 | 34 (4780 KB); case N26085 | no | data: no | 2/34 | LEFTOVER | settled by OrbitLatticeRows.Part03; C47's status line still lists them on the end list (edit) |
| ModQSplitRows/N49202 | 18 (2056 KB); case N49202 | no | data: no | 7/18 | LEFTOVER | settled by OrbitLatticeRows.Part03; C47's status line still lists them on the end list (edit) |

### QuotSplitRows

| folder | files | imported by root? | cited by data / claims / experiments? | built? | verdict | note |
|---|---|---|---|---|---|---|
| QuotSplitRows/Part30.lean | 1 (449 KB); case N11613, N20748, N20749, N20786 +3 | no | data: no | 1/1 | COMMIT | built 2026-12-03; settles 7 of the 52: add to the root |

### RMRows

| folder | files | imported by root? | cited by data / claims / experiments? | built? | verdict | note |
|---|---|---|---|---|---|---|
| RMRows/Part12 | 70 (82 KB); case N38214 | no | data: no | 70/70 | LEFTOVER | with N38214/ and N19397/ slices; all built but superseded (OddFibreRows settles N38214, N19397) |
| RMRows/Part13 | 162 (202 KB); case N19397 | no | data: no | 162/162 | LEFTOVER | with N38214/ and N19397/ slices; all built but superseded (OddFibreRows settles N38214, N19397) |
| RMRows/Part14.lean | 1 (1 KB); case N21547 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |
| RMRows/Part15.lean | 1 (1 KB); case N53236 | no | data: no | 0/1 | COMMIT | the paper's \openLeanOutside (52 cases with a Lean file outside the root, method.tex l.128) counts it (N53236, N51446); infeasible as is (R89) |
| RMRows/Part16.lean | 1 (1 KB); case N51446 | no | data: no | 0/1 | COMMIT | the paper's \openLeanOutside (52 cases with a Lean file outside the root, method.tex l.128) counts it (N53236, N51446); infeasible as is (R89) |
| RMRows/Part17.lean | 1 (1 KB); case N3407 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |

### RigidRows

| folder | files | imported by root? | cited by data / claims / experiments? | built? | verdict | note |
|---|---|---|---|---|---|---|
| RigidRows/Part04 | 4 (13 KB); case N33423 | no | data: no | 0/4 | LEFTOVER | case settled by another root theorem; unbuilt; C54's status names Parts 08-17 as pending (edit) |
| RigidRows/Part05 | 5 (18 KB); case N35545 | no | data: no | 0/5 | LEFTOVER | case settled by another root theorem; unbuilt; C54's status names Parts 08-17 as pending (edit) |
| RigidRows/Part06 | 5 (18 KB); case N35548 | no | data: no | 0/5 | LEFTOVER | case settled by another root theorem; unbuilt; C54's status names Parts 08-17 as pending (edit) |
| RigidRows/Part12 | 10 (39 KB); case N59690 | no | data: no | 0/10 | LEFTOVER | case settled by another root theorem; unbuilt; C54's status names Parts 08-17 as pending (edit) |
| RigidRows/Part13 | 10 (38 KB); case N59691 | no | data: no | 0/10 | LEFTOVER | case settled by another root theorem; unbuilt; C54's status names Parts 08-17 as pending (edit) |
| RigidRows/Part14 | 17 (70 KB); case N50616 | no | data: no | 0/17 | LEFTOVER | case settled by another root theorem; unbuilt; C54's status names Parts 08-17 as pending (edit) |
| RigidRows/Part16 | 33 (142 KB); case N35519 | no | data: no | 33/33 | COMMIT | Part16 + S00-S31 all built; N35519 (one of the 52): add to the root |
| RigidRows/Part17 | 37 (157 KB); case N64824 | no | data: no | 19/37 | COMMIT | being built now (laneRc); N64824 (one of the 52): commit and add to the root once built |

### RuleQSignRows

| folder | files | imported by root? | cited by data / claims / experiments? | built? | verdict | note |
|---|---|---|---|---|---|---|
| RuleQSignRows/Part12.lean | 1 (2 KB); case N25055 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |
| RuleQSignRows/Part35.lean | 1 (3 KB); case N58167 | no | data: no | 0/1 | LEFTOVER | case settled by another root theorem |

### TanJoinRows

| folder | files | imported by root? | cited by data / claims / experiments? | built? | verdict | note |
|---|---|---|---|---|---|---|
| TanJoinRows/Part06 | 162 (127 KB); case N16674 | no | data: no | 1/162 | UNSURE | the only Lean attempt at open case N16674 (Rule T stage, not in the 52); days of kernel, Part06S0 killed at 6.3 GB; keep only if the paper should say a file exists for it |

### Tests

| folder | files | imported by root? | cited by data / claims / experiments? | built? | verdict | note |
|---|---|---|---|---|---|---|
| Tests/ChannelJoin.lean | 1 (2 KB) | no | data: no; C102 | 0/1 | COMMIT | cited by verified C102; unbuilt: build, then import in the root |
| Tests/CosetRowsI25.lean | 1 (1 KB) | no | data: no | 1/1 | UNSURE | test of root module CosetSearch; built; cited nowhere |
| Tests/G2b.lean | 1 (3 KB) | no | data: no; C74 | 1/1 | COMMIT | cited by verified C74; built; import in the root |
| Tests/IndexQ.lean | 1 (3 KB) | no | data: no; C104, C105, C106, R105 | 1/1 | COMMIT | cited by verified C104 and R105; built; import in the root |
| Tests/OneZero.lean | 1 (3 KB) | no | data: no; C107, R105 | 0/1 | COMMIT | cited by verified C107 and R105 (R105: unbuilt as it stands); build, then import |
| Tests/PackSearch.lean | 1 (2 KB) | no | data: no | 0/1 | UNSURE | test of root module PackSearch; unbuilt; cited nowhere |

### TomographyLatRows

| folder | files | imported by root? | cited by data / claims / experiments? | built? | verdict | note |
|---|---|---|---|---|---|---|
| TomographyLatRows/N3042.lean | 1 (173 KB) | no | data: no | 0/1 | COMMIT | E38's Commit line lists TomographyLatRows/; none has elaborated, 15 of 17 carry known generator errors: regenerate with solver/tomolat.py write before committing |
| TomographyLatRows/N3066.lean | 1 (62 KB) | no | data: no | 0/1 | COMMIT | E38's Commit line lists TomographyLatRows/; none has elaborated, 15 of 17 carry known generator errors: regenerate with solver/tomolat.py write before committing |
| TomographyLatRows/N3070.lean | 1 (174 KB) | no | data: no | 0/1 | COMMIT | E38's Commit line lists TomographyLatRows/; none has elaborated, 15 of 17 carry known generator errors: regenerate with solver/tomolat.py write before committing |
| TomographyLatRows/N3102.lean | 1 (173 KB) | no | data: no | 0/1 | COMMIT | E38's Commit line lists TomographyLatRows/; none has elaborated, 15 of 17 carry known generator errors: regenerate with solver/tomolat.py write before committing |
| TomographyLatRows/N35624.lean | 1 (816 KB) | no | data: no | 0/1 | COMMIT | E38's Commit line lists TomographyLatRows/; none has elaborated, 15 of 17 carry known generator errors: regenerate with solver/tomolat.py write before committing |
| TomographyLatRows/N35638.lean | 1 (430 KB) | no | data: no | 0/1 | COMMIT | E38's Commit line lists TomographyLatRows/; none has elaborated, 15 of 17 carry known generator errors: regenerate with solver/tomolat.py write before committing |
| TomographyLatRows/N35642.lean | 1 (541 KB) | no | data: no | 0/1 | COMMIT | E38's Commit line lists TomographyLatRows/; none has elaborated, 15 of 17 carry known generator errors: regenerate with solver/tomolat.py write before committing |
| TomographyLatRows/N35686.lean | 1 (430 KB) | no | data: no | 0/1 | COMMIT | E38's Commit line lists TomographyLatRows/; none has elaborated, 15 of 17 carry known generator errors: regenerate with solver/tomolat.py write before committing |
| TomographyLatRows/N35688.lean | 1 (797 KB) | no | data: no | 0/1 | COMMIT | E38's Commit line lists TomographyLatRows/; none has elaborated, 15 of 17 carry known generator errors: regenerate with solver/tomolat.py write before committing |
| TomographyLatRows/N35704.lean | 1 (430 KB) | no | data: no | 0/1 | COMMIT | E38's Commit line lists TomographyLatRows/; none has elaborated, 15 of 17 carry known generator errors: regenerate with solver/tomolat.py write before committing |
| TomographyLatRows/N35716.lean | 1 (800 KB) | no | data: no | 0/1 | COMMIT | E38's Commit line lists TomographyLatRows/; none has elaborated, 15 of 17 carry known generator errors: regenerate with solver/tomolat.py write before committing |
| TomographyLatRows/N35730.lean | 1 (430 KB) | no | data: no | 0/1 | COMMIT | E38's Commit line lists TomographyLatRows/; none has elaborated, 15 of 17 carry known generator errors: regenerate with solver/tomolat.py write before committing |
| TomographyLatRows/N35752.lean | 1 (430 KB) | no | data: no | 0/1 | COMMIT | E38's Commit line lists TomographyLatRows/; none has elaborated, 15 of 17 carry known generator errors: regenerate with solver/tomolat.py write before committing |
| TomographyLatRows/N35788.lean | 1 (800 KB) | no | data: no | 0/1 | COMMIT | E38's Commit line lists TomographyLatRows/; none has elaborated, 15 of 17 carry known generator errors: regenerate with solver/tomolat.py write before committing |
| TomographyLatRows/N35832.lean | 1 (430 KB) | no | data: no | 0/1 | COMMIT | E38's Commit line lists TomographyLatRows/; none has elaborated, 15 of 17 carry known generator errors: regenerate with solver/tomolat.py write before committing |
| TomographyLatRows/N6692.lean | 1 (112 KB) | no | data: no | 0/1 | COMMIT | E38's Commit line lists TomographyLatRows/; none has elaborated, 15 of 17 carry known generator errors: regenerate with solver/tomolat.py write before committing |
| TomographyLatRows/N6718.lean | 1 (112 KB) | no | data: no | 0/1 | COMMIT | E38's Commit line lists TomographyLatRows/; none has elaborated, 15 of 17 carry known generator errors: regenerate with solver/tomolat.py write before committing |

### Z4Z2JoinRows

| folder | files | imported by root? | cited by data / claims / experiments? | built? | verdict | note |
|---|---|---|---|---|---|---|
| Z4Z2JoinRows/N21760 | 181 (292 KB); case N21760 | no | data: no | 10/181 | LEFTOVER | case settled by another root theorem; superseded Z4Z2Join rows |
| Z4Z2JoinRows/N21872 | 181 (292 KB); case N21872 | no | data: no | 10/181 | LEFTOVER | case settled by another root theorem; superseded Z4Z2Join rows |
| Z4Z2JoinRows/N22054 | 181 (292 KB); case N22054 | no | data: no | 10/181 | LEFTOVER | case settled by another root theorem; superseded Z4Z2Join rows |
| Z4Z2JoinRows/N7341 | 21 (85 KB); case N7341 | no | data: no | 6/21 | LEFTOVER | case settled by another root theorem; superseded Z4Z2Join rows |
| Z4Z2JoinRows/N7435 | 64 (216 KB); case N7435 | no | data: no | 10/64 | LEFTOVER | case settled by another root theorem; superseded Z4Z2Join rows |
| Z4Z2JoinRows/N7436 | 64 (216 KB); case N7436 | no | data: no | 12/64 | LEFTOVER | case settled by another root theorem; superseded Z4Z2Join rows |
| Z4Z2JoinRows/N7471 | 58 (211 KB); case N7471 | no | data: no | 17/58 | LEFTOVER | case settled by another root theorem; superseded Z4Z2Join rows |

### solver

| file | size | imported by root? | cited by data / claims / experiments? | built? | verdict | note |
|---|---|---|---|---|---|---|
| solver/src/bin/x_a7_coset.rs | 15 KB | n/a | reviews R84, R91 name it as the engine; solver/a7rows.py, joincosetrows.py use it | compiled earlier in scratch target dirs | COMMIT | src/bin is auto-built by Cargo: run `cargo check --bins` before committing |
| solver/src/bin/x_ma_tower.rs | 18 KB | n/a | R63's target (the n' = 1 Ma tower) | compiled earlier in scratch target dirs | COMMIT | src/bin is auto-built by Cargo: run `cargo check --bins` before committing |
| solver/src/bin/x_ma_tower2.rs | 16 KB | n/a | R63's target (general-n' tower) | compiled earlier in scratch target dirs | COMMIT | src/bin is auto-built by Cargo: run `cargo check --bins` before committing |
| solver/src/bin/x_ma_tower_check.rs | 6 KB | n/a | R63's brief | compiled earlier in scratch target dirs | COMMIT | src/bin is auto-built by Cargo: run `cargo check --bins` before committing |
| solver/src/bin/x_modq_split.rs | 40 KB | n/a | C55's evidence, R57 (SURVIVES; the tool FLAWED) | compiled earlier in scratch target dirs | COMMIT | src/bin is auto-built by Cargo: run `cargo check --bins` before committing |
| solver/mfg_tests.py | 6 KB | n/a | generator of the tracked Tests/MultiplierPartialG.lean (R86) | compiled earlier in scratch target dirs | COMMIT | src/bin is auto-built by Cargo: run `cargo check --bins` before committing |
| solver/imagepack.py | 18 KB | n/a | no | n/a | LEFTOVER | with the ImagePack group (see ImagePackRows) |

## Summary

| verdict | files | size |
|---|---|---|
| COMMIT | 116 | 8.4 MB (7.0 MB of it TomographyLatRows) |
| LEFTOVER | 1,192 (including `solver/imagepack.py`) | 9.9 MB (6.7 MB of it ModQSplitRows) |
| UNSURE | 168 | 0.9 MB |
| total | 1,476 | 19.3 MB (MiB) |

**Commit** (paths from the problem folder; none is needed by the root, so each can go in its own commit):

- The 52 (paper, method.tex l.128): `lean/SignedDifferenceSets/Klein3Rows/Part05.lean` ... `Part10.lean` (built),
  `QuotSplitRows/Part30.lean` (built), `RigidRows/Part16.lean` + `RigidRows/Part16/` (built), `RigidRows/Part17.lean` +
  `RigidRows/Part17/` (after its build), `MFGRows/Part03.lean`, `Part09.lean`, `Part10.lean`,
  `ImageRows/N2447.lean`, `N6058.lean`, `N6059.lean`, `N44802.lean`, `N44803.lean`, `FibreQuotRows/Part07.lean` +
  `FibreQuotRows/Q8x2x2a3K14.lean`, `RMRows/Part15.lean`, `Part16.lean`. The built ones go into the root afterwards
  (`lake build --wfail`), which settles 14 + 7 + 1 (+1 with Part17) cases and changes the open counts.
- Tests cited by verified claims: `lean/SignedDifferenceSets/Tests/ChannelJoin.lean`, `G2b.lean`, `IndexQ.lean`,
  `OneZero.lean` (ChannelJoin and OneZero unbuilt: build, then import in the root like the other tests).
- E38: `lean/SignedDifferenceSets/TomographyLatRows/` (17), after regenerating with `python solver/tomolat.py write
  <id>...`: none has elaborated and 15 carry the generator errors E38's Limits name.
- Solver: `solver/mfg_tests.py`, `solver/src/bin/x_a7_coset.rs`, `x_ma_tower.rs`, `x_ma_tower2.rs`,
  `x_ma_tower_check.rs`, `x_modq_split.rs`. Cargo builds every `src/bin` file, so run `cargo check --bins` (in
  `solver/`) before committing; they were compiled only in scratch target dirs.

**Could go** (each case already settled by a root theorem, nothing cites the file as evidence): `ChannelJoinRows/Part01-02`,
`CosetRowsI25/` (all 23), `CycRows/` (all 35), `FibreQuotRows/Part04`, `Part05`, `Q16x2a3K9`, `Q16x2a4K9`,
`ImageRows/N331.lean` + `N331/`, `N3710`, `N3716`, `N373`, the ImagePack group (`ImagePack.lean`,
`ImagePackRows/Part01`, `Tests/ImagePack.lean`, `solver/imagepack.py`), `MFRows/Part05(+/)`, `Part06(+/)`,
`ModQSplitRows/N26085(+/)`, `N49202(+/)`, `RMRows/Part12-14`, `Part17`, `RMRows/N19397/`, `N38214/` (232 built,
superseded by OddFibreRows), `RigidRows/Part04-06`, `Part12-14` (+ slices), `RuleQSignRows/Part12`, `Part35`,
`Z4Z2JoinRows/N7341/`, `N7435/`, `N7436/`, `N7471/`, `N21760/`, `N21872/`, `N22054/` (750). When deleting, edit the
status lines of C47, C50, C54 that still list some of them as pending.

**Unsure:**

- `Klein3Rows/Part11`, `Part12`: failed today on a false generated certificate row (N18641; `[2, 2, 114]`); counted in
  the 52. Fix `solver/klein3rows.py`, regenerate, then commit; or drop their cases from the 52.
- `Klein3Rows/Part13`, `Part14`: unbuilt, same generator, probably the same fault, > 10.5 GB; counted in the 52.
- `TanJoinRows/` (162, Part06 + slices + Data): the only Lean attempt at the open case N16674, not counted in the 52
  (Rule T stage); infeasible as generated. Commit only if the paper should say a Lean file exists for it (it would make
  53).
- `Tests/CosetRowsI25.lean` (built), `Tests/PackSearch.lean` (unbuilt): tests of root modules, cited nowhere. Cheap to
  keep (2 KB); keep if wanted as tests, else delete.
