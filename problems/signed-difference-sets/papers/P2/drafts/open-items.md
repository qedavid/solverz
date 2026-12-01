# Everything still open (2026-12-01, 20:15)

## Running
- Lean lane: 4ndrxxs compile (~350/498 modules; their theorem on our 21 cases follows), then the heavy builds N36257, QuotSplitRows.Part30, MFGRows 10/09/03 (11 cases; MFG need 15 GB free).
- C113 step 2: N341's split row did NOT run (its 7000 s queue timeout passed without 9 GB free). Rerun on a quiet machine: `FREE_MB=9216 sh scratch/epattern-lean/b.sh SignedDifferenceSets.MaEPatternFullRows.Part01 5` (from the problem folder).
- Line tomography: last list computations; 17 heavy row builds moved to the next night (E38).
- 2026-12-01 21:30: the 4ndrxxs build was starved from 19:57 to 21:26 by the tomography agent's skeleton check (SkelN3042, 3 h, 5.8 GB); the check was stopped (not a result; the fixed rows N3042, N3066 have no finished skeleton check) and the build runs again (345/498). Its five 'failed' modules are not real failures: four were killed by its own RAM watchdog (SignedSevenProfiles, SignedSmallCoefficients, SignedNinePrime5, SignedSmallTwelve), one has an unused-tactic linter warning (SignedSelfVariance; build4n.py now lists it as a style lint). When the log says 'blocked': restart `python build4n.py F:/WIN_DATA/lean/4nb <out>` once from scratch/night1/4n (state.json's failed list emptied first), only one instance (the process is python3.11.exe).
- Structure review (Fable xhigh): drafts/structure-review.md.
- Refuter pass on the 11 new cases' Lean statements (before solutions.md).

## Compute / Lean list (not started or unfinished)
- Heavy builds left from the 52: Klein3Rows 05-10, RigidRows 16/17 (16 cases, 30-60 h); 20 heavy cases not feasible as generated (Klein3Rows 12-14 incl. N58697, N9050, ImageRows x5, N18641, N52090, N53236).
- Line tomography (E38, report 2026-12-01 21:30): lists certified for all 29 rows; 17 rows generated, none built (untracked in lean/.../TomographyLatRows/, 15 with old generator errors). Next quiet night, in order: find why the skeleton of N3042 elaborates for 3 h at 5.8 GB (the membership `simp only` proofs on large literals, or maxHeartbeats 0); regenerate all 17 (`python solver/tomolat.py write <ids>`); skeleton-check N3066, then N3042; build one at a time (`FREEMIN=12000 DECL=8 sh scratch/tomo-lists/lane2.sh <ids>`, about 8 GB each); a Tests file (controls N49, N352, a list missing a vector). 12 rows need a stronger reduction first (N6698, N6720, N6790, N3078, N22484, N22514, N35706, N35778, N35618, N35724, N35796, N35800).
- E26's pool (`experiments/E26/pool.py scratch/night1-a3/queue`, started 13:31) still appends to `experiments/E26/complete/runs.tsv` (37,018 runs at 21:28): commit the file and update E26's README when it ends.
- C113: the other 18 cases in scope (rows per case), N27293/N27294 (root index first); fix the full-criterion controls (node cap, caching).
- C115 in Lean (4-5 days, 5 cases).
- C112 in Lean (3-6 days, 7 cases).
- Theorem A key lemma in Lean (1-2 days; 4 conditional cases); N33766's second engine unfinished.
- Ramified Turyn lemma (N10153, N33149).
- C78 G2, C57 N38249, C50 N3079, C54 N10825; C71's B part (13 rows open).
- C34 (N8416, N8422), C58 (12 rows), C41 (larger multiplier group; count first).
- Doubling targets; N24175 via an RDS.
- Evidence leftovers: Q2 on N785 (9 GB retry queued, decides ex:ruleP's replacement), N839, N851; E34's 12 undecided; E28's 10 undecided pairs (650 exact except these and E27's 4 Q2 timeouts).
- Reviews: E26, E28, E32 (backs 141 E labels).
- Lander side quest (maybe).
- N28317 via Koval's data (download declined for now).

## Paper
- Appendix reorder (A technical, B searches, C reach, D Lean map): waits for the structure review.
- B2 main-text edits: WP1 items (completeness-decisions.md), the support audit's U items, the evidence log's 15 wording items (the four false 'only this criterion' examples: parity -> (43,37,2), Sylow reading, rule P (waits on N785), rule R), B1's pointer list, the night's sentences: McFarland (R122), DDG (R125), signed-Lehmer remark (C114, R126 wording), FMX family remark, E6 sentence, Theorem A remark (E35), C113/C115 mentions, Johnson's certified sets wording, §9.4's E34 one-engine caveat (R128).
- Structure review findings.
- New baseline tag after the Lean results; all numbers regenerate.
- C11: introduction and abstract.
- Refuter checks per section; status 'checked'.
- Final night: clean full build and axioms scan; size.py, keycheck.py (incl. Johnson's sets).
- Bibliography: lehmer53, miller25, Huczynska-Kalayci, Li-Momihara, Huczynska-Johnson, Panasenko-Shalaginov, Goryainov-Shalaginov, Kabanov-Shalaginov, Christian-Shader; McFarland thesis theorem number (GS/LMS 'Thm 6, p. 68'); Tan Result 2.3 vs 2.6 in thm:selfconjvalue; the printed almnr06 note; mcfarland89 pages.

## Decisions for the user
- Sources to fetch (optional, DOIs in drafts/credit-checks-log.md): FLSS 2014, Davis-Jedwab 1997, Dillon 1985, Arasu-Dillon 1999 (the fold's first source), Gordon 2022 JACO (Lemma 1), Lander §4.4, Pott.
- 4ndrxxs: once compiled, the 21 cases enter as theirs, checked by us (decided WP4.8): confirm when the result is in.
- Release: venue, Zenodo, push (many commits since the last push 3a39ca8c), merge into main, root README at release, contacts (Gordon: co-authorship, the 14 corrections open in v2.0, the v1.2 stored sets, RDS(469), cross tables; Johnson, Masselot, Gokanakonda).
- P3 candidates: C62, C68, C74, C79, C84, C76 at p = 2, 3, the one-minus-sign structure, NL in Lean.

## Maintenance on main
- RAM watchdog into the repo's tools; the refuter rule 'paper texts stay in scratch'.
