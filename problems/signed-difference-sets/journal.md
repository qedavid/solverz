# Journal

## 2026-12-05

- 17:05 Z121 into `solutions.md` (approved by the user): N37218, N37219 (368, 338, 14), none (C90, Klein3Rows Part12 after the generator fix); first public record Johnson v1.0.
- 02:00 Z120 into `solutions.md` (approved by the user): N29069 (325, 324, 99) on ℤ₅ × ℤ₆₅, none (Proposition 3.6, Lean `General.n29069_not_hasSDS`); first public record Johnson v1.0.

## 2026-12-04

- 20:35 Z119 into `solutions.md` (approved by the user after R137 SURVIVES): N36257 (363, 333, 54) on ℤ₁₁ × ℤ₃₃, none (C41).
- 19:46 Z116-Z118 into `solutions.md` (approved by the user at 19:45: 23 of the 24 baseline candidates, `papers/P2/drafts/baseline-candidates.md`): Z116 the order-8 join (C90), 14 rows; Z117 the mod-q split on a quotient (C55), 7 rows; Z118 a rigid image without lift (C54), 2 rows; all none, Lean in the root since 2026-12-04 (29135ba4). N36257 waits for a refuter check of its row.
- 18:14 Z111-Z115 into `solutions.md` (approved by the user: the ten cases of 2026-12-01 after R129 and the axioms check of 2026-12-03, N31416 on 2026-12-03 after R132): N28227 exists (Z111); N16674, N16721, N41357, N61286 (Z112), N51446, N60368 (Z113), N23549, N23579, N3985 (Z114), N31416 (Z115) none; 11 rows settled in `instances.csv`; N28227 counts as ours in the census (Johnson's set stays certified in Lean and its first public record). The FMX notes of Z20, Z50, Z96 corrected (Feng-Momihara-Xiang 2016 first public record for 10 of our sets; P2 source check X1-X4).
- 04:45 R131 addendum: all 70 of Johnson's Lean nonexistence proofs compile in his own environment (v4.33.0-rc1, his flags) and give our `HasSDS` statement with the standard axioms: SURVIVES for all 70.

## 2026-12-03

- 22:15 R132 SURVIVES: C116 (Johnson's Theorem A in Lean) matches Remark rem:johnsonA and R120; N31416 SDS(341,21,1,[341]) is stated and proved correctly (independent check, standard axioms). N31416 is approved as a Solution by the user's rule of 2026-12-03 (after this check); it enters solutions.md with the new baseline.
- 19:10 R131: Johnson's 70 Lean nonexistence theorems are the right statements (70 of 70); 55 compile here unchanged on Lean/Mathlib v4.36 (his warnings-as-errors flag off) and give our `HasSDS` statement with standard axioms (`reviews/R131/Cases55.lean`); 15 do not build on v4.36 (two files use changed Mathlib API): SURVIVES for 55, UNCLEAR for 15.
- 18:45 C117, C118, C119 verified and C111 (a) verified for the contraction test: the four small results of the 2026-12-03 decisions are in Lean (not yet in the root).
- 18:35 C116 verified: Johnson's Theorem A (a) in Lean (`JohnsonA.IsSDS.exists_fixed_of_johnsonM`); with it N31416 SDS(341,21,1,[341]) has no signed difference set (`JohnsonARows.n31416_not_hasSDS`), a Solution waiting for the user. N9542, N33768, N33766 need a pruning orbit search in Lean.
- 09:28 The library root builds with `--wfail` (12,160 jobs); the ten approved cases' axioms check passes (`scratch/r-batch11/Batch11.lean`).

## 2026-12-02

- 00:50 R130: the 21 rows that follow from 4ndrxxs' theorem survive the statement check; they enter the census as 'formal proof elsewhere, compiled here' (the user's decision), not as our Solutions.
- 00:00 4ndrxxs' repository compiled in full in its own environment (498 modules); `Cases4n.lean` derives our 21 open rows from `norm_cofactor_through_thirty`, standard axioms.

## 2026-12-01

- 21:19 R129: the Lean statements of the ten cases approved at 20:10 SURVIVE (the refuter pass the 20:10 line waits for).
- 20:10 Eleven cases settled in Lean overnight approved by the user as four Solutions (pending a refuter pass): N28227; N16674, N16721, N41357, N61286 (C113); N51446, N60368; N23549, N23579, N3985.
- 18:30 R128: E34 survives (the 35 exact-re-run E labels stand).
- 18:10 C113 step 2 in Lean: full E-pattern check and soundness built (N341's row queued).
- 17:30 KleinJoinRows.Part16, Part05 and JoinCosetRows.Part36/37 built and imported (generator fixes); root build --wfail passed.
- 16:40 C115 (signed Arasu–Ma, non-cyclic) proved; R127 survives.
- 16:30 C114 (signed-Lehmer classification) proved; R126 survives (after R123 FLAWED and the fixes).
- 16:20 C113's E-only end in Lean: N16674, N16721, N41357, N61286 settled.
- 15:40 R125: E36 (DDG) survives but is known (Goryainov–Shalaginov 2014).
- 15:00 C113 (E-pattern criterion) proved; R124 survives.
- 14:10 Johnson's 232 sets for open cases certified in Lean; root build passed; open 3,330 -> 3,098.
- 07:10 R122: McFarland's M-form for SDS survives; credit McFarland.
- 05:30 N28227 settled in Lean via Koval's PDS (Answer.N28227.hasSDS).
- 01:20 Records cleanup (WP3): C105, C106, C107 (in the root since 425657c9) and C110 (in the root since 17f2b965, R110) recorded verified; idea statuses set (9 solved, 16 alive); E23 (DS(4606,1536,512): none on Z₂ × Z₇² × Z₄₇, computed), E24 (no building set for the (243,177,96) twins, HiGHS) and E25 (N74: 108 sets, Gordon's Yes stands) recorded; Z39, Z47 texts reconciled with their tags.
- 01:12 P2 completeness decisions WP1–WP3 (`papers/P2/drafts/completeness-decisions.md`).
- 00:13 Inventory of the Lean files for open cases outside the root (`papers/P2/drafts/lean-outside-inventory.md`).

## 2026-11-30

- 23:14 P2 completeness check, parts A and B and the merged work list.
- 21:36 P2 §9 number pipeline (step C8): census, state of the table, smallest open cases, open-case statistics.
- 21:00 Credits after R121: Gokanakonda, Masselot and 4ndrxxs named where they were first.
- 19:23 R121 recorded: Masselot, Gokanakonda and 4ndrxxs compared case by case.
- 19:01 E20 (cross-table scan) and E21 (independent Rust re-check) recorded.
- 18:15 P2 §8 'Constructions' and Appendix C (step C7).
- 18:13 R120 recorded: Johnson's Theorem A SURVIVES (informal, no Lean).
- 17:34 P2 §7 'Lines and channels' (step C6).
- 17:26 Credit fixes after R118, R119; first-public-record notes on 63 Solutions.
- 17:05 R119 recorded: Johnson's dataset, no conflicts.
- 16:58 P2 §6 'Field descent and multipliers' (step C5).
- 16:41 R118 recorded: the two ProofXiv papers were first on 27 Solution rows and on support parity.
- 16:30 P2 §5 'A prime dividing n once' (step C4).
- 16:24 R117 recorded: the NL family is in Polhill 2009 (C12 known); the transfer theorem's credit SURVIVES.
- 16:08 P2 numbers from p2-baseline-4: 110 Solutions, 3,330 open.
- 16:06 Z110: four new (243, 121, 40) SDS (N14598, N14599, N14600, N14602) settled `exists`.
- 15:57 R116 recorded; C112 (no SDS with n = 196 on C7 × C49) proved on paper. Tier 3 Lean (cross-constant subgroups, the ramified theorem at a second prime, skew Hadamard minus PDS).
- 11:59 R115 recorded: the four (243, 121, 40) sets SURVIVE as new Solutions.
- 11:56 The fold (`HasDS.hasSDS_fold`) in Lean; the signed Johnsen condition at 11:48.
- 11:47 Lean existence of the four (243, 121, 40) sets (N14598, N14600, N14602 at 11:43; N14599).
- 11:27 R114 recorded: Lander round-1 lemmas SURVIVE. Tier 1 Lean at 11:26.
- 06:54 R113 recorded: the NL family construction SURVIVES; C12 proved on paper.
- 01:05 `xcheck_tables`, the independent Rust re-check of the cross-table hits.
- 00:43 P2 §4 'Characters and self-conjugacy' (step C3); §3 'Counting conditions' (C2) at 00:18.
- 00:21 R112 recorded: the cross-table pipeline SURVIVES.

## 2026-11-29

- 23:47 P2 §2 rewritten along the frame (step C1).
- 23:25 R111 recorded: credits for C33 (ours), C104, C105 (Arasu–Ma Prop. 2.3) and the transfer theorem (counts 330 and 116).
- 23:19 P2 `sieve.py`, the census by method family (step B1).
- 22:30 R110 recorded: C109, C110 (single-subgroup form) and C111 SURVIVE. C109 verified.
- 22:28 P2 `frame.md`, the plan for the reframed paper (decisions 44–49); old frame tagged p2-old-frame.
- 22:14 R109 recorded: C108 SURVIVES (the Second Multiplier Theorem fails too). C108 verified.
- 22:08 C110 (Ma's lemma needs a cyclic Sylow subgroup) in the root; C109 (Johnsen, Lean) at 22:07.
- 22:04 C111 (local versus global) recorded, proved by computation.
- 21:54 C108 (Hall's First Multiplier Theorem and the multiplier conjecture fail) recorded; its Lean in the root since 24294269.
- 17:15 R108 recorded: five rewritten P2 statements FLAWED in wording.
- 16:16 Ma's lemma without condition (C) in Lean (`General/Ma.lean`).
- 16:05 P2 numbers from p2-baseline-3.
- 16:03 Z105–Z109: 13 open rows settled `none` (rigid lift, quotient split, Klein join, orbit search, tomography).
- 10:44 Full axiom check at p2-baseline-2: 114,731 constants in 2,933 modules, only `propext`, `Classical.choice`, `Quot.sound`.
- 10:37 P2 numbers from p2-baseline-2 (19,069 cases ours, 3,347 open, 104 Solutions).
- 10:33 Z102–Z104: 87 open rows settled `none` (C104–C106); 3 rows settled as a correction (C107, literature).
- 10:33 Integration: the IndexQ, IndexQSign and OneZero rows and 13 newly checked row modules in the root; root build `--wfail` passed.

## 2026-11-28

- 18:57 The transfer theorem in Lean; the doubling construction (18:35) and general forms of P2's main theorems (18:34).
- 16:58 R107 recorded: the Lander case behind the full spike rule is still open.
- 16:14 Non-multiplier facts in Lean (O63, O448, O500, CW(91, 36)).
- 16:08 The user approves the 87 C104–C106 cases as Solutions and the 3 C107 cases as corrections.
- 16:04 C104–C107 recorded (C104 verified: `IndexQ.lean` in the root); R105 (C104–C107 SURVIVE; C107 known) and R106 (E1/E2/E4 refuted as stated) recorded.
- 15:07 N2996 out of Z50, credited to Gordon; our cases decided by Gordon's 0363d5b: 105 (87 none, 18 exists).
- 14:39 P2 revision decisions (25 points with the user).

## 2026-11-27

- 17:53 O33, the (4096, 2146, 1122) SDS in Z2^12, checked in Lean.
- 17:42 R104 recorded: C12's NL family open from m = 7 in the literature reached.
- 17:04 P2 appendix of statements and Lean names (`appendix.py`); §6 (16:47) and §7 (16:29) first drafts.
- 16:19 R103 SURVIVES; C18 (conditional form) and C30 verified (general Lean at 15:56).
- 15:39 P2 §5 first draft; §4 at 15:24.
- 15:18 P2 §3.2–§3.8 first drafts (from 14:41); §3 complete.
- 00:03 P2 §3.1 citations closed.

## 2026-11-26

- 23:12 P2 §3.1 first draft.
- 22:19 P2 §2 corrected per R102.
- 22:08 R102 recorded: P2's five open statements refuted as drafted; credits of C56, C60, C68 D, C72, C74, C92 and Z29, Z53, Z67, Z69, Z77, Z78, Z97 corrected.
- 20:58 P2 preliminaries, first draft; introduction and abstract at 20:27; P2 restarted from a clean skeleton at 20:16.
- 20:40 C103 (the lift search of Z33) recorded as a claim.
- 20:05 R101 recorded; Z101 approved (six (64, 22, 6) sets, N670–N677). P2 baseline set (Z1–Z101).
- 19:57 Z100 approved (no CW(195, 100), C31); C31 verified in the root at 19:28.
- 18:25 Correction P5 approved (N14604, N31832, N63319: Gordon's constructions, database lag).
- 14:10 R100 recorded: credit gaps closed.
- 09:23 Z98 (C82, order-4 channels) and Z99 (C102, order-2 join) approved; R99 SURVIVES C82's row statement and C102 (07:55).
- 07:39 C102 (the order-2 channel join) recorded.
- 07:38 Z97 approved (planar zero set, 3 rows); Z96 (241 further sets) at 07:37.
- 07:36 Z92 (slice lemma, 132), Z93 (6), Z94 (6), Z95 (order-8 join, 23) approved; Z91 (Tan's channels, 21) at 07:35.
- 07:34 Z87 (rule T, 52), Z88 (23), Z89 (48), Z90 (line tomography, 12) approved.
- 07:33 Z79–Z86 approved (mod-q splits, Wilbrink at p = 2, line blocks, Z3 × Z3 coset counts, coset ownership, rule D).
- 07:31 Z75 (9), Z76 (Baumert, 11), Z77 (inertia, 44), Z78 (35) approved; Z73, Z74 at 07:29.
- 07:28 Z69–Z72 approved (halving, halved join, odd-fibre split, spike rule).
- 07:26 Z66 (45), Z67 (6), Z68 (25) approved; Z63–Z65 at 07:25; Z62 at 07:24.
- 07:23 Z60, Z61 approved; Z57–Z59 at 07:22; Z55, Z56 at 07:21; Z53, Z54 at 07:19; Z52 at 07:18; Z51 at 07:17.
- 07:15 Z51–Z56 as first approved (07:09–07:13, by P2 section) reverted: regrouped by rule.
- 06:43 R98 recorded: C62, C56, C64, C80 rows SURVIVE; N70039 finished (no SDS); all 212 rows reproduced.
- 03:18 R97 recorded (review of the Solution proposals); C63 verified (R96, R97).

## 2026-11-25

- 23:12 Solution tags written for the approved Z34–Z50: 969 rows in `instances.csv`.
- 23:09 Imported from Gordon's sds.json 0363d5b (approved by the user): N1797, N2714, N3844, N3846, N6434, N11104 settled `none` (Character search, Gordon 2026; no Lean of ours). Table 95.13%.
- 23:09 N63320 switched exists → none (approved by the user): our Lean proves no SDS on C475; Gordon's 0363d5b agrees. corrections.md updated.
- 23:04 R96 recorded: the credit check of everything ours; credit corrected in 23 claims (23:03).
- 22:44 C90 split joins: N7435 built, a second proof beside C98 (in the root; the table keeps C98 as its evidence). All 11 Z4 × Z2 rows done.
- 22:16 C99 (odd-fibre split), C100 (spike rule), C101 (fibre residues) verified; 37 rows settled `none`. Table 95.12%.
- 08:42 12 stored sets checked in Lean (SetRows Part02, Big.Part34; approved by the user 2026-11-24): N3010, N3245, N3387, N3389, N3406, N3540–N3543, N16891, N16915, N16916 settled `exists`. Table 95.07%.
- 07:55 C90 with split joins: N7436 settled `none`. Table 95.05%.
## 2026-11-24

- 16:48 Z34 approved by the user: N31751, N31757 settled `exists` (sets on C₇³ by E4 transfer of O500, O501). Table 95.05%.
- 16:46 The user approved settling the undecided (H228) rows with Lean proofs: 235 rows settled `none` (lists `scratch/w19/settle-*-new.tsv`; rules C82–C97 and earlier). New results for the paper. Table 95.05%.
- 16:46 C90 with split joins: N21872 settled `none`. Table 94.71%.
- 16:39 C98 (halved join, G2) verified; 13 rows settled `none`. Table 94.71%.
- 15:53 C90 with split joins: N7341 settled `none`. Table 94.69%.
- 14:55 C96 (cube rule) and C97 (quadratic period pair) verified; 19 rows settled `none` (17 undecided kept for the user). Table 94.69%.
- 14:30 C90 with split joins (`Z4Z2JoinSplit`): N21760 settled `none`. Table 94.66%.
- 11:34 C94 (descent D) and C95 (W2Q) verified; N44080, N44099, N43534 settled `none` (4 undecided kept for the user). Table 94.66%.
- 07:56 C90's half search: N22054 settled `none`. Table 94.66%.
- 05:54 C93 (SC2) verified; N739, N3716 settled `none`; 15 undecided rows kept for the user. Table 94.66%.
- 05:11 Rule Q2 complete in the root (Parts 05–07, 09, 10 rebuilt one at a time): N51500, N51433 settled `none`. Table 94.65%.
- 02:50 C90's half search (Δ even): N7471 settled `none`; Q2's N53303, N53308 (undecided) in the root for the user. Table 94.65%.
- 00:06 Rule Q2 (C91) Parts 01–04 in the root: 7 rows settled `none`. Table 94.65%.
- 00:05 C92 (RM) rows with packed precompute: 6 rows settled `none` (N18740 undecided, kept for the user). Table 94.64%.
## 2026-11-23

- 18:57 C90 extended to Z4 × Z2 (order-4 channels); N1174, N1175, N1179, N1180 settled `none`. Table 94.63%.
- 18:14 C92 (RM, ramified second multiplier theorem) verified; 3 rows settled `none`. Table 94.63%.
- 17:38 N207 settled `none` (C84, 22 slices); Rule Q's bitset rows (N25055, N58167, N34647, undecided) in the root for the user. Table 94.62%.
- 17:09 C91 extended (relaxation, narrow DP widths): 24 more rows settled `none`; undecided rows with Lean now 79 for Rule Q. Table 94.62%.
- 16:41 C85's joined columns (R89) and C82's ChannelPowSearch rows in the root; N12632, N12633, N7302, N4503, N4527 settled `none`. Table 94.59%.
- 15:43 C91 (Rule Q) verified; 24 rows settled `none`; 51 undecided rows and the sets N31751, N31757 (C₇³, Lean-checked) kept for the user. Table 94.58%.
- 13:49 C89 (Rule E) and C90 (order-8 join on Z2³) verified; 34 rows settled `none` (4 undecided kept for the user). Table 94.55%.
- 13:39 C88 (Arasu–Ma 2001 in SDS form, cyclic) verified; 6 rows settled `none`. Table 94.50%.
- 12:56 KleinJoinRows Parts 01–04, 09–11 (C74 Klein join) in the root; 23 G2 rows settled `none`. Table 94.49%.
- 11:36 C86 (exempt self-conjugate primes) and C87 (partial multipliers on G) verified; 20 rows settled `none` (5 undecided kept for the user). Table 94.46%.
- 10:55 C85 (Rule D) verified; N12604, N12605, N12704, N12705 settled `none`. Table 94.43%.
- Audit's lying-around items settled: 35 rows (SetRows Part00 sets, N65097 by C36, N8744/N8748 by C61, Ma tower rows). R85–R87 recorded. Table 94.42%.
- C82 (Tan Thm 3.4 at prime-power order, composite V) verified. C83 (rule T on any quotient) and C84 (centre dichotomy) verified: 22 rows; 6 more C78 rows from the split searches (`OrbitImageSplit`). 28 rows settled `none`. Paused by the user. Table 94.37%.
- C80 (channel joins over a rigid 2-group) and C81 (cross-link on Fix(t)) verified: 66 rows; plus 11 more C78 rows from the split searches (OrbitImageRows Part39+). 77 rows settled `none`. Table 94.33%.
- C79 (rule T, dead triples) verified; 32 rows settled `none`. R84 (the join ideator's angles) recorded: SURVIVES. Table 94.22%.

## 2026-11-22

- R83 (L2 round 2) recorded: SURVIVES. C78 (orbit fibres on an enumerated image, L1 round 2) verified; 153 rows settled `none`; 24 undecided rows wait for the user. Table 94.18%.
- C77 (Tan 2018 Thm 3.4 at prime order p, V = ZMod r) verified in Lean; no rows yet.
- C76 (integer channels) verified; 3 rows settled `none`. KleinJoinRows kept out of the root until the g2b driver reports clean (Part02 failed in the root build). Table 93.96%.
- C75 (coset ownership, G1e) verified; 6 rows settled `none`; 2 undecided wait for the user. Agent started on Tan 2018 Thm 3.4 at general order (blocks the join/channel cluster). Table 93.96%.
- R81 (L1 round 2), R82 (G1e round 2) recorded: SURVIVE. C74 (halving, G2 round 2) verified; 17 rows settled `none`. Table 93.95%.
- R80 (G2 round 2) recorded: SURVIVES. C73 (the ramified multiplier and slice orbits) verified; axioms standard; 34 rows settled `none`; 2 undecided rows wait for the user. Table 93.92%.
- C72 (confinement, agent U) verified; axioms standard; 25 rows settled `none` (15 G4/G5/G8, 10 L2c); 7 undecided rows wait for the user. Table 93.88%.
- C71 (rule W, slice weights; G3 successor) verified; axioms standard; 39 rows settled `none`; 16 undecided rows wait for the user. Table 93.84%.
- C70 (S8′, coset counts on Z_3 × Z_3, agent V) verified; axioms standard; 7 rows settled `none`; 7 undecided rows wait for the user. Table 93.79%.
- R79 (G7 line budgets S8′) recorded: SURVIVES. C69 (the slice lemma and rule P, agent T) verified; axioms standard; 28 rows settled `none`; 13 undecided rows wait for the user. Table 93.78%.
- R77 (G3 family rules) and R78 (G4/G5 family rules) recorded: both SURVIVE. G7 ideator reported. Paused by the user: no agents, no heartbeat.

## 2026-11-21

- 14:00 C66: FixedSubgroupRows Part01 rebuilt and in the root, axioms standard; 6 more rows settled. Table 93.74%.
- 13:20 C66 (the fixed-subgroup congruences, the L1 family rule) verified; axioms standard; 83 rows settled `none`. Table 93.73%.
- 13:00 C68 (edge splitting and the k = v − 1 rules, agent S) verified; axioms standard; 33 rows settled `none`. The 18 undecided rows it also kills wait for the user. Table 93.61%.
- 12:30 C67 (orbit fibres on the rigid image, the L2 family rule; agent P) verified: root build `--wfail` 12:25, axioms standard; 160 rows settled `none`. Table 93.56%.
- 09:50 C65 (G2's fixed-fibre squeeze, agent Q) verified: root build `--wfail` 09:44, axioms standard; 11 rows settled `none`. Running at the usage limit: agent P (L2 rules), agent R (L1 rule), ideator on G6/G7/G9; stopped, resumable from their progress files.
- 08:35 R72 recorded (O4's review of S8, H85). C64 (S8 on Z_q² × V, agent O) verified: root build `--wfail` 08:28, axioms standard; 75 rows settled `none`. Table 93.32%.
- 07:45 Root build `--wfail` 07:40 (12 modules); axioms standard; settled 14 (C62 OrbitLatticeRows Part06–07: 10, C54 RL: 2, C53 ChannelJoinRows: 1, sets: 1). Table 93.21%. Margins restored (RESERVE 4 GB, watchdog 4/2 GB, 4 jobs, env -M 6 GB); agent O on S8, ideators (Fable 5.2) on families L2 and G2.

## 2026-11-20

- 19:50 C61: FibreQuotRows Part02–03 in the root (19:35), axioms standard; 9 rows settled `none`. Table 93.19%.
- 19:45 Root build `--wfail` 19:35 (16 modules); axioms standard on 30 rows; settled 30 (C62 OrbitLatticeRows Part04–05, MF, RL, sets). Table 93.18%. C63 (I24's Ma tower, agent M) proved; its rows next round.
- 18:55 C62 (the mod-q split on multiplier orbits, agent I) verified: root build `--wfail` 18:44, axioms standard; 24 rows settled `none` (OrbitLatticeRows Part01–03). Table 93.14%.
- 18:50 Root build `--wfail` 18:42 with 41 more modules (40 old A7 CosetRows parts, built but never imported); axioms standard on 91 rows; settled 91: 51 by A7 (C10, CosetRows: H1), 14 by C55 (Part29), 2 by C61 (now verified), 24 sets. Table 93.10%.
- 17:50 C55: QuotSplitRows Part28 in the root (17:39), axioms standard; 15 rows settled `none`. Table 92.98%.
- 17:45 C59 (W2) and C60 (planar zeros, agent K) verified: root build `--wfail` 17:39, axioms standard; settled 26: 14 by C59, 3 by C60 and 9 from the lanes. Table 92.95%.
- 17:30 C55: QuotSplitRows Part01 in the root (16:56), axioms standard; 14 rows settled `none`. Table 92.92%.
- 17:25 C58 (the self-conjugate value model, agent G) verified: root build `--wfail` 16:56, axioms standard; settled N18749 (C58) and N11930 (C50, MFRows Part03). Table 92.90%.
- 15:21 C57 (F3's block structure and rules B, M1, Z2, agent F) verified: root build `--wfail` 15:19, axioms standard; 13 rows settled `none`. Table 92.90%.
- 14:41 C56 (the inertia rule at a = 1, agent H) verified: root build `--wfail` 14:38, axioms standard; settled 48: 45 `none` (InertiaRows: H149's 11 and 34 more) and 3 sets. Table 92.88%.
- 13:54 Root build `--wfail` clean (27 modules added: C53's ChannelJoin and Part04, C55's QuotSplit, Fincke, tests and Part26, 10 set parts, JoinCosetRows Part30 slices, MFRows Part03 slices); axioms standard on 32 rows; settled 32: 30 sets `exists` (SetRows), N3025 `none` (C55, now verified), N6802 `none` (C53). Table 92.81%. `Tests.ChannelJoin` left out of the root: stale, its last build failed (`ring`).

## 2026-11-19
- 22:54 Settled N20961 none by C38 ([R70](reviews/R70.md) SURVIVES; in the root since 2026-11-10; axioms standard). Table 92.76%
- 22:21 Settled 86 rows (`scratch/w19/round2213-safe.tsv`): 66 `exists` by the rounds' sets (`SetRows`), 20 `none`: C50 8 (MF, `MFRows` Part01–02), C52 6 (`CycRows`), C54 4 (RL, `RigidRows` Part01), C10 2 (`A4Rows`). Root build `--wfail` 22:13 with 48 modules added (C54's Rigid, LiftFibre, RigidLift and tests, MF's tests and parts, the ant agent's chains, 22 set modules); axioms standard on all 86 (planted control caught). C50 and C54 verified. Table 92.76% (none 64,919, exists 518, open 5,106)
- 20:14 C54 proved ([R60](reviews/R60.md) SURVIVES): RL, O2's rigidity lemma and the fibre-pruned lift (`Rigid.lean`, `LiftFibre.lean`, `RigidLift.lean`, tests built `--wfail`); 16 of the 29 rows generated (`RigidRows`, `solver/rigidrows.py`), building
- 20:05 Settled 150 rows (`scratch/w19/round1907-safe.tsv`): 60 `exists` by the rounds' sets (`SetRows`), 90 `none`: C10 51 (`A4Rows` 33 through C16, `JoinCosetRows` 18), C53 21 (`ChannelRows`), C51 9 (`RCosetRows`), C52 5 (`CycRows`), C36 2 (N40420, N65048), C34 1 (N4195), C47 1 (N60164). Root build `--wfail` 19:16 with 59 modules added (the agents' rules, C47's ModQSplit, the set parts; `CycRows.Part11a` dropped for an unscoped option); axioms standard on all 150 (one programmatic check, a planted `native_decide` caught). C47, C51, C52, C53 verified. Table 92.64% (none 64,899, exists 452, open 5,192)
- 18:08 C50 proved ([R59](reviews/R59.md) SURVIVES): MF, the partial multiplier theorem on a quotient (hand-over H128; `MultiplierPartial.lean` built `--wfail`, 55 s, 2.7 GB). 12 of R59's 20 decided rows generated (`MFRows`, `solver/mfrows.py`); N45481 and six rows above the kernel budget go to the end list
- 16:16 Settled 224 rows (`scratch/settle/batch5-safe.tsv`): 163 `exists` by the rounds' sets (objects O108–O524, Lean `SetRows`, `solver/setrows.py`; each set checked exactly in Python and by `checkSet` in the kernel), 61 `none` by C48 (complement positivity, `ComplementRows`) and C49 (H2, `TwoTorsionRows`), [R55](reviews/R55.md); 9 more rows already `none` gain C48's evidence. Root build `--wfail` 16:06; axioms standard. C48, C49 verified. Table 92.43% (none 64,809, exists 392, open 5,342)
- 13:28 Settled 96 rows none (`scratch/settle/batch4-safe.tsv`): C46 77 (`MaCosetCountRows`, [R51](reviews/R51.md)), C41 10, C36 8, C43 1 (N758). Root build `--wfail` 13:22 with MaCosetCounts, its six parts and tests and the rows built since; axioms standard (C46's 78 theorems; `scratch/settle/axioms4.out`). C46 verified. Table 92.11% (none 64,748, exists 229, open 5,566)

## 2026-11-11
- 14:42 Settled 20 rows none (`scratch/settle/batch3-safe.tsv`): C44 15 (`TomographySquareRows`), C45 2 (N1575, N1593, `TwistSelfConjRows`), C36 2 (N8944, N8999), C41 1 (N31745). Root build `--wfail` 14:40 with TomographySquare, TwistSelfConj and their rows and tests; axioms standard (R50, `scratch/settle/axioms3.out`). C44, C45 verified. Table 91.97% (none 64,652, exists 229, open 5,662)
- 14:20 Settled 362 rows none (and merged evidence on 4 C35 rows; `scratch/settle/batch2-safe.tsv`): C41 147 (`TomographyQuotRows`), C42 67 (`KleinTomographyRows`), C39 52 (`MaCountRows`), C43 41 (`TomographyFlatRows`), C36 32 (`MaDivided2Rows`), C38 14 (`MaDividedResRows`), C40 9 (`TomographyRows`). Root builds `--wfail` 2026-11-10 21:42 and 22:01; axioms standard (R45–R49, `scratch/settle/axioms.out`, `axioms2.out`). C36, C38–C43 verified. Table 91.95% (none 64,632, exists 229, open 5,682)

## 2026-11-10
- 19:40 C42 proved (refuter SURVIVES, [R48](reviews/R48.md)): tomography on a Z_2 × Z_2 × Z_3 quotient mod 4 (I23; `KleinTomography.lean`, 67 open rows, built). Root and settle next
- 18:14 C41 proved (refuter SURVIVES, [R47](reviews/R47.md)): line tomography on a Z_p × Z_p quotient (I23; `TomographyQuot*.lean`, 141 rows generated, 85 built at review, 15 more Z_11² quotient rows after it). Root and settle next
- 15:21 C38 and C39 proved (refuter SURVIVES, [R46](reviews/R46.md)): the divided vector's residue class (14 rows) and value counts (52 rows). Root and settle next
- 15:13 C40 proved (refuter SURVIVES, [R45](reviews/R45.md)): line tomography on Z_p × Z_p (I23; `Tomography*.lean`, 9 rows built). Root and settle next
- 12:52 Settled 23 rows none by C34 (`MaDividedRows`, 26 rows in the root; N23638, N23776, N33320, N33533 were already C35's and keep it, with "also C34"; N4195, N19445 still building) and N464 by C37 (`PairRows.N464`, [R44](reviews/R44.md)). Root build `--wfail` with MaDivided, the 26 rows, Doubling, PairSearch, PairCheck, PairRows.N464 and its tests (EvenContraction's `false_of_noVectorQ` renamed `false_of_noVectorQ_vec` to end a clash with MaDivided's); axioms of the 27 theorems standard. C34 verified for its built rows, C37 verified. Table 91.43% (none 64,270, exists 229, open 6,044)
- 03:37 C36 proved (refuter SURVIVES, [R43](reviews/R43.md)): the divided contraction two levels below a Ma quotient (`MaDivided2.lean`, 49 open rows; rows building). Root and settle next
- 02:02 Settled N6970 (171, 154, 135) in C₃ × C₅₇ none (C10x): contraction to C₃ × C₃, `noVector` in 45 kernel checks over 4 part modules and a join (`Answer/N6970`, prefix depth 3; the join's `simp` needed `and_assoc`), root build `--wfail`, axioms standard. N2847, N2863, N26266, the other C10x rows, are C33's. Table 91.40% (none 64,247, exists 229, open 6,067)
- 01:58 Settled 236 rows none (`scratch/settle-batch1.tsv`): C33 151 (`MaEdgeRows`), C32 21 more (`FieldDescentRows`; 39 of its 60 cite C33 first), C35 62 more (`FieldDescentChainRows`; 4 cite C33), P3's N7412 (`HalfRows.OrbitCited`; N33806, N61082 cite C33), N27692 (C7's integer test, `MarkedCountsInt`). C32, C33, C35 verified: root build `--wfail` (MaEdge's and MarkedCountsInt's `Decidable` instances named to end a name clash), axioms of all 155 cited theorems propext, Classical.choice, Quot.sound. Table 91.40% (none 64,246, exists 229, open 6,068)
- 01:32 C35 proved (refuter SURVIVES, [R41](reviews/R41.md)): field descent along a chain (P18 M2; `FieldDescentChain.lean`, `FieldDescentChainRows.lean`: 66 open rows, 4 of them also C33's). In the root; settles after the root build

## 2026-11-09
- 23:36 C33 proved (refuter SURVIVES, [R40](reviews/R40.md)): Ma's lemma at its edge forces p ∣ λc; with a cyclic Sylow p of order ≥ p² and p² ∣ n, p ∣ λ (`MaEdge.lean`, `MaEdgeRows.lean`: 151 open rows, incl. N2847, N2863, N26266). In the root; settles after the root build
- 22:54 C32 proved (refuter SURVIVES, [R39](reviews/R39.md)): field descent, one step at an odd prime (P18 M1; `FieldDescent.lean`, `FieldDescentRows.lean`: 60 open rows, 39 of them also C33's). In the root; settles after the root build
- 22:53 C30 proved (E14's refuter SURVIVES, [R38](reviews/R38.md)): signed combinations of an RDS (P2's Prop rdscomb), with P2's other paper-only remarks
- 22:22 D14x goes to Open: no published Ma-type bound for non-cyclic Sylow subgroups transfers to SDS; the no-loss form would kill 70 `exists` rows (`scratch/d14x/report.md`)
- 21:21 C29 verified (refuter SURVIVES, [R35](reviews/R35.md); `MaComb.lean` in the root, axioms clean): 11 rows settled none (`MaCombRows`). Table 91.06% (none 64,010, exists 229, open 6,304)
- 20:52 E11(a): all 11,236 constants of SignedDifferenceSets depend only on propext, Classical.choice, Quot.sound (`scratch/e11/AllAxioms.lean`, `collectAxioms` over the library). C29 proved in Lean (`MaComb.lean`, 11 rows in `MaCombRows.lean`); refuter next
- 20:50 Settled 8 rows: N14604, N31832, N63319 exists (P5: Gordon's Prop 2.3 and Thm 4.1, database lags; objects O105–O107, [R7](reviews/R7.md)); N44059, N44123 (C20x), N9193, N63757, N60340 none by A7 (CosetRows Part52, Part61). C24 verified (ModQ in the root; its `charSum` renamed `charSumMod`, it clashed with RealChars'). Root build clean, axioms clean. Table 91.05% (none 63,999, exists 229, open 6,315)
- 20:32 Settled 8 rows none by A7 (C10, C16; [R27](reviews/R27.md)): CosetRows Part22–35 imported (with OrbitRows Part78–85), root build clean, axioms clean. Table 91.04% (none 63,994, exists 226, open 6,323)

## 2026-11-07
- 17:13 Z11's credit corrected (approved by the user; P1 refuter round 2, [R33](reviews/R33.md) R2-2): He–Wu Cor 4.5 covers d = 1 only with v = p^m, p ≡ 3 mod 4, m even (N30948 (337,336,20) in C₃₃₇ is a Z11 row with d = 1 open after He–Wu)
- 16:25 Credits corrected in `solutions.md` (approved by the user; refuter on P1, main folder [R33](reviews/R33.md) F7, F9, F10, F12): Z9 on Gordon Lemma 5.2; Z11 general λ ours beyond d = 1 (He–Wu Cor 4.5); Z14 P − {0} step He–Wu Thm 5.3; Z28 the search of Gordon §5 (after Arasu–Gordon–Zhang Algorithm 1); Z33 contraction and lift as in Gordon §5; Z29 halving Schmidt–Smith 2013 Lemma 6.2; Z19 wording
- 13:10 The user approved Solutions Z7–Z33 (19 rules: 16,049 rows `none`; 6 object families and N35840: 46 rows `exists`; `solutions.md`, `instances.csv` solution column) and `corrections.md` (11 rows Gordon lists Open that published constructions settle).
- 12:47 Settled 96 rows none: 94 by C26 at c = 1 through their halved row (HalfRows, refuter c26 SURVIVES, [R28](reviews/R28.md); 15 parts and 9 rows built alone; 6 rows deferred, their halved orbit check needs over 13 GB in one process), N177, N178 SDS(36,29,20) by I16's lift (LiftRows Part08, 09; the lift refuter's engine also finds none). Root build clean, axioms clean on all. Table 91.03% (none 63,986, exists 226, open 6,331)
- 11:19 Settled 6 rows none by I16's lift search (LiftRows Part02–07; the refuter's own engine also finds none): N76, N77 SDS(27,22,3), N134, N135, N136, N138 SDS(32,28,12); root build clean, axioms clean. Table 90.89% (none 63,890, exists 226, open 6,427)
- 09:20 N70 SDS(27,17,4) on C₃³ settled none: I16's contraction-then-lift (`LiftRows.n70_not_hasSDS`, helper L's `LiftSearch.lean`, refuter SURVIVES), root build clean, axioms clean. Table 90.88% (none 63,884, exists 226, open 6,433)
- 07:50 N363, N71 settled none: I5's orbit exhaustion in slices (helper X's `OrbitSearchSplit.lean`, refuter SURVIVES, [R31](reviews/R31.md)); OrbitRows Part60–77 in the root, build clean, axioms clean. Table 90.88% (none 63,883, exists 226, open 6,434)
- 07:20 N449 settled exists: O101 (I21 doubling) checked in Lean (`Answer.N449.hasSDS`, root build clean, axioms clean). Table 90.88% (none 63,881, exists 226, open 6,436)
- 07:05 C28 verified (refuter SURVIVES, root build clean, axioms clean): 7 rows settled none (EvenRows N664, N675, N741, N763, N4672, N4712, N4762); N20961 waits for a lighter build. Table 90.88% (none 63,881, exists 225, open 6,437)
- 06:35 Settled 49 rows none by A7 (C10, C16; refuter a7 SURVIVES, [R27](reviews/R27.md)): CosetRows Part08–14, 16, 18–21, 46–49, 51 imported, root build clean, axioms clean on all 49. Table 90.87% (none 63,874, exists 225, open 6,444)
- 05:10 C25 verified (refuter SURVIVES, root build clean): 26 rows settled none (CosetRows Part95–98, A7 with self-conjugate primes, helper Y). Table 90.80% (none 63,825, exists 225, open 6,493)
- 04:45 Settled 447 rows (round 10, root build clean): C26's parity rule (`DescentRows`, refuter SURVIVES) → 177 none; C27 (`UnramifiedRows`, refuter SURVIVES) → 259 none; objects → 11 exists: N11602 (O63), N31880 (O66), N31994 (O67), N14597 (O64), N14828 (O65), N931 (O84), N933 (O82), N934 (O83), N939 (O104), N14471 (O102), N14472 (O103). C26, C27 verified. Table 90.76% (none 63,799, exists 225, open 6,519)
- 02:36 C27 proved and in Lean (`UnramifiedDescent.lean`, built clean): Schmidt's field-descent bound for n prime to m, the descent from C10's multipliers, φ(m) n ≤ m F c²; it kills 259 open rows (`UnramifiedRows.lean` building) and no `exists` row; I10's ramified part stays open
- 02:05 O104: a (72, 48, 12) SDS in C₃ × C₂₄ for N939 (open), by twisted doubling of a (36, 15, 6) Menon–Hadamard difference set in C₄ × C₃² (the halved parameters are an ordinary difference set, so not in Gordon's table)
- 01:50 Two (243, 82, 1) sets: O102 in C₃⁵ (N14471, He–Chen–Ge Thm 4.1 with x₁ = 0) and O103 in C₃³ × C₉ (N14472, the same construction on a non-split index-3 subgroup C₃⁴; new); both open, Lean checks queued
- 01:45 Settled 680 rows (refuter a7 SURVIVES, [R27](reviews/R27.md), root build clean): A7's built parts (CosetRows Part01–07, 40–43, 45) → 667 none; objects O61, O62, O71–O81 → 13 exists (N236, N448, N463, N1008, N3539, N10864, N12056, N13963, N16190, N18527, N19488, N49190, N49624). Table 90.13% (none 63,363, exists 214, open 6,966)
- 01:10 I10 alive: Schmidt's F-bound (F from Tan's survey) fires on 538 open rows, 347 in no pending batch, on no `exists` row; Lean route open
- 00:55 Doubling over all halved sets: O101 for N449; N464 fails on all 648 halved sets, so it has no SDS by exhaustion (exploration, not yet in Lean)
- 00:50 Database audit: 22 `exists` rows of Gordon's database have no valid stored set; valid sets built for 10 more (O85–O94, Paley and zero, quartic classes), 7 still without a witness (state.md, Needs the user)
- 00:40 Two more sets by doubling: O83 (72, 40, 4) in C₆ × C₁₂ for N934, O84 in C₂ × C₆ × C₆ for N931 (both open)
- 00:35 Fourth set by doubling, twisted: O82 (72, 40, 4) in C₃ × C₂₄ for N933 (open); I16's lift search: no set for N76 in 281,564 nodes
- 00:35 Third set by doubling: O81 (128, 68, 4) in C₂⁷ for N3539 (open); Lean check queued
- 00:30 Two new sets by doubling (I21): O79 (54, 38, 2) for N448 and O80 (54, 46, 10) for N463, both open; Lean checks building
- 00:20 C26 at c = 1 in Lean (`MaDescentFull.lean`): 112 rows through their halved row (`HalfRows.lean`), with `DescentRows.lean` (177) building

## 2026-11-06
- 23:40 1,620 more open rows settled in Lean by I13 (C9, C10 verified for every n: `MultiplierWitt.lean`, `OrbitRows/Part33–59`); refuter SURVIVES ([R26](reviews/R26.md)). Gordon's table 89.16% settled
- 23:15 Eight published Paley-and-zero / quartic sets (core class 0a, open in the table) recorded as O71–O78, each rechecked exactly; Lean checks building
- 23:05 C22's p = 2 equality verified (refuter round 7 SURVIVES, [R25](reviews/R25.md)): 63 rows settled; N79, N80 settled by contraction (`Answer.N79`, `Answer.N80`, E5). Gordon's table 86.86% settled
- 23:00 Ideator round 3's ten sets recorded as O61–O70 (X1–X3), each rechecked by direct autocorrelation; Lean checks building
- 22:40 C22 (divisibility form) verified: refuter round 6 SURVIVES ([R24](reviews/R24.md)); its 159 still-open rows settled (127 of its 286 went to C21 first). N58470 settled `exists` (O38). C22's p = 2 equality in Lean (`SylowTwo.lean`, 63 rows). Gordon's table 86.77% settled
- 22:05 1,457 more open rows settled in Lean by C21 (`MaRows`, `maRule`): refuter round 5 SURVIVES ([R23](reviews/R23.md)). Gordon's table 86.55% settled
- 22:00 C22 in Lean (divisibility form): `not_hasSDS_of_sylow` (`SylowTrace.lean`), `SylowCheck.lean` built
- 21:05 C21 in Lean: `maRule : MaRule` (`MaLemma.lean`) builds with `--wfail`, axioms clean; rows by helper U, refuter next
- 20:55 Root `lake build --wfail` of the whole library passes (33 s, 2.5 GB)
- 20:50 C22 proved (Sylow trace rule): refuter SURVIVES ([R21](reviews/R21.md)), 464 open rows; I12 alive
- 20:35 151 more open rows settled in Lean: C23 (CRT over self-conjugate primes, `CompositeModulusRows`) 132 → none; I15's O40–O58 (signed RDS combinations) 19 → exists. Refuter round 4 SURVIVES ([R22](reviews/R22.md)). Gordon's table 84.48% settled
- 20:30 C23 verified; I13 alive: helper W proved C9 for every n ≠ 0 prime to v through Witt vectors in scratch (`scratch/agentW/report.md`, no `sorry`, axioms clean); integration into the library started
- 20:05 C21 proved (Ma's lemma on mixed quotients): refuter SURVIVES ([R20](reviews/R20.md)), 1,483 open rows; I11 alive
- 19:50 I15 alive: O40–O60 built by `solver/rdscomb.py`, N3243's Lean answer builds (kill test)
- 19:40 Ideator round 2 recorded: ideas I11–I15 (new), claims C21–C23 (open); refuters on C21, C22; helper W on I13's spike
- 3,496 more open rows settled in Lean: I5 orbit rows (C15 + verified orbit search) 2,607, C7 236, C17 213, C19 297, C20 144 → none; O34–O37 and O39 (N24177) → exists. Gordon's table 84.3% settled; every module built alone with `--wfail`, the root build waits for free RAM (it needs ~9 GB)
- C20 verified: refuter SURVIVES ([R19](reviews/R19.md)); its kills are the ramified-prime congruence at 3
- C7 and C17 verified, the I5 orbit rows' Lean statements checked: refuter SURVIVES ([R17](reviews/R17.md)), 3,050 rows ready to settle once the root builds; instance names fixed (they collided)
- C18 proved (n ≥ 2): refuter SURVIVES ([R16](reviews/R16.md))
- C19 in Lean (`GaussChars.lean`, 297 rows `GaussCharsRows.lean`); refuter pending
- 20 open rows → exists: O13–O32's Lean answers build (`Answer/N<id>.hasSDS`), each refuter-checked against the literature (found-sets, nl-family); proposed under "Needs the user"
- E11 done: E10's 3,583 remaining rows at cap 10⁵, 110 none, 3,473 cut
- C17 in Lean: `RealChars.lean`, 213 rows (`RealCharsRows.lean`); refuter on the Lean statement pending
- C18 new, open: an RDS minus its subgroup is an SDS when q = (n + 1)²; found by the refuter of E10's objects; gives O39 for the open N24177 (300, 55, 6), Lean pending
- O34–O38: refuter SURVIVES, new (O38 is C18's n = 7 member, [R14](reviews/R14.md)); C11 verified (`Pds.lean`, refuter SURVIVES)
- C17 proved: refuter SURVIVES ([R15](reviews/R15.md)); 213 open rows at r = R, Lean by helper F in progress
- 7,835 open rows → none by the verified rules in Lean (C5 3,858, C13 2,213, C14 1,387, C8 377; root `lake build --wfail` passes): Gordon's table 68.2% → 79.3% settled; proposed as four Solutions under "Needs the user"
- C15 and C16 new and verified: C9 and C10 for squarefree n in Lean (`Multiplier.lean`), refuter SURVIVES ([R13](reviews/R13.md)); C9, C10 stay proved for general n
- C13 and C14 verified: refuter SURVIVES the Lean statements, the checkers and all 16 row chunks ([R12](reviews/R12.md))
- C1 and C8 verified: `Square.lean`, `Parity.lean` build, axioms clean, refuter SURVIVES ([R11](reviews/R11.md))
- C14 new (box bound), proved in Lean (`Box.lean`): with C5 and C13 it kills exactly C6's 7,458 open rows, so C6 needs no search; refuter pending
- C13 new (C6's arithmetic part), proved in Lean (`Moments.lean`); refuter pending
- C5 verified: `not_hasSDS_of_selfConj` (any j) builds, axioms clean, refuter SURVIVES its Lean statement ([R10](reviews/R10.md))
- I3–I9 new and alive (rules I3, I4, I5, I6 for `none`; constructions I7, I8 and the orbit search I9 for `exists`); I10 (Schmidt's bound) new
- C5–C11 new, proved on paper, refuter SURVIVES each (rules SC, SC++, A2, A3; the multiplier theorem with a fixed translate; A7; the PDS lemma λ′ − μ = 2): [R4](reviews/R4.md), `extensions`, `a5-a3`, `nl-family`; no Lean yet
- C12 new, open: NL_{2^m}(2^(m−1)+1) PDS for every m (members m = 3–6)
- C4 new (coset sums: absolute sum ≤ k with k's parity; fibre sizes): proved in Lean (`Contraction.lean`), refuter pending
- E7 suspended at 11 of 22 at the user's request: N131 found (O13, Lean pending), N70, N71, N76, N77, N168, N176, N177, N178, N194 exhausted (no Lean proof), N133 cut
- N79, N80: Lean proofs by contraction build (11 of E5's 12); N93 needs the split search (`noVector_of_top`), not yet built; statuses after axioms and the refuter
- Refuter SURVIVES on N35840 (claim and status, [R3](reviews/R3.md)): proposed as a Solution under "Needs the user"
- E5 (contraction, open v ≤ 40): 12 Instances have no vector on a quotient; Lean's `noVector` proves 9 so far (N46, N47, N95, N168, N176, N220, N221, N223, N224), statuses after axioms and the refuter

## 2026-11-05
- N35840 (361, 316, 141) in C₁₉ × C₁₉: exists, O12 Lean-checked by the new fast set check (`SetCheck.lean`, `decide +kernel`, 77 s); refuter and the literature check next
- E6 (I2, octic cyclotomic sign vectors, every q ≡ 1 mod 8 up to 10⁵): sporadic sets at 9 fields, no family; one open Instance hit, N35840 (361, 316, 141) in C₁₉ × C₁₉: O12, Lean pending
- N67, N73: credited to Gordon 2022 (Prop 2.3, Thm 4.1) by the importer, which now lets a literature construction take the credit over our own set
- Z3 (N49), Z4 (N61), Z5 (N62), Z6 (N68) approved by the user: Solutions in `solutions.md` and the repo README
- Research stopped by the user; E4 stopped at 31 of 53 Instances (`experiments/E4.md`), E5 stopped in its validation with no output
- Refuter on E4's sets: N49, N61, N62, N68 SURVIVE (N61's origin: He–Chen–Ge at m = 1); N67, N73 FLAWED as status: already in Gordon 2022 (Prop 2.3, Thm 4.1), Open in the database by mistake; N63319, N14604, N31832, N14471 lag the same way
- Z1 (N3) and Z2 (N32) approved by the user: Solutions in `solutions.md`
- Goal approved by the user: `IsSDS`, `HasSDS`, and the key → `ZMod` product rule
- Refuter SURVIVES on N3, N32, C2, C3 (independent brute force, Lean rebuild, axioms); C2, C3 verified; N3, N32 proposed as Solutions
- E4 (I1 to the first set, open Instances v ≤ 40): sets O6–O11 settle N49, N61, N62, N67, N68, N73 as exists, Lean-checked (`Answer/N<id>.hasSDS`); none for N30, N89, N90 (no Lean proof yet)
- Migrated to Instances: `instances.csv` from Gordon's table (70,543; He–Wu applied, 22,457 open); S1 → N3, S2 → N32 (`Answer/N3`, `Answer/N32`); `cases.md`, E2 and E3 binaries removed (no runs recorded)
- S1, S2: no SDS, proved in Lean (`CaseS1`, `CaseS2`; C2, C3 in Lean); refuter pending, statuses unchanged until it reports
- Goal audit: refuter SURVIVES on `IsSDS`/`HasSDS`; approval pending
- E1: I1 exhausted for S1 (9,8,1) in C₃×C₃ and S2 (20,17,8) in C₂×C₁₀: no SDS (engine validated, triage script agrees; Lean pending)
- Set up: goal `HasSDS` stated, audit running; O1–O5 checked by `IsSDS` in Lean; C1, C2, I1 new; cases S1, S2 from the triage
