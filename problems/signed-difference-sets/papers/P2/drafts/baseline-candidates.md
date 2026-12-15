# Candidate Solutions of the new baseline (2026-12-04): for the user's approval

**Approved by the user (2026-12-04 19:45): the 23 by C90, C55 and C54, entered as Z116 (Klein3Rows, 14), Z117
(QuotSplitRows.Part30, 7), Z118 (RigidRows, 2). N36257 (C41) was approved later (2026-12-04 20:34, after R137 SURVIVES) as Z119; before that a refuter checked its row
first.**

Cases that the modules newly imported into the library root (commit 29135ba4) settle in Lean and that are not
Solutions. Not in `solutions.md` or `instances.csv`: each needs the user's approval (CLAUDE.md, The user decides).
Root build `lake build --wfail SignedDifferenceSets` passed (12,261 jobs). Axioms: `scratch/baseline5/Axioms.lean`
states each case's plain key (`¬ HasSDS (ZMod m1 × … × ZMod mr) k λ`) as an `example` proved by the theorem and prints
its axioms: all 24 typecheck, each with only `propext, Classical.choice, Quot.sound` (`Axioms2.out`, 2026-12-04).
No `sorry`, `axiom` or `native_decide` in any committed module of the library.

24 cases in four groups, each the rule of an approved Solution (all none):

- 14 by the order-8 join on Z2³ (C90, as Z95), `Klein3Rows` Parts 05-10: N7338, N7339, N7388, N7389, N33765, N33766,
  N33768, N33800-N33803, N33857-N33859. N33765, N33766, N33768 are on the Theorem A list (`data/census/lists.tsv`,
  R120); N33766 and N33768 are two of the three cases C116 left to a pruning orbit search (`claims/C116.md`, Open).
- 7 by the mod-q split on a quotient with lattice closing (C55, as Z80, Z106), `QuotSplitRows.Part30`: N11613,
  N20748, N20749, N20786, N20787, N23766, N23767. N20786, N20787: R57's independent engine NONE in float only.
- 2 by a rigid image and its lift (C54, as Z60, Z105), `RigidRows` Part16, Part17: N35519, N64824. Johnson's own Lean
  proofs of both compile here (R131): if approved, they leave the census class 'formal proof elsewhere, compiled here'.
- 1 by line tomography on a quotient (C41, as Z44, Z90, Z109), `TomographyQuotRows.N36257`: N36257. No review of the
  row itself (the rule is R47's; its twin N36167 is R65's): a short refuter check first, if the user wants one.

First public record, for the credit line if approved: Johnson's dataset for 23 of the 24 (v1.0, 2026-11-25, for 22;
v1.1, 2026-11-29, for N11613): verdicts without proof for 20, a replay route for N33768, Lean for N35519 and N64824;
N36257 is open in every source we have (ours would be the first public record).

| ID | (v, k, λ) | Group | Verdict | Lean theorem (`SignedDifferenceSets.`) | Axioms | Rule and review |
|---|---|---|---|---|---|---|
| N7338 | (176, 44, 8) | ℤ2 × ℤ2 × ℤ2 × ℤ22 | none | `Klein3Rows.n7338_not_hasSDS` | standard | C90 (order-8 join on Z2³, as Z95); [R87](../../../reviews/R87.md): all listed among the rows dead in its independent box-free join |
| N7339 | (176, 44, 8) | ℤ2 × ℤ2 × ℤ44 | none | `Klein3Rows.n7339_not_hasSDS` | standard | C90 (order-8 join on Z2³, as Z95); [R87](../../../reviews/R87.md): all listed among the rows dead in its independent box-free join |
| N7388 | (176, 106, 6) | ℤ2 × ℤ2 × ℤ2 × ℤ22 | none | `Klein3Rows.n7388_not_hasSDS` | standard | C90 (order-8 join on Z2³, as Z95); [R87](../../../reviews/R87.md): all listed among the rows dead in its independent box-free join |
| N7389 | (176, 106, 6) | ℤ2 × ℤ2 × ℤ44 | none | `Klein3Rows.n7389_not_hasSDS` | standard | C90 (order-8 join on Z2³, as Z95); [R87](../../../reviews/R87.md): all listed among the rows dead in its independent box-free join |
| N33765 | (352, 40, 4) | ℤ2 × ℤ2 × ℤ2 × ℤ2 × ℤ22 | none | `Klein3Rows.n33765_not_hasSDS` | standard | C90 (order-8 join on Z2³, as Z95); [R87](../../../reviews/R87.md): all listed among the rows dead in its independent box-free join |
| N33766 | (352, 40, 4) | ℤ2 × ℤ2 × ℤ2 × ℤ44 | none | `Klein3Rows.n33766_not_hasSDS` | standard | C90 (order-8 join on Z2³, as Z95); [R87](../../../reviews/R87.md): all listed among the rows dead in its independent box-free join |
| N33768 | (352, 40, 4) | ℤ2 × ℤ4 × ℤ44 | none | `Klein3Rows.n33768_not_hasSDS` | standard | C90 (order-8 join on Z2³, as Z95); [R87](../../../reviews/R87.md): all listed among the rows dead in its independent box-free join |
| N33800 | (352, 108, 8) | ℤ2 × ℤ2 × ℤ2 × ℤ2 × ℤ22 | none | `Klein3Rows.n33800_not_hasSDS` | standard | C90 (order-8 join on Z2³, as Z95); [R87](../../../reviews/R87.md): all listed among the rows dead in its independent box-free join |
| N33801 | (352, 108, 8) | ℤ2 × ℤ2 × ℤ2 × ℤ44 | none | `Klein3Rows.n33801_not_hasSDS` | standard | C90 (order-8 join on Z2³, as Z95); [R87](../../../reviews/R87.md): all listed among the rows dead in its independent box-free join |
| N33802 | (352, 108, 8) | ℤ2 × ℤ2 × ℤ88 | none | `Klein3Rows.n33802_not_hasSDS` | standard | C90 (order-8 join on Z2³, as Z95); [R87](../../../reviews/R87.md): all listed among the rows dead in its independent box-free join |
| N33803 | (352, 108, 8) | ℤ2 × ℤ4 × ℤ44 | none | `Klein3Rows.n33803_not_hasSDS` | standard | C90 (order-8 join on Z2³, as Z95); [R87](../../../reviews/R87.md): all listed among the rows dead in its independent box-free join |
| N33857 | (352, 142, 42) | ℤ2 × ℤ2 × ℤ2 × ℤ44 | none | `Klein3Rows.n33857_not_hasSDS` | standard | C90 (order-8 join on Z2³, as Z95); [R87](../../../reviews/R87.md): all listed among the rows dead in its independent box-free join |
| N33858 | (352, 142, 42) | ℤ2 × ℤ2 × ℤ88 | none | `Klein3Rows.n33858_not_hasSDS` | standard | C90 (order-8 join on Z2³, as Z95); [R87](../../../reviews/R87.md): all listed among the rows dead in its independent box-free join |
| N33859 | (352, 142, 42) | ℤ2 × ℤ4 × ℤ44 | none | `Klein3Rows.n33859_not_hasSDS` | standard | C90 (order-8 join on Z2³, as Z95); [R87](../../../reviews/R87.md): all listed among the rows dead in its independent box-free join |
| N23766 | (297, 201, 38) | ℤ3 × ℤ99 | none | `QuotSplitRows.Part30.n23766_not_hasSDS` | standard | C55 (mod-q split on a quotient, lattice closing, as Z80, Z106); [R57](../../../reviews/R57.md): exact NONE by its independent engine |
| N23767 | (297, 201, 38) | ℤ297 | none | `QuotSplitRows.Part30.n23767_not_hasSDS` | standard | C55 (mod-q split on a quotient, lattice closing, as Z80, Z106); [R57](../../../reviews/R57.md): exact NONE by its independent engine |
| N11613 | (217, 144, 10) | ℤ217 | none | `QuotSplitRows.Part30.n11613_not_hasSDS` | standard | C55 (mod-q split on a quotient, lattice closing, as Z80, Z106); [R57](../../../reviews/R57.md): exact NONE by its independent engine |
| N20748 | (279, 238, 27) | ℤ3 × ℤ93 | none | `QuotSplitRows.Part30.n20748_not_hasSDS` | standard | C55 (mod-q split on a quotient, lattice closing, as Z80, Z106); [R57](../../../reviews/R57.md): exact NONE by its independent engine |
| N20749 | (279, 238, 27) | ℤ279 | none | `QuotSplitRows.Part30.n20749_not_hasSDS` | standard | C55 (mod-q split on a quotient, lattice closing, as Z80, Z106); [R57](../../../reviews/R57.md): exact NONE by its independent engine |
| N20786 | (279, 261, 50) | ℤ3 × ℤ93 | none | `QuotSplitRows.Part30.n20786_not_hasSDS` | standard | C55 (mod-q split on a quotient, lattice closing, as Z80, Z106); [R57](../../../reviews/R57.md): NONE in float only (its exact search cut at 3·10⁶ nodes) |
| N20787 | (279, 261, 50) | ℤ279 | none | `QuotSplitRows.Part30.n20787_not_hasSDS` | standard | C55 (mod-q split on a quotient, lattice closing, as Z80, Z106); [R57](../../../reviews/R57.md): NONE in float only (its exact search cut at 3·10⁶ nodes) |
| N35519 | (360, 303, 14) | ℤ360 | none | `RigidRows.n35519_not_hasSDS` | standard | C54 (rigid image and lift, as Z60, Z105); [R60](../../../reviews/R60.md): confirmed among the 17 rows resting on RL alone; Johnson's own Lean proof compiled here ([R131](../../../reviews/R131.md)) |
| N64824 | (480, 293, 4) | ℤ480 | none | `RigidRows.n64824_not_hasSDS` | standard | C54 (rigid image and lift, as Z60, Z105); [R60](../../../reviews/R60.md): also dies on Z6 → Z30 (r = 5); Johnson's own Lean proof compiled here ([R131](../../../reviews/R131.md)) |
| N36257 | (363, 333, 54) | ℤ11 × ℤ33 | none | `TomographyQuotRows.N36257.not_hasSDS` | standard | C41 (line tomography on a quotient, as Z44, Z90, Z109); the rule [R47](../../../reviews/R47.md); this row: no review ([R49](../../../reviews/R49.md) lists it unbuilt; its twin N36167 is [R65](../../../reviews/R65.md)) |
