# WP2.3 tomography lists (agent, 2026-12-01 night)

## Reconcile
- instances.csv: 29 Z_p² rows open (p = 11: N3042 N3066 N3070 N3078 N3102; 13: N6692 N6698 N6718 N6720 N6790;
  17: N22484 N22514; 19: N35618 N35624 N35638 N35642 N35686 N35688 N35704 N35706 N35716 N35724 N35730 N35752
  N35778 N35788 N35796 N35800 N35832). The other 23 of the 52 are settled (N22657 among them).
  completeness-a's "10" lists only those named in C111 plus the KILL-sds rows: a sample, not the count. 29 holds.
- Routes: C10' multiplier t (orbSearch lists, existing Lean): N3066 (t=3, ord 5), N6692, N6718 (t=3, ord 3),
  15 p=19 rows (t=7 ord 3; N35642 t=4 ord 9). No multiplier, lattice (prime q | n, q ≡ 1 mod p; C24 mod q):
  N3042 N3070 N3078(q=23) N3102 N6698 N6720 N6790 N22484 N22514 N35706 N35778.
- 16:25 TomographyLattice.lean (lists_of_split: lattice branches with an accepting leaf, reflOK) built clean, 44 s, 2.57 GB.
- 16:20 `solver/tomolat.py` (lists: orbSearch mirror for multiplier rows; lattice split for the rest = QuotSplit's exact
  rational-LDL Fincke–Pohst on ZMod p, every branch rechecked with the final list) and the Rust mirror
  `solver/src/bin/x_tomogol.rs` of tomoGoL/leafQ. Validation: N354 lattice W = 8 (= its Lean row's inSearch W),
  tomoGoL 16,159 nodes (= the built row's count); N49 (exists) FOUND. N3042 |W| 32 (= vlat V0), lattice 1,056 nodes.
- Unreduced tomoGoL: N3042, N3070, N3102 16.06M nodes; N3066 109,507; N6692 964,913; N6718 963,041; N3078 > 3e8
  (|W| 64). Too heavy for the kernel: added the diagonal-automorphism reduction.
- 16:40 `TomographySym.lean` (not_hasSDS_sym: D ∘ (a,b)↦(αa,βb) moves lines 0, 1 to scaling-orbit representatives
  Rp, repOK; closes_sym: tomoGoL below every pair of Rp passing rows 0, 1, frontOK) built clean, 55 s, 2.60 GB.
  N3042 with Rp (4 reps): 251,316 nodes (= tomo2.py's torus-rep count), max pair subtree 16,052; N354 1,051.
- Reduced counts (sym, `m3.out`): N3066 27,369; N6692 60,802; N6718 60,775; N3042 251,316; N3070 250,022;
  N3102 250,311; N6698 6.35M; N6720 6.37M; N6790 6.64M; N3078 17.97M (|W| 64, max pair 288,892).
- Validation (`validate.py` → `validate.out`): lists equal to the 12 existing Lean rows' `w` (N346, N348, N354, the six
  p = 11 TomographyRows, N6724, N6742, N6744); lattice lists equal to the plain DFS on N3, N49, N354 and to the
  (DFS-checked) vlat lists on N3042, N3070, N3102, N6698, N6720, N6790; exists N49, N352: the reduced closing FINDS.
- Rows generated (`TomographyLatRows/`): N3066, N6692, N6718, N3042, N3070, N3102; per-depth hc/hR checks
  (`certOK_of_parts`, `certRows_of_parts`, added to TomographySym, rebuilt clean). N3066 build waiting for RAM
  (another agent's 4ndrxxs builds hold ~5–6 GB; 5.5–7.7 GB free).
- 16:35 axioms (AxCore.lean): lists_of_split, mconcl_of_branchOK, not_hasSDS_sym, closes_sym, certOK_of_parts, certRows_of_parts: [propext, Classical.choice, Quot.sound].
- 16:40–17:05 N3066 builds killed 5 times by lean-build's watchdog at 2.7–3.4 GB used (system free < 4 GB: the
  4ndrxxs lane's ~3 GB modules start beside mine; idle free RAM is only ~10 GB). Now `lane2.sh`: starts only with
  ≥ 11 GB free and no other lean.exe, retries up to 40 times; results in `build_lane.out`.
- Verdict validation (`validate2.out`): exists N49, N352, N35840 (p = 19, O12) FOUND under the reduction; none rows
  N346, N348, N354, N3044, N6724 killed (12, 144, 1,051, 44, 40 nodes).
- `tomolat.certs_fast`: the certificate with an incremental rank test (identical to tomorows.certs for p = 5, 7, 11);
  tomorows.certs(19) took > 30 min in pure Python.
- 17:35 p = 19 sizing with a 2e6 cap per pair (`m4.out`): N35618 CAP (|W| 64, |R| 12); N35624 451,331; N35638 1,070;
  N35642 419,805; N35686 1,070; N35688 450,745 (more coming). The orbSearch lists cost 0.16M–7.5M nodes (vnodes).
- The lane (`lane2.sh`) has not found a quiet machine since 17:05 (agentE's MaEPatternFull builds, 4ndrxxs).
- 17:40 more p = 19 sizing: N35704, N35730, N35752, N35832 1,070 nodes; N35716 451,481; N35788 450,537; N35724,
  N35796, N35800 CAP (> 2e6 in one pair; N35724 and N35796 have integral leaves, the exploration's KILL-sds rows).
  Rows generated: N35638, N35686, N35704, N35730, N35752 (≈ 440 KB each: the p = 19 certificate); generating
  N35832 and the ~450k-node rows N35642, N35624, N35688, N35716, N35788.
- 17:42 p = 17 lattice lists: N22484, N22514 |W| 256 (= vlat V0), 19,584 lattice nodes over 128 branches (cheap); reduced closing CAP (> 2e6 nodes in the first pair). N3078 (complete, 2e6 cap): 17,966,627. Lane restarted 17:41 with ≥ 9 GB free / declared 4 GB (the user's Minecraft holds ~3 GB).
- 17:46 p = 19 lattice lists: N35706, N35778 |W| 512 (= vlat V0), 48,640 lattice nodes (256 branches); closing CAP. Sizing done (m3.out, m4.out). Lane restarted with FREEMIN 8 GB.
- 17:57 N3066 try reached 4.48 GB at 205 s, still growing, killed (free < 4 GB; the user's Minecraft + other lanes leave
  ~8 GB). The rows are heavy (> 4.5 GB, likely ~8 GB like the p = 11 TomographyRows): lane stopped, all 17 queued for
  the next night (`queue.tsv`, copied to experiments/E38/out/). No build of mine is running.
- 18:05 skeleton checks (kernel checks → scratch axiom) of N3042, N3066, N35638 found generator errors (tactic
  indentation; p = 19 literals over the default heartbeats; `simp` closing the hR range case). Fixed in
  tomolat_write.py (maxHeartbeats 0, 2-space proof lines, `decide +kernel` for the length facts); N3042, N3066
  regenerated; the other 15 rows NOT regenerated yet.
- 18:15–21:25 the skeleton check of the fixed N3042 ran 3 h 10 min at 5.8 GB without finishing; stopped by the
  coordinator (starved the 4ndrxxs lane). Not a result. A second start at 21:26 was stopped by me at 21:28 on the
  coordinator's instruction; its slot file removed. Cost is elaboration (no kernel work in a skeleton); cause not
  identified. Rows UNVERIFIED. Nothing of mine runs now.
