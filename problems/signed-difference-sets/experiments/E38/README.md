# E38 Line tomography on the open Z_p² rows: certified line lists and the reduced closing search

**Tests.** For each of the 29 open rows SDS(p², k, λ, [p, p]) (p = 11: 5, 13: 5, 17: 2, 19: 17; WP2.3), the complete list
of centred line vectors (C40/C41's W) and the size of the closing search that Lean runs on it · **Uses.** C40, C41 (line
identity, centring, the list hypothesis), C10' (multiplier `t`, `fixed_lineQ`), C24 on `ZMod p` (QuotSplit: for a prime
q ∣ n, q ≠ p, per pair of character classes one side vanishes mod q), the diagonal automorphisms of Z_p² (new,
`TomographySym.lean`) · **Scope.** the 29 rows; validation rows below · **Decides.** per row: whether its lists are
certified (by orbSearch, or by the lattice split, both checked by the kernel in the row) and whether its closing
search is small enough for a kernel row now (built), next night (queued) or not yet (left). Computed; the rows that
build are in Lean.
**Command.** From the problem folder: `cargo build --release --bin x_tomogol --target-dir scratch/tomo-lists/target`
(in `solver/`); `python solver/tomolat.py lists <id>…` (lists, unreduced closing count), `python
experiments/E38/sym.py <cap> <id>…` → `out/m3.out` (cap 2e9 per pair), `out/m4.out` (cap 2e6), `python
experiments/E38/validate.py` → `out/validate.out`, `--verdicts` → `out/validate2.out`; rows `python solver/tomolat.py write <id>…` →
`lean/SignedDifferenceSets/TomographyLatRows/N<id>.lean`; builds `sh scratch/tomo-lists/lane.sh <id>…` ·
**Commit.** this folder; `solver/tomolat.py`, `solver/tomolat_write.py`, `solver/src/bin/x_tomogol.rs`;
`lean/SignedDifferenceSets/TomographyLattice.lean`, `TomographySym.lean`, `TomographyLatRows/` · **Date.** 2026-12-01.
**Inputs.** `instances.csv`; `scratch/tomo/vlat_<id>.txt` (exploration lists, comparison only).
**Validated.** Lists equal to the 12 existing Lean rows' `w` (N346, N348, N354; N3044, N3058, N3068, N3072, N3074,
N3104; N6724, N6742, N6744); lattice lists equal to the plain DFS (`tomoquot.in_search`) on N3, N49, N354 and to the
exploration's DFS-checked `vlat` lists on N3042, N3070, N3102, N6698, N6720, N6790 (and in size on N22484, N22514,
N35706, N35778: 256, 256, 512, 512); unreduced tomoGoL on N354 16,159 nodes = its built Lean row's count; with the
reduction the `exists` rows N49, N352, N35840 (p = 19, O12) are FOUND (not killed) and the settled rows N346, N348,
N354, N3044, N6724 killed. The Lean side rechecks everything in the kernel.
**Machine, Runtime.** Ryzen 7 3700X, one process each, below-normal priority, Python ≤ 0.3 GB, Rust ≤ 50 MB.
**Checked.** No Review.

**Outcome.** Every one of the 29 rows has its line list certified: orbSearch (18 multiplier rows) or the lattice split
(11 rows; 1,056 lattice nodes at p = 11, 2,912 at 13, 19,584 at 17, 48,640 at 19; N3078 20,224). The closing search
(`tomoGoL` below scaling representatives of lines 0, 1; nodes as the kernel counts them):

| Rows | List | Closing | State |
|---|---|---|---|
| N3066 | orbit, 134 | 27,369 | row generated; tries killed by the watchdog (> 4.5 GB, still growing), queued |
| N6692, N6718 | orbit, 910 / 6,693 | 60,802 / 60,775 | rows generated, queued |
| N3042, N3070, N3102 | lattice q = 23, 67, 89 | ~250,000 each | rows generated, queued |
| N35638, N35686, N35704, N35730, N35752, N35832 | orbit t = 7, 0.47M–7.5M | 1,070 each | rows generated, queued (orbSearch is the cost) |
| N35624, N35642, N35688, N35716, N35788 | orbit, 277–6.2M | ~420,000–451,000 | rows generated, next night |
| N6698, N6720, N6790 | lattice q = 53, 79, 131 | 6.35M–6.64M | not generated: too heavy for the kernel as is |
| N3078 | lattice q = 23 | 17,966,627 | not generated |
| N22484, N22514, N35706, N35778 | lattice | > 2·10⁶ in the first pair | not generated |
| N35618, N35724, N35796, N35800 | orbit | > 2·10⁶ in one pair | not generated (N35724, N35796 have integral leaves) |

So 17 rows have generated Lean rows (builds pending, `out/queue.tsv`); 12 need a stronger reduction (more of
GL(2, p), or `x_tomography`'s form search in Lean). No row was found alive: every
search that finished killed its row.
**Data.** `out/m3.out`, `out/m4.out`, `out/validate.out`, `out/validate2.out`, `out/queue.tsv` (build queue, RAM
estimates); rows in `lean/SignedDifferenceSets/TomographyLatRows/`.

## Limits

- **The generated rows are unverified.** No row has elaborated, let alone built. A skeleton check (every
  `decide +kernel` replaced by a scratch axiom, so no kernel work) of the first N3042 and N3066 rows found generator
  errors (tactic indentation in the membership proofs, no `maxHeartbeats` for the p = 19 literal lists, a `simp`
  that closed the `hR` range case). `solver/tomolat_write.py` was fixed and N3042, N3066 regenerated; the other 15
  rows still have the old text and must be regenerated. The skeleton check of the fixed N3042 then ran 3 h 10 min at
  5.8 GB without finishing (stopped at 21:25 by the coordinator; not a result): the cost is in elaboration, not in
  the kernel. Cause not identified; candidates: the `simp only [front/subN, List.mem_append] at hq` membership
  proofs unfolding large literal fronts, or `maxHeartbeats 0` letting a literal elaboration run unbounded. First step
  of the next quiet night: fix that, rerun the skeleton check on N3066 and N3042, then the builds (`out/queue.tsv`).
- Real-build evidence so far: N3066 tries (before the fix) reached 4.48 GB at 205 s, still growing, killed by the
  watchdog beside other lanes.

- Computed; a row counts once its module builds `--wfail` with standard axioms (none yet: see `out/queue.tsv`).
- The node counts of the closing search are the Rust mirror's; the kernel recounts nothing, it reruns the search.
