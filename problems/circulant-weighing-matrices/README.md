# Circulant weighing matrices

Which circulant matrices with entries 0, ±1 have mutually orthogonal rows of equal weight? Settling the open
entries of Gordon's database of circulant weighing matrices.
**Status:** 2,622 open entries; none settled here yet.

## Solutions
None yet.

## Problem
A circulant weighing matrix CW(n, k) is an n × n matrix W with entries 0, ±1 in which every row is the row above
shifted one place to the right (cyclically), and W Wᵀ = k I: every row has exactly k nonzero entries and any two
different rows are orthogonal. Everything is decided by the first row w: a sequence of length n with k nonzero
entries whose periodic autocorrelation Σₓ w(x) w(x + g) is 0 for every shift g ≠ 0. In group-ring terms it is a
signed difference set (n, k, 0) in the cyclic group ℤₙ (see [signed-difference-sets](../signed-difference-sets/README.md)).
k must be a square, k = s². Every entry of Gordon's database is an Instance in [instances.csv](instances.csv), keyed
as there, `CW(n,s)` with s = √k (so `CW(195,10)` is weight 100).
**Goal:** for each open Instance, a circulant weighing matrix CW(n, k) (Lean checks its first row) or a Lean proof that
none exists; the Lean statement is stated next and needs the user's approval.

## Literature
- Gordon, La Jolla Circulant Weighing Matrices Repository,
  [dmgordo/circulant-weighing-matrices](https://github.com/dmgordo/circulant-weighing-matrices) (`cwm.json`,
  CC-BY-4.0; our use: [NOTICE.md](NOTICE.md)): every CW(n, k) with 4 ≤ n ≤ 1,000 and 4 ≤ k ≤ 361, status All, Yes, No
  or Open, with the source of each result. Imported 2026-11-23 at a0b0e52 (2026-11-12): 15,538 entries, 792 exist
  (All 521, Yes 271), 12,124 No, 2,622 Open.
- Strassler's table (n ≤ 200, k ≤ 100), updated by Tan 2016 ([arXiv:1610.01914](https://arxiv.org/abs/1610.01914),
  34 open); Arasu, Gordon, Zhang 2021 ([arXiv:1908.08447](https://arxiv.org/abs/1908.08447)) rule out 12; Tan 2026
  ([arXiv:2608.18468](https://arxiv.org/abs/2608.18468)) rules out 8; Gordon 2026 (paper in preparation) rules out
  CW(112, 36), CW(117, 36), CW(195, 36), CW(156, 81). In the database at a0b0e52, 14 entries of this range stay Open:
  k = 36: n = 112, 180; k = 64: 182; k = 81: 132, 156, 195, 198; k = 100: 112, 120, 155, 156, 165, 182, 195.
- CW(195, 100): proved not to exist in the signed-difference-sets problem (claim C31, review R37, Lean
  `cw195_100_not_hasSDS`); Gordon (email, 2026-11-19) knows of no earlier proof.
- Searched 2026-11-23 (arXiv, the repository and its commits, the AI-contribution lists in problems.md): Gordon and
  Tan are the only recent workers on the open entries; no AI-assisted claims.

## Working on it
State: [state.md](state.md) (the current work; it may hold unchecked proposals).
Kind: find, many Instances, both goals open. Modules: find.
Estimate: as for signed difference sets, whose rules and Lean library apply directly (a CW is an SDS with λ = 0 in a
cyclic group): a found matrix is an n-entry sign vector Lean checks by `decide`; non-existence needs character and
quotient arguments proved in Lean. Until the shared Lean library exists, this problem imports
`SignedDifferenceSets` for those arguments.
