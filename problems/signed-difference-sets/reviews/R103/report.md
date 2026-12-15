# Refuter report: Lean formalization of C18 and C30 (2026-11-27)

Target: the Lean statements of claims C18 and C30 in
`lean/SignedDifferenceSets/Rds.lean` (definitions `IsSubgroupSet`, `IsRDS`, coset counts, `card_sq`,
`affine_card`), `lean/SignedDifferenceSets/RdsSds.lean` (the theorems) and
`lean/SignedDifferenceSets/Tests/RdsSds.lean`, before C18 and C30 move to `verified`.
Attack: (1) is `IsRDS` the standard RDS; (2) does each theorem say what its claim says;
(3) independent recomputation of the tests and of more RDSs; (4) sorry / native_decide / axioms.
Scripts: `scratch/refuter/c18-c30/` (this folder).

## Summary

**Verdict: SURVIVES** (every theorem; per-theorem table at the end). `IsRDS` is Pott's relative
difference set (F1). Each of the ten theorems says what its claim says, with no vacuous or
strengthening hypothesis: the side conditions `2 ≤ n`, `0 < q` are exactly those the claims need, and
ℕ subtraction never truncates (F2). No `sorry` / `native_decide` / axiom; the modules are built,
current and warning-free; `#print axioms` gives only `propext, Classical.choice, Quot.sound` (F3).
Own code reproduces every test and finds no counterexample in 2,362 + 280 semiregular RDSs, 291 Bose
(q, n) pairs up to q = 128 and 132 exhaustively searched affine RDSs; the iff of C18 holds exactly
(F5, F6). Caveats: C18's sentence on Bose's construction (existence for every prime power n + 1) and its
n = 1 remark are not in the Lean, so C18's `verified` must name the conditional statement only (F4);
C30's "(n/2 − 1)²" must be read over ℚ (n ≡ 0 mod 4), as Lean does; the floor reading is false (F2).

## Findings

### F1. `IsRDS` is the standard relative difference set (no flaw)

`lean/SignedDifferenceSets/Rds.lean:28-29, 60-62`: `IsSubgroupSet N` is `0 ∈ N ∧ ∀ x y ∈ N, x − y ∈ N`
(for a finite set this is exactly a subgroup), and `IsRDS R N λ` says every `g ≠ 0` is `x − y`,
`(x, y) ∈ R × R`, in exactly `λ` ways if `g ∉ N` and in no way if `g ∈ N`. Pott, *Finite Geometry and
Character Theory* (1995), §1.1 (library text, lines 1050-1057): an (m, n, k, λ₁, λ₂) divisible
difference set in G of order mn relative to N of order n has λ₂ representations `d d'⁻¹` of each
element outside N and λ₁ of each non-identity element of N; λ₁ = 0 is a relative difference set.
`IsRDS` is that, written additively in an abelian group, with m, n, k left to card hypotheses
(`R.card`, `N.card`, `Fintype.card G`) in each theorem. Nothing is stronger than Pott's notion
(normality is automatic in an abelian group). Degenerate members (`R = ∅` or a singleton with
λ = 0; `N = G`) satisfy `IsRDS`, but every theorem fixes `|R|`, `|N|`, `|G|`, and the only place a
degenerate member could matter (q = 0 in C18's converse) is excluded by `hq : 0 < q`, see F3.
The derived facts the theorems use were read and match the textbook ones: `setCorr_le_one`
(R meets each coset of N at most once), `setCorr_semiregular` (`|R||N| = |G|` ⇒ R N = G),
`setCorr_affine` (R ∩ N = ∅, `|R||N| + |N| = |G|` ⇒ R N = G − N), `card_sq`
(k² = k + λ(|G| − n), the pair count) and `affine_card` (q > 0 ⇒ q = nλ + 1).

### F2. Each theorem against its claim (no flaw; three remarks)

Read literally, with `n = N.card`, `q = R.card` and `Fintype.card G` fixed by hypotheses
(`lean/SignedDifferenceSets/RdsSds.lean`):

| Theorem (line) | Hypotheses | Conclusion | Claim | Match |
| --- | --- | --- | --- | --- |
| `isSDS_rMinusN_semiregular` (79) | `IsRDS R N n`, `|R| = n²`, `|N| = n`, `|G| = n³`, `R ∩ N = {0}` | `IsSDS (n² + n − 2) (n − 2)` of `R − N` | C30(1) first | yes |
| `isSDS_gMinusRMinusN_semiregular` (100) | same | `IsSDS (n³ + 2 − n² − n) (n³ − 2n² − n + 2)` of `G − R − N` | C30(1) second | yes |
| `isSDS_rMinusN_affine` (159) | `IsRDS R N λ`, `|R| = q`, `|N| = n`, `|G| = n(q + 1)`, `R ∩ N = ∅`, `λ = n + 2` | `IsSDS (q + n) n` of `R − N` | C18 "if" | yes (also n = 1) |
| `exists_isSDS_rMinusN_affine_iff` (168) | affine as above, `2 ≤ n`, `0 < q` | `(∃ μ, IsSDS (q + n) μ (R − N)) ↔ λ = n + 2` | C18 iff | yes |
| `exists_isSDS_rMinusN_affine_iff_sq` (186) | same | `… ↔ q = (n + 1)²` | C18 iff, q-form | yes |
| `isSDS_rMinusN_affine_sq` (201) | `|R| = (n+1)²`, `|G| = n((n+1)² + 1)`, `2 ≤ n` | `IsSDS ((n+1)² + n) n` | C18 parameters | yes |
| `isSDS_gMinusTwoRMinusN` (210) | affine, `n = 4(λ + 1)` | `IsSDS (nq) (q(n − 4))` of `G − 2R − N` | C30(2)(a), λ-form | yes |
| `isSDS_gMinusTwoRMinusN_sq` (232) | affine, `0 < q`, `4q = (n − 2)²` in ℤ | same | C30(2)(a) | yes |
| `isSDS_gMinusRMinusTwoN` (247) | affine, `λ + 4 = 4n` | `IsSDS (n(q+1) − q) (n(q+1) − 2q)` of `G − R − 2N` | C30(2)(b), λ-form | yes |
| `isSDS_gMinusRMinusTwoN_sq` (273) | affine, `q = (2n − 1)²` in ℤ | same | C30(2)(b) | yes |

Checks behind "yes":

- The four signed sets (lines 30-43) are the claimed group-ring combinations: `rMinusN_coe`,
  `gMinusRMinusN_coe`, `gMinusTwoRMinusN_coe`, `gMinusRMinusTwoN_coe` (lines 46-69) prove each
  equals `a + b·[x ∈ R] + c·[x ∈ N]` with the claim's (a, b, c), under `Disjoint R N` where the claim
  has R ∩ N = ∅. Values in {0, ±1} are automatic (`SignType`).
- ℕ subtraction in the `k` arguments never truncates: `N` contains 0, so n ≥ 1 is forced
  (`one_le_card`), and then n² + n ≥ 2, n³ + 2 ≥ n² + n (n³ − n² − n + 2 ≥ 1 for n ≥ 1) and
  n(q + 1) ≥ q. All λ values are in ℤ. So the `k`s equal the claim's integers for every admissible n;
  the "n ≥ 1 workaround" of C30(1) is not a restriction (n = 0 cannot occur).
- `0 < q` in the C18 iff is needed and is implied by the claim: at q = 0, `R = ∅`, `N = G`, and
  `IsRDS ∅ G λ` holds for every λ while `R − N = −G` is the trivial SDS (n, n, n); the iff would be
  false for λ ≠ n + 2. The claim's λ = (q − 1)/n excludes q = 0. Likewise `2 ≤ n` is needed: at
  n = 1, `R = G ∖ {0}` and `R − N` is always the (v, v, v − 4) set (claim's own exception; checked in F5).
- `0 < q` in `isSDS_gMinusTwoRMinusN_sq` only drops n = 2, q = 0, which the claim's integrality of
  (q − 1)/n excludes; and there the conclusion holds trivially (D ≡ 0).
- `4q = (n − 2)²` over ℤ is the claim's `q = (n/2 − 1)²` read over ℚ. That is the right reading:
  with floor division `n/2` the claim is false, e.g. n = 5, q = 1 (⌊5/2⌋ − 1 = 1), the affine
  (2, 5, 1, 0) RDS `R = {1}`, `N = ⟨2⟩` in C₁₀: `G − 2R − N` is no SDS (F5). The claim and P2 should
  say n ≡ 0 (mod 4) (forced: n | q − 1 = n(n − 4)/4 iff 4 | n), to rule that reading out.

Remarks (not flaws):

- (R1) The C18 iff fixes k = q + n inside the existential. Since `IsSDS k` includes
  "exactly k marked elements" and `R − N` marks R ∪ N (disjoint, q + n elements), this is equivalent
  to "R − N is an SDS for some (k, μ)", but that one-line bridge is not stated in Lean.
- (R2) `isSDS_rMinusN_affine_sq` assumes `2 ≤ n` though it holds for n = 1 (q = 4, the (5, 5, 1) set);
  harmless, the claim scopes itself to n ≥ 2.
- (R3) C30(2) is stated and formalized as "if" only. Its converse (for n ≥ 2 the combination is an SDS
  only at the stated q) also holds numerically (F5) but is not claimed or proved.

### F3. Lean hygiene and axioms (no flaw)

- `grep` for `sorry`, `admit`, `native_decide`, `axiom`, `set_option`, `unsafe`, `implemented_by`,
  `extern`, `opaque` in `Rds.lean`, `RdsSds.lean`, `Tests/RdsSds.lean` (and `Pds.lean`, whose
  `card_pairs_sub_eq` `Rds.lean:205` uses): no hit. The tests use only `decide` / `decide +kernel`.
- The root `lean/SignedDifferenceSets.lean` (uncommitted change, lines 281-283) imports all three
  modules, so the default `lake build` checks them.
- `lake build SignedDifferenceSets.Rds SignedDifferenceSets.RdsSds SignedDifferenceSets.Tests.RdsSds
  --no-build --wfail` (from the worktree root, no rebuild allowed): "All targets up-to-date", exit 0,
  so the built oleans match the current sources and their replayed logs carry no warning.
- Own file `scratch/refuter/c18-c30/MyAxioms.lean` (`lake env lean`, output `MyAxioms.out`): every one
  of the ten theorems depends only on `[propext, Classical.choice, Quot.sound]`, agreeing with the
  agent's `scratch/lean-c18-c30/Axioms.out`; `#check` prints the statements exactly as tabulated in F2;
  `#print IsRDS` is the definition in F1. The same file also checks, by `decide +kernel`, Pott's
  Example 1.1.10(2) translated to miss N (`{2, 3, 5}` in ℤ/8, N = {0, 4}, a (4, 2, 3, 1) RDS), that it
  is no RDS relative to {0, 2, 4, 6}, that `exists_isSDS_rMinusN_affine_iff` turns it into
  `¬ ∃ μ, IsSDS 5 μ (R − N)` (q = 3 ≠ 9), and directly that `R − N` is no SDS for any μ ∈ [−5, 5].

### F4. Scope: two sentences of C18 are not covered by the Lean (status wording, not an error)

The Lean theorems are conditional ("given an affine RDS R missing N, …"). `claims/C18.md` also asserts:

1. "Bose's affine RDS {x ∈ GF(q²)* : Tr(x) = 1}, projected, gives one in the cyclic group of order
   n(q + 1) for every prime power n + 1" — an existence statement resting on Bose's theorem (Pott 1995,
   Thm 2.2.12, Bose 1942 / Elliott–Butson) and on projection. Nothing in `Rds.lean` / `RdsSds.lean`
   constructs an RDS or an SDS family; only the four test sets are Lean-checked.
2. "n = 1 always gives the trivial (v, v, v − 4) set" — not stated in Lean (the iff assumes `2 ≤ n`).

Both are true as far as I can check (F5: the Bose construction for every prime power q ≤ 128 and
every n | q − 1, including all n = 1 cases), but if C18 moves to `verified`, the status should name
what Lean checks: the conditional statement (identity of `R − N`'s autocorrelation, the iff for
n ≥ 2, the parameters). The Bose existence sentence stays literature-backed (`proved`), or is split
off into its own claim. C30's statement is purely conditional and is fully covered.

## Literature

- Opened: Pott, *Finite Geometry and Character Theory*, LNM 1601 (1995), project library text
  `problems/signed-difference-sets/scratch/library/text/books/Pott_1995_Finite_Geometry_and_Character_Theory.txt`
  (main folder): §1.1 definition of divisible / relative difference sets (lines 1050-1057), Example
  1.1.10 (used as validation input), Theorem 2.2.12 (Bose; Elliott–Butson: the classical affine RDS
  `{α^i : Tr(α^i) = 1}`, parameters (q + 1, q − 1, q, 1) at d = 2; lines 2868-2884).
- Opened: He–Wu, "Nonexistence results and constructions for signed difference sets",
  arXiv:2608.22936 (v2, 2026-09-20), abstract and HTML text: Theorem 5.6 is a (125, 28, 3)-SDS
  `D = P − N` in C₅³ with `N = {0} × F₅*`, `P = {(x, y) : ρ(x) = σ(y)}`; with `R = P ∪ {0}` and
  `N' = {0} × F₅` this is C30(1)'s `R − N'` at n = 5 (the claim already credits He–Wu Thm 5.6). The
  paper has no RDS-to-SDS theorem; "relative difference set" does not occur in it.
- Searches (2026-11-27) for a published R − N / G − R − N / G − 2R − N / G − R − 2N construction of
  SDSs or ternary sequences from relative difference sets (web search: "signed difference set from
  relative difference set R − N ternary sequence affine", "Arasu Dillon perfect ternary arrays
  relative difference set forbidden subgroup"): nothing found beyond the above; the Arasu–Dillon–Player
  perfect-ternary-array work (λ = 0 only) was not found in full and not opened.

### F5. Independent recomputation (no counterexample)

Own Python, sharing no code with the agent's `scratch/lean-c18-c30/find_rds.py`
(`scratch/refuter/c18-c30/grp.py`, `bose.py`, `check_tests.py`, `search.py`; outputs `*.out`).
The RDS test is the textbook definition (count of `x − y` per `g ≠ 0`); the SDS test computes
`Σₓ D(x) D(x + g)` directly (small groups) or by an n-dimensional FFT with exact-integer rounding
asserted. Validation first: Pott's Examples 1.1.10(2), (3) are accepted, the same sets relative to the
wrong subgroup and a perturbed set are rejected; the (7, 3, 1) difference set is accepted as an SDS
(3, 1) and rejected once one sign is flipped, by both correlation routines; subgroup enumeration
reproduces known counts (7 subgroups of order 2 in C₂³, 13 of order 3 in C₃³, 651 of order 4 in C₂⁶,
15 of order 8 in C₂⁴, 7 of order 4 in C₄²).

Results (every combination compared with the prediction of C18 / C30, including "is no SDS"):

- **Tests' sets** (`Tests/RdsSds.lean`): `{(x, y, xy)}` in F₂³, F₃³ are semiregular RDSs; `R − N` is
  (8, 4, 0), (27, 10, 1), `G − R − N` (8, 4, 0), (27, 17, 8). The C₂₀ set is a (10, 2, 9, 4) RDS:
  `R − N` and `G − R − 2N` are (20, 11, 2), `G − 2R − N` no SDS. The C₈₀ set is (10, 8, 9, 1):
  `G − 2R − N` is (80, 72, 36), the others no SDS. The C₄₀ set is (10, 4, 9, 2): no combination is
  an SDS. The perturbed C₂₀ set is no RDS. All as the Lean tests state. Also n = 5: `{(x, y, xy)}`
  in F₅³ gives (125, 28, 3) and (125, 97, 72) as C30(1) predicts.
- **Semiregular, exhaustive** in every abelian group of order 8 and 27 and every subgroup of order
  n = 2, 3: 2,362 RDSs with R ∩ N = {0} (same count as R38); both C30(1) combinations have exactly the
  predicted parameters for all of them.
- **Affine, Bose** (Pott Thm 2.2.12 projected to C_{n(q+1)}, translated to miss N): every prime power
  q ≤ 128 and every n | q − 1, 291 (q, n) pairs, 0 mismatches. For n ≥ 2, `R − N` is an SDS exactly at
  q = (n + 1)²: (20, 11, 2), (51, 19, 3), (104, 29, 4), (300, 55, 6), (455, 71, 7), (656, 89, 8),
  (1220, 131, 10); `G − 2R − N` exactly at 4q = (n − 2)²: (80, 72, 36), (312, 300, 200),
  (800, 784, 588), (1640, 1620, 1296), (2928, 2904, 2420); `G − R − 2N` exactly at q = (2n − 1)²:
  (20, 11, 2), (78, 53, 28), (200, 151, 102), (410, 329, 248), (732, 611, 490). So C18's "only if"
  and the (unclaimed) converse of C30(2) hold on this range. For n = 1, `R − N` is always the
  (v, v, v − 4) set, as C18 says, which is why the iff needs n ≥ 2.
- **Affine, exhaustive over all groups and subgroups** (every R missing N and meeting each other coset
  once; such is every affine RDS missing N, by `setCorr_affine`): orders 12 (q, n) = (5, 2); 16 (7, 2);
  20 (9, 2); 24 (11, 2), (5, 4), (7, 3); 40 (9, 4); 80 (9, 8), every abelian group of each order:
  132 RDSs, all in the cyclic group (none in a non-cyclic one), all combinations as predicted.
- **Degenerate inputs**: q = 0 (`R = ∅`, `N = G = C₃`) satisfies `IsRDS` with λ = 7 and `R − N` is the
  SDS (3, 3, 3), so C18's iff indeed needs `0 < q` (F2). n = 5, q = 1, `R = {1}`, `N = ⟨2⟩` ≤ C₁₀ is an
  RDS with λ = 0 and `G − 2R − N` is no SDS: the floor-division reading of "(n/2 − 1)²" is false (F2).

### F6. Semiregular n = 4, a sample in groups of order 64 (no counterexample)

`search.py semi64` (output `search_semi64.out`): in each of the 11 abelian groups of order 64, up to
6 subgroups N of order 4 (random sample), up to 10 RDSs per (G, N), 20 s per (G, N). It found 280
semiregular (16, 4, 16, 4) RDSs with R ∩ N = {0}, in C₄³, C₂²×C₄², C₂⁴×C₄, C₂⁶ and C₂³×C₈; for every
one, `R − N` is (64, 18, 2) and `G − R − N` is (64, 46, 30), as C30(1) predicts. The other searches
timed out without a hit (not exhaustive, so no non-existence claim).

## Verdicts per theorem (`lean/SignedDifferenceSets/RdsSds.lean`)

| Theorem | Claim | Verdict |
| --- | --- | --- |
| `isSDS_rMinusN_semiregular` | C30(1), R − N | SURVIVES |
| `isSDS_gMinusRMinusN_semiregular` | C30(1), G − R − N | SURVIVES |
| `isSDS_rMinusN_affine` | C18, "if" | SURVIVES |
| `exists_isSDS_rMinusN_affine_iff` | C18, iff (λ-form) | SURVIVES |
| `exists_isSDS_rMinusN_affine_iff_sq` | C18, iff (q-form) | SURVIVES |
| `isSDS_rMinusN_affine_sq` | C18, parameters | SURVIVES |
| `isSDS_gMinusTwoRMinusN` | C30(2)(a), λ-form | SURVIVES |
| `isSDS_gMinusTwoRMinusN_sq` | C30(2)(a) | SURVIVES |
| `isSDS_gMinusRMinusTwoN` | C30(2)(b), λ-form | SURVIVES |
| `isSDS_gMinusRMinusTwoN_sq` | C30(2)(b) | SURVIVES |
| `IsRDS`, `IsSubgroupSet` (`Rds.lean`) | definition | SURVIVES (standard, Pott §1.1) |

Claims: **C30** SURVIVES, fully covered by the Lean. **C18** SURVIVES for its conditional statement;
its Bose existence sentence and its n = 1 remark are not Lean-checked (F4), so `verified` should be
worded to cover only the conditional statement.

**Overall verdict: SURVIVES.**
