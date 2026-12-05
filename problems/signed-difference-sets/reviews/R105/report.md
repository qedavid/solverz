# Refuter report: C104, C105, C106, C107 (IndexQ, IndexQSign, IndexQSplit, OneZero)

Date: 2026-11-28. Target: claims C104–C107, their Lean soundness theorems and the 90 row theorems they settle.
Scripts: `problems/signed-difference-sets/scratch/refuter/c104-107/`.

## Findings

### F1. All 207 row theorems state exactly their database case (no finding)

`scratch/refuter/c104-107/rows.py` parses every `theorem nXXXX_not_hasSDS : ¬ HasSDS (ZMod m₁ × …) k λ` in
`lean/SignedDifferenceSets/IndexQRows/` (125), `IndexQSignRows/` (71) and `OneZeroRows/` (11) and compares it with the
`instances.csv` row `NXXXX`: v = ∏ mᵢ, k, λ equal, the group isomorphic to the key's group (same multiset of prime-power cyclic
factors). All 207 match; no theorem is stated twice; none is on an `exists` row (61 + 48 + 8 are on `none` rows, 64 + 23 + 3 on
`open` rows). The open rows are exactly the claims' lists: C104 62 (IndexQRows Part01, Part03–Part10), C106 2 (Part02: N4531, N4535),
C105 23, C107 3, total 90; nothing listed that Lean lacks, nothing in Lean the lists omit.

### F2. Independent mirrors kill no existing case and no known set breaks a bound (no finding)

`scratch/refuter/c104-107/crit.py` re-implements the criteria from the plain statements (not from `solver/`): C9's multipliers as
all t mod exp(G), prime to v, lying in ⟨q⟩ mod exp(G) for every prime q | n; the free count at every shift p ≠ 0; C104
(4·min free < 2n), C105 (min free + 3(k − s) < 2n, s = √(k + λ(v − 1))), C107 ((v, v − 1, λ), n ≡ 1 mod 4, s > 0, no m with m² = n,
m | s). Positive control (`control.py`): it kills all 205 non-split row theorems' rows (123 C104, 71 C105, 11 C107). On the 646
`exists` rows it kills none (C9 applies on 119 of them, the one-zero rule on 54). `objects_test.py` on all 524 objects in
`objects/`: all are SDS; on the 56 where C9 applies (gcd(v, n) = 1, n > 0) a translate fixed by every C9 multiplier exists (C9
holds), and the C104 and C105 bounds hold at every shift; the one-zero rule holds on the 2 objects it applies to.

### F3. Build and axiom evidence holds for all 90 open rows; the known gaps do not touch them (minor)

- Oleans of every module (`IndexQ`, `IndexQSign`, `IndexQSplit`, `OneZero`, `IndexQRows/Part01`–`Part10`,
  `IndexQSignRows/Part01`–`Part06`, `OneZeroRows/Part01`–`Part02`) date 2026-11-20 18:15–19:53, after their sources' last
  change (18:04–18:58); the 2026-11-28 `lake build --wfail` runs (`scratch/unbuilt/built-list.txt.out`, via
  `scratch/lean-build.ps1`, which passes `--wfail`) replay them in ~9 s, and the cached logs in `.lake/build/lib/lean/.../*.trace`
  hold no message but the LEAN_PATH trace (no warning, no `sorry`). No source contains `sorry`, `native_decide`, `axiom`, `admit`,
  `implemented_by`, `extern` or `unsafe` (`axnames.py`).
- `scratch/unbuilt/AxBuilt.lean` uses `collectAxioms`, which returns the empty set for a name that does not exist, so a
  misspelled name passes silently. `axnames.py` resolves all 219 names against the sources: 218 exist; the one that does not is
  `SignedDifferenceSets.OneZero._root_.SignedDifferenceSets.IsSDS.sum_eq_zero_or` (the real constant is
  `SignedDifferenceSets.IsSDS.sum_eq_zero_or`). It is in the dependency closure of the checked `OneZeroRows` Part01 rows, so its
  axioms are covered transitively.
- 20 of the 207 row theorems are not in the axiom check: `IndexQRows/Part08` (15: N43580 … N46358) and `OneZeroRows/Part02`
  (5: N12763, N12764, N19585, N24529, N29061). All 20 are `none` rows already settled by other claims; none of the 90 open rows
  depends on them. All 90 open-row theorems are in the list and print only `propext`, `Classical.choice`, `Quot.sound`
  (`AxBuilt.out`: "219 theorems, 0 with other axioms").
- `IndexQ.lean` is committed (39c5a83) and in the root's closure (`SignedDifferenceSets.lean` line 909 imports `FixedSubgroup`,
  which imports `IndexQ`), as C104's status says; the row modules and the other three modules are untracked and not in the root,
  so `lake build` of the root checks none of the 90 rows yet. C104's status "verified" applies to the lemma, not to its 62 rows
  (the claim says so).

### F4. The four soundness theorems say what the claims say; the mathematics re-derived (no finding)

- C104 `IndexQ.not_hasSDS_of_forcedRow` (`lean/SignedDifferenceSets/IndexQ.lean` l. 176): from `ForcedRow ms k λ ts p`
  (all factors positive, `C9List`, 0 < p < v, 4·`forcedCountRow` < 2n) to `¬ HasSDS (Grp ms) k λ` for any `Fintype` instance.
  `C9List` asks n > 0, gcd(v, n) = 1, and each t prime to v with, for each prime q | n (trial division over q ≤ n), one f < v with
  t ≡ q^f modulo every factor; that is exactly the hypothesis of C9 `IsSDS.exists_translate_fixed'` (`MultiplierWitt.lean` l. 538:
  t • x = q^f • x for all x), which gives one translate fixed by all t at once. No vacuous premise: N6011's certificate passes and
  the Singer (91, 10, 1) row is refused (`Tests/IndexQ.lean`). On paper: Σₓ(D x − D(x + p))² = k + k − 2λ = 2n (autocorrelation k
  at 0, λ at p ≠ 0); a term is ≤ 4, and 0 when t x = x + p (D(x + p) = D(t x) = D x). Correct.
- C105 `not_hasSDS_of_forcedSignRow` (`IndexQSign.lean` l. 79): adds s ∈ ℕ with s·s = k + λ(v − 1) and
  `forcedCountRow` + 3(k − s) < 2n. (a − b)² ≤ 1 + 3[a = −1] + 3[b = −1] holds in all nine cases (equality at (−1, 1), (1, −1)
  only via 4 = 1 + 3); forced terms are 0 ≤ the right side; summing gives #free + 6M and 2M = k − Σ D. The proof splits on
  Σ D = ±s (from (Σ D)² = s², C1) and negates D in the second case (negation keeps the SDS and the fixedness). Correct.
- C106 (`IndexQSplit.lean`): Σ w(x)w(x + g) = 2A(g) − 2A(g + p) = 2n([g = 0] − [g = p]) for 2p = 0; off ψ(H) ∪ (ψ(H) + p) w = 0,
  and on ψ(H) + p, w(x + p) = −w(x), so the sum doubles the sum over H; ψ(h) ≠ p kills the second term. `false_of_splitCheck`
  (l. 478) asks |W| ≤ c, W(t z) = W(z), t trivial on K and autocorrelation n[h = 0]: what the claim says. The Z₁₄₀ instance
  (`IndexQRows/Part02.lean`): 71 = 11³ mod 140, so 71 is a C9 multiplier; 70x ≡ 70 (mod 140) for odd x; ψ(b, a) = 20b + 28a is
  an injective map onto 4Z₁₄₀ (orders 7 and 5), 4Z₁₄₀ + 70 = 4Z₁₄₀ + 2, so the evens are ψ(H) ∪ (ψ(H) + 70); 11·70 ≡ 70,
  11·28 ≡ 28 (mod 140). `not_hasSDS_z140` asks `C9List [140] k λ [11, 71]` and k − λ = 121; N4531 (140, 127, 6) and N4535
  (140, 131, 10) both have n = 121, gcd(140, 121) = 1. Correct.
- C107 `IsSDS.sum_eq_zero_or` (`OneZero.lean` l. 242): IsSDS (|G| − 1) λ D (ℕ subtraction harmless, |G| ≥ 1), n > 0,
  n % 4 = 1 ⇒ Σ D = 0 ∨ ∃ m : ℤ, m·m = n ∧ m | Σ D. Re-derived: with D(0) = 0, D = G − 1 − 2N in Z[G]; the coefficient of
  DD⁽⁻¹⁾ at g ≠ 0 gives 4c(g) + 2[g ∈ N] + 2[−g ∈ N] = v + λ − 2s ≡ 1 − n (mod 4) (using 4|N| = 2(v − 1 − s)), so
  n ≡ 1 (mod 4) forces N = −N; then A = conv(D) is symmetric, A² = nI + λJ, AJ = sJ, tr A = 0, eigenvalue s on 1 and ±√n with
  multiplicities a, b on 1⊥, so s + √n(a − b) = 0. `OneZeroRow` checks n > 0, n ≡ 1 (mod 4), s > 0, s² = n + λv
  (= k + λ(v − 1) at k = v − 1) and no m ≤ s with m² = n, m | s; m = 0 cannot slip through since n > 0. Hand check of the three
  open rows: N15206 n = 193 (not a square), s = 110; N15360, N15361 n = 169 = 13², s = 135, 13 ∤ 135. Correct.

### F5. Independent searches: no split W on Z₇ × Z₅; the BvLS set meets C107's s ≠ 0 branch (no finding)

- `scratch/refuter/c104-107/split140.py` searches C106's object directly by characters, not by `splitCheck`'s blocks: W on
  Z₇ × Z₅ with |W| ≤ 2 and W(4b, a) = W(b, a) (11 ≡ 4 mod 7, ≡ 1 mod 5) is three columns w₀, w₁, w₂ ∈ [−2, 2]⁵ on the ×4-orbits
  {0}, {1, 2, 4}, {3, 5, 6}; Ŵ(j, l) = ŵ₀(l) + η₁(j)ŵ₁(l) + η₂(j)ŵ₂(l) with the Gaussian periods ηᵢ, and the condition is
  |Ŵ|² = n at all 35 characters. It first lists the contractions R on Z₇ (|R| ≤ 10) and then every column triple with those sums.
  Controls: n = 1, c = 1 finds the 10 planted ±δ₍₀,ₐ₎; n = 4, c = 2 finds 30. For n = 121, c = 2: 4 contractions
  (±(1, −6, 2), ±(1, 2, −6); R = 11δ is out since |R| ≤ 10) and 0 W. Agrees with `noSplit140` and with R67's q2check.
- `bvls.py` builds the (243, 22, 1, 2) PDS from the ternary Golay code's dual (11 projective points, times ±1) and the SDS
  D = P − N: it is a (243, 242, 161) SDS with s = −198, n = 81 = 9², 9 | 198, so the rule's second branch is met by a real set
  (the objects in `objects/` reach only the s = 0 branch: O4 (5, 4, −1), O5 (9, 8, −1)). `Tests/OneZero.lean`, which the claim
  cites for this, is newer (2026-11-20 19:22) than its olean (18:39): as it stands it is unbuilt, so that cited test is not
  currently checked (the claim writer's known gap).

### F6. C107's credit names weaker or unopened sources; the opened literature already holds its statement and its three rows (credit, moderate)

- Delsarte–Goethals–Seidel 1971 (L362, `scratch/library/text/papers/L362.txt`, opened), Theorem 2.1: a zero-diagonal ±1 matrix M
  with MMᵀ = mI + (v − 1 − m)J, m ≠ v − 1, is equivalent to a normal B with Bj = bj, b² = (v − 1)(v − m) and
  Bᵀ = (−1)^((m−1)/2) B. For C107's convolution matrix (m = n, b = s, row sums already equal) this is the symmetry step for
  n ≡ 1 (mod 4). §2 remark (ii) then says that when b² > 0 (s ≠ 0) "m has to be the square of an integer" (citing Bridges–Ryser).
  So C107's conclusion (s = 0 or n square), minus the divisibility m | s, is stated in DGS for all such matrices, not only for
  group-developed ones. The credit cites DGS only for "the symmetric normal form".
- Arasu–Jungnickel–Ma–Pott 1994 (L128), as quoted in He–Chen–Ge 2024 (L2, Lemma 3.2, opened): a nontrivial regular abelian PDS
  with λ − μ = −1 is Paley or (243, 22, 1, 2) or (243, 220, 199, 200). With C107's own first step (N = −N, so N is such a PDS)
  this gives more than C107: an abelian SDS (v, v − 1, λ) with n ≡ 1 (mod 4) has λ = −1 or (v, λ) = (243, 161), up to the trivial
  N = ∅. It excludes all three of C107's open rows: N15206 (243, 242, 49) has λ ≠ 161, and N15360, N15361 have v = 244, which is
  neither a Paley order nor 243. R69 noted that AJMP was not *needed*. The credit line leaves it out, and it should be named as the
  known result that settles these rows.
- Ma 1984 (L131): no text in the library, so not opened; the claim leans on it for "s = 0 or √n | s".
  Hollon–Rangaswamy–Setlur 2019 (L3373) is paywalled and was not opened. Its content (a PDS with μ − λ = 1 gives an SDS
  (v, v − 1, ·) with one zero) is confirmed by Hollon's thesis (L2609, Theorem 3.4), which says the article "represent[s] this
  chapter"; the article's theorem number "Thm 4" is unconfirmed. He–Chen–Ge Lemma 3.1 (L2) is as cited (PDS λ − μ = −1 ⇒ SDS
  (v, v − 1, v − 4k + 4μ − 2)). It uses P = D′ as the PDS, and the claim says N; both work, since the complement of a regular PDS
  with λ − μ = −1 again has λ − μ = −1.
- Suggested credit: "the symmetric form and n = m² for s ≠ 0: DGS 1971 Thm 2.1 and §2 (ii) (L362); stronger: AJMP 1994 (L128,
  via L2 Lemma 3.2), which already excludes N15206, N15360, N15361; m | s and the Lean proof: ours".

### F7. C104–C106 credit lines check out against the opened sources (minor remarks)

- Miller 2025 (L5, opened), Theorem 1 and proof: for t ≡ 1 + p^(e−1) (mod p^e), t ≡ 1 (mod exp H), "the first part of the proof
  is the same as the proof of [1, Theorem 2]" (Arasu–Ma 2001): D = A + PB with A ⊂ K, B ⊂ G \ K, and comparing coefficients on
  P \ {1} gives |A| ≥ n. Miller states that [1, Thm 2] concludes non-multiplier when 4(p − 1)n > v. So C104's DS credit is accurate.
  Arasu–Ma (L646) is paywalled and was not opened. Remark: C104's DS specialisation (terms ≤ 1, a single cyclic ⟨t⟩, free = |K| = v/q)
  gives 2qn ≤ v. That equals Arasu–Ma's 4(q − 1)n ≤ v at q = 2 and is weaker for q ≥ 3, so an SDS form of Arasu–Ma's quotient
  bound might reach rows C104 misses. This is not a flaw.
- C105 ("no DS counterpart; at k = s it is C104's DS form") and C106 (the split W and its certificate "not found in print"): no
  contrary source was found. Tan 2026 (L16, opened text): multiplier-orbit and contraction searches for circulant weighing
  matrices, no forced-zero count and no split W.

## Literature

Opened: Miller 2025 (L5, Thm 1 and proof, its citation of Arasu–Ma 2001 Thm 2); He–Chen–Ge 2024 (L2, Lemmas 3.1, 3.2 quoting
Arasu–Jungnickel–Ma–Pott 1994); Delsarte–Goethals–Seidel 1971 (L362, Thm 2.1, Cor 2.2, §2 remark (ii)); Hollon's thesis (L2609,
Ch. 3, Thm 3.4, the chapter behind Hollon–Rangaswamy–Setlur 2019); Tan 2026 (L16, text grep). Not opened: Arasu–Ma 2001 (L646,
paywalled), Ma 1984 (L131, no text in the library), Hollon–Rangaswamy–Setlur 2019 (L3373, paywalled), AJMP 1994 (L128; only as
quoted by L2). Web search 2026-11-28 "group invariant weighing matrix multiplier fixed union of cosets nonexistence subgroup of
index p": no source with C104's forced-zero count, C105's minus-point refinement or C106's split W (hits: Tan 2018
arXiv:1610.01914, Leung–Schmidt, arXiv:1908.08447 on CW orbits, Tan 2026 arXiv:2608.18468, all multiplier-orbit/contraction).

## Verdicts

- **C104: SURVIVES.** Tried: the statement against `not_hasSDS_of_forcedRow` and C9's Lean hypothesis; the count on paper; all
  125 IndexQRows statements against `instances.csv` (F1); an independent mirror on all 646 `exists` rows and all 524 objects (F2);
  build freshness, cached logs, axiom-list names (F3). Status "verified" holds for the lemma (`IndexQ.lean` in the root); its 62 rows
  count only once `IndexQRows/` is in the root.
- **C105: SURVIVES.** Same checks, plus the nine-case bound and the ± sign split (F4). Proved, not in the root.
- **C106: SURVIVES.** The reduction re-derived, every Z₁₄₀ fact rechecked, and the search rerun by an independent character
  search with positive controls: 0 solutions (F4, F5). Proved, not in the root.
- **C107: SURVIVES (credit to correct).** The trace argument re-derived. The rule holds on the Paley objects and on an
  independently built BvLS (243, 242, 161) set with s ≠ 0 (F5). The credit (F6) should name DGS 1971 §2 (ii), which already states
  n = m² for s ≠ 0, and AJMP 1994, which with C107's symmetry step already excludes N15206, N15360 and N15361. Proved, not in the
  root; `Tests/OneZero.lean` unbuilt as it stands.

All 90 open-row theorems state their database cases exactly, and none of the 207 touches an `exists` row.
