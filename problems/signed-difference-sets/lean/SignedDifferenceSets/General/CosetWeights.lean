module

public import SignedDifferenceSets.MaCosetCounts
public import SignedDifferenceSets.General.Ma

/-!
# P2, general form: thm. defect (coset-type weights, C46) as printed

In the setting (M) (`H = ℤ_(p^j) × K`, here `ZMod (p^J * p) × K`, `j = J + 1`, `p^i x = −x` on
`K`, fibres of size `c`, `p^(2b) ∣ n`), with `Q₀ = k + λ(c − 1)`, `Q₁ = k + λ(pc − 1)` and
`s² = k + λ(v − 1)`: integers `w₀, w₁, w₂, w₃` and `w_A, w_M ≥ 0` with

- `w₀ + w₁ S + w₂ S² + Σ_l (w₃ y_l² + w_A |y_l| − w_M m̄(y_l)) ≥ 0` for all `y : Fin p → ℤ` with
  values in `[−c, c]`, congruent mod `p^b`, and `p Σ y_l² − S² ≤ (p − 1) n` (`S = Σ y_l`), and
- `w₀ |H/P| + w₁ s + w₂ Q₁ + w₃ Q₀ + (w_A − w_M) k < 0`

leave no SDS (`not_hasSDS_of_cosetWeights`). It is `IsSDS.false_of_cosetWeights` with
`CycloFacts p (p^J)` by `cycloFacts_pow` and the Boolean `typesOk` obtained from the printed
inequality: `typesOk_of_forall` (through `tuplesOk_of_forall`) is the converse of
`typesOk_sound`. `m̄` is `maxMarked`, `|H/P| = p^J |K|`.
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets.General

/-- The entries of `classVals q t₀ c` lie in `[−c, c]` and are `≡ t₀ (mod q)`. -/
theorem abs_le_and_dvd_of_mem_classVals {q t0 c x : ℤ} (hx : x ∈ classVals q t0 c) :
    |x| ≤ c ∧ q ∣ x - t0 := by
  unfold classVals at hx
  simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq] at hx
  obtain ⟨⟨n, hn, rfl⟩, hq⟩ := hx
  exact ⟨abs_le.2 ⟨by omega, by omega⟩, Int.dvd_of_emod_eq_zero hq⟩

/-- The converse of `tuplesOk_sound`: if every completion of the values so far by `m` values from
`vs` with defect at most `dmax` has a weighted row `≥ 0`, the search accepts. -/
theorem tuplesOk_of_forall (w : CosetWeights) (c dmax : ℤ) (vs : List ℤ) :
    ∀ (m : ℕ) (j S T V : ℤ), (∀ f : ℕ → ℤ, (∀ i < m, f i ∈ vs) →
      (j + m) * (T + ∑ i ∈ range m, f i * f i) -
          (S + ∑ i ∈ range m, f i) * (S + ∑ i ∈ range m, f i) ≤ dmax →
      0 ≤ w.head (S + ∑ i ∈ range m, f i) + (V + ∑ i ∈ range m, w.val c (f i))) →
    tuplesOk w c dmax vs m j S T V = true
  | 0, j, S, T, V, h => by
    simp only [tuplesOk, Bool.or_eq_true, decide_eq_true_eq]
    by_cases hd : dmax < j * T - S * S
    · exact Or.inl hd
    · refine Or.inr ?_
      have := h (fun _ => 0) (fun i hi => absurd hi (Nat.not_lt_zero i))
        (by simpa using not_lt.1 hd)
      simpa using this
  | m + 1, j, S, T, V, h => by
    simp only [tuplesOk, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
    by_cases hd : dmax < j * T - S * S
    · exact Or.inl hd
    refine Or.inr fun y hy => tuplesOk_of_forall w c dmax vs m (j + 1) (S + y) (T + y * y)
      (V + w.val c y) fun f hf hdf => ?_
    have h' := h (fun i => if i = 0 then y else f (i - 1)) (fun i hi => ?_) ?_
    · simp only [sum_range_succ', add_eq_zero, one_ne_zero, and_false, ite_false,
        Nat.add_sub_cancel, ite_true] at h'
      rw [show S + (∑ i ∈ range m, f i + y) = S + y + ∑ i ∈ range m, f i by ring,
        show V + (∑ i ∈ range m, w.val c (f i) + w.val c y) =
          V + w.val c y + ∑ i ∈ range m, w.val c (f i) by ring] at h'
      exact h'
    · rcases i with _ | i
      · simpa using hy
      · simpa using hf i (by omega)
    · simp only [sum_range_succ', add_eq_zero, one_ne_zero, and_false, ite_false,
        Nat.add_sub_cancel, ite_true]
      push_cast at hdf ⊢
      linarith

/-- The converse of `typesOk_sound`: if the weighted row is `≥ 0` on every coset's values in
`[−c, c]`, congruent mod `q`, with defect at most `dmax`, the type check accepts. -/
theorem typesOk_of_forall {w : CosetWeights} {p : ℕ} {q c dmax : ℤ} (hp : 0 < p)
    (h : ∀ y : ℕ → ℤ, (∀ i < p, |y i| ≤ c) → (∀ i < p, q ∣ y i - y 0) →
      (p : ℤ) * ∑ i ∈ range p, y i * y i - (∑ i ∈ range p, y i) * ∑ i ∈ range p, y i ≤ dmax →
      0 ≤ w.head (∑ i ∈ range p, y i) + ∑ i ∈ range p, w.val c (y i)) :
    typesOk w p q c dmax = true := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  unfold typesOk
  rw [List.all_eq_true]
  intro y0 hy0
  rw [Nat.add_sub_cancel]
  have hy0c := (abs_le_and_dvd_of_mem_classVals hy0).1
  refine tuplesOk_of_forall w c dmax _ m 1 y0 (y0 * y0) (w.val c y0) fun f hf hd => ?_
  have h' := h (fun i => if i = 0 then y0 else f (i - 1)) (fun i hi => ?_) (fun i hi => ?_) ?_
  · simp only [sum_range_succ', add_eq_zero, one_ne_zero, and_false, ite_false,
      Nat.add_sub_cancel, ite_true] at h'
    rw [show ∑ i ∈ range m, f i + y0 = y0 + ∑ i ∈ range m, f i by ring,
      show ∑ i ∈ range m, w.val c (f i) + w.val c y0 =
        w.val c y0 + ∑ i ∈ range m, w.val c (f i) by ring] at h'
    exact h'
  · rcases i with _ | i
    · simpa using hy0c
    · simpa using (abs_le_and_dvd_of_mem_classVals (hf i (by omega))).1
  · rcases i with _ | i
    · simp
    · simpa using (abs_le_and_dvd_of_mem_classVals (hf i (by omega))).2
  · simp only [sum_range_succ', add_eq_zero, one_ne_zero, and_false, ite_false,
      Nat.add_sub_cancel, ite_true]
    push_cast at hd ⊢
    linarith

/-- The other direction: the type check gives the printed row inequality on `Fin p → ℤ`
(`typesOk_sound`), so the hypothesis of `not_hasSDS_of_cosetWeights` is the decidable
`typesOk`. -/
theorem row_of_typesOk {w₀ w₁ w₂ w₃ wA wM : ℤ} {p : ℕ} {q c dmax : ℤ} (hp : 0 < p)
    (h : typesOk ⟨w₀, w₁, w₂, w₃, wA, wM⟩ p q c dmax = true) (y : Fin p → ℤ)
    (hy : ∀ l, |y l| ≤ c) (hq : ∀ l l', q ∣ y l - y l')
    (hd : (p : ℤ) * ∑ l, y l ^ 2 - (∑ l, y l) ^ 2 ≤ dmax) :
    0 ≤ w₀ + w₁ * ∑ l, y l + w₂ * (∑ l, y l) ^ 2 +
      ∑ l, (w₃ * y l ^ 2 + wA * |y l| - wM * maxMarked c (y l)) := by
  set y' : ℕ → ℤ := fun i => if h : i < p then y ⟨i, h⟩ else 0
  have hy' (l : Fin p) : y' l = y l := dite_eq_left l.isLt
  have e (g : ℤ → ℤ) : ∑ l, g (y l) = ∑ i ∈ range p, g (y' i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => g (y' i)) p]
    simp only [hy']
  have e0 : ∑ l, y l = ∑ i ∈ range p, y' i := by
    rw [← Fin.sum_univ_eq_sum_range y' p]
    simp only [hy']
  have h' := typesOk_sound h hp y'
    (fun i hi => by simp only [y', dite_eq_left hi]; exact hy _)
    (fun i hi => by simp only [y', dite_eq_left hi, dite_eq_left hp]; exact hq _ _)
    (by rw [← e fun x => x * x, ← e0]; simpa only [sq] using hd)
  rw [e fun x => w₃ * x ^ 2 + wA * |x| - wM * maxMarked c x, e0]
  simpa only [CosetWeights.head, CosetWeights.val, sq] using h'

local instance neZero_pow_mul_cw {p J : ℕ} [hp : Fact p.Prime] : NeZero (p ^ J * p) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) hp.out.ne_zero⟩

local instance neZero_pow_cw {p J : ℕ} [hp : Fact p.Prime] : NeZero (p ^ J) :=
  ⟨pow_ne_zero _ hp.out.ne_zero⟩

/-- Thm. defect (C46) as printed: in the setting (M), weights `w₀, …, w_M` (`w_A, w_M ≥ 0`)
whose row is `≥ 0` on every coset type and whose weighted right sides add up to `< 0` leave no
SDS. -/
theorem not_hasSDS_of_cosetWeights {G K : Type} [AddCommGroup G] [Fintype G] [AddCommGroup K]
    [Fintype K] {p J i b c k : ℕ} {lam : ℤ} [hp : Fact p.Prime]
    {φ : G →+ ZMod (p ^ J * p) × K} (hφ : Function.Surjective φ)
    (hcard : Fintype.card G = c * Fintype.card (ZMod (p ^ J * p) × K)) (hi : 0 < i)
    (hc : ∀ x : K, p ^ i • x = -x) (hn : (p : ℤ) ^ (2 * b) ∣ (k : ℤ) - lam) {s : ℤ}
    (hs : s ^ 2 = k + lam * ((Fintype.card G : ℤ) - 1)) {w₀ w₁ w₂ w₃ wA wM : ℤ}
    (hA : 0 ≤ wA) (hM : 0 ≤ wM)
    (hrow : ∀ y : Fin p → ℤ, (∀ l, |y l| ≤ c) → (∀ l l', (p : ℤ) ^ b ∣ y l - y l') →
      (p : ℤ) * ∑ l, y l ^ 2 - (∑ l, y l) ^ 2 ≤ ((p : ℤ) - 1) * ((k : ℤ) - lam) →
      0 ≤ w₀ + w₁ * ∑ l, y l + w₂ * (∑ l, y l) ^ 2 +
        ∑ l, (w₃ * y l ^ 2 + wA * |y l| - wM * maxMarked c (y l)))
    (htot : w₀ * ((p ^ J * Fintype.card K : ℕ) : ℤ) + w₁ * s +
      w₂ * (k + lam * ((p : ℤ) * c - 1)) + w₃ * (k + lam * ((c : ℤ) - 1)) + (wA - wM) * k < 0) :
    ¬ HasSDS G k lam := by
  rintro ⟨D, hD⟩
  set w : CosetWeights := ⟨w₀, w₁, w₂, w₃, wA, wM⟩
  have htypes : typesOk w p ((p : ℤ) ^ b) c
      (p * (k + lam * ((c : ℤ) - 1)) - (k + lam * ((p : ℤ) * c - 1))) = true := by
    refine typesOk_of_forall hp.out.pos fun y hy hq hd => ?_
    have e (g : ℕ → ℤ) : ∑ l : Fin p, g l = ∑ i ∈ range p, g i := Fin.sum_univ_eq_sum_range g p
    have h := hrow (fun l => y l) (fun l => hy l l.isLt)
      (fun l l' => by
        rw [show y l - y l' = (y l - y 0) - (y l' - y 0) by ring]
        exact dvd_sub (hq l l.isLt) (hq l' l'.isLt))
      (by
        rw [e (fun i => y i ^ 2), e y]
        simp only [sq]
        linarith)
    rw [e y, e fun i => w₃ * y i ^ 2 + wA * |y i| - wM * maxMarked c (y i)] at h
    simp only [w, CosetWeights.head, CosetWeights.val]
    simpa only [sq] using h
  exact IsSDS.false_of_cosetWeights (r := p ^ J) (w := w) hφ hcard (pow_pos hp.out.pos J) hi hc
    hn le_rfl (cycloFacts_pow hp.out J) (by rw [← sq]; exact hs) hA hM htypes htot hD

end SignedDifferenceSets.General
