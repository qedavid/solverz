module

public import SignedDifferenceSets.MaTower

/-!
# The E-pattern of the coset sums on a Ma quotient (C113, Theorem E)

On a C21 quotient `H = ZMod (r p) × K` (fibres `c`, `u = (r, 0)` of order `p`,
`π : H → ZMod r × K` with kernel `⟨u⟩`) with `k − λ = p^(2b) n'`, the coset sums are
`Y = a ∘ π + p^b E` with `E ≥ 0`, `E = 0` somewhere on every coset of `⟨u⟩`, `p^b E ≤ 2c` and
(E1) `C_E(g) − C_E(g + d u) = n' ([g = 0] − [g + d u = 0])` (`IsSDS.exists_epattern`). For a
`0/1` pattern `E` whose coset sums `σ` stay below `p`, (E1) gives (F2)
`Σ σ (p − σ) = (p − 1) n'` (`MaEPattern.sum_cosetSum_defect`) and (S2): a nonzero difference
`y − x` of the support of `σ` occurs at least twice (`MaEPattern.cosetSum_pair`).
-/

@[expose] public section

namespace SignedDifferenceSets

namespace MaEPattern

/-- The autocorrelation `C_F(g) = Σ_h F h F (h + g)`. -/
def autoCorr {H : Type*} [AddCommGroup H] [Fintype H] (F : H → ℤ) (g : H) : ℤ :=
  ∑ h, F h * F (h + g)

/-- With `Y = a + q E` and `a` periodic along `w`, the differences of `C_Y` along `w` are `q²`
times those of `C_E`. -/
theorem autoCorr_sub_of_periodic {H : Type*} [AddCommGroup H] [Fintype H] {Y a E : H → ℤ}
    {q : ℤ} (hY : ∀ h, Y h = a h + q * E h) {w : H} (ha : ∀ h, a (h + w) = a h) (g : H) :
    autoCorr Y g - autoCorr Y (g + w) = q ^ 2 * (autoCorr E g - autoCorr E (g + w)) := by
  have e : ∀ g', autoCorr Y g' = ∑ h, a h * a (h + g') + q * ∑ h, a h * E (h + g') +
      q * ∑ h, E h * a (h + g') + q ^ 2 * autoCorr E g' := by
    intro g'
    simp only [autoCorr, hY, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun h _ => by ring
  have h1 : ∑ h, a h * a (h + (g + w)) = ∑ h, a h * a (h + g) :=
    Finset.sum_congr rfl fun h _ => by rw [← add_assoc, ha]
  have h3 : ∑ h, E h * a (h + (g + w)) = ∑ h, E h * a (h + g) :=
    Finset.sum_congr rfl fun h _ => by rw [← add_assoc, ha]
  have h2 : ∑ h, a h * E (h + (g + w)) = ∑ h, a h * E (h + g) :=
    calc ∑ h, a h * E (h + (g + w)) = ∑ h, a (h + w) * E (h + w + g) :=
          Finset.sum_congr rfl fun h _ => by rw [ha, show h + w + g = h + (g + w) by abel]
      _ = ∑ h, a h * E (h + g) := Equiv.sum_comp (Equiv.addRight w) fun h => a h * E (h + g)
  rw [e, e, h1, h2, h3]
  ring

section Cosets

variable {K : Type} [AddCommGroup K] {r p : ℕ}

theorem nsmul_maGen_eq_zero [NeZero r] {d : ℕ} (hp : 0 < p) (hd : d < p) :
    d • maGen K r p = 0 ↔ d = 0 := by
  refine ⟨fun h => nsmul_maGen_inj (K := K) (Nat.pos_of_ne_zero (NeZero.ne r)) hd hp ?_,
    fun h => ?_⟩
  · rw [h, zero_smul]
  · rw [h, zero_smul]

variable (K r p) [Fintype K] [DecidableEq K] [NeZero (r * p)] [NeZero r]

/-- The coset sums `σ` of `E` along `⟨u⟩`, on `ZMod r × K`. -/
def cosetSum (E : ZMod (r * p) × K → ℤ) (hb : ZMod r × K) : ℤ :=
  ∑ x ∈ fibre (maQuot K r p) hb, E x

variable {K r p}

theorem cosetSum_eq (E : ZMod (r * p) × K → ℤ) (y : ZMod (r * p) × K) :
    ∑ t ∈ Finset.range p, E (y + t • maGen K r p) = cosetSum K r p E (maQuot K r p y) :=
  (sum_fibre_maQuot y E).symm

/-- (F2) for a `0/1` pattern: (E1) at `g = 0`, summed over `d < p`, gives
`Σ σ (p − σ) = (p − 1) n'`. -/
theorem sum_cosetSum_defect {E : ZMod (r * p) × K → ℤ} {n' : ℤ} (hp : 0 < p)
    (h01 : ∀ h, E h * E h = E h)
    (hE1 : ∀ g (d : ℕ), autoCorr E g - autoCorr E (g + d • maGen K r p) =
      n' * ((if g = 0 then 1 else 0) - if g + d • maGen K r p = 0 then 1 else 0)) :
    ∑ hb, cosetSum K r p E hb * (p - cosetSum K r p E hb) = (p - 1) * n' := by
  have hsum1 : ∑ d ∈ Finset.range p, (autoCorr E 0 - autoCorr E (d • maGen K r p)) =
      (p - 1) * n' := by
    have e : ∀ d ∈ Finset.range p, autoCorr E 0 - autoCorr E (d • maGen K r p) =
        n' - n' * if d = 0 then 1 else 0 := by
      intro d hd
      have := hE1 0 d
      rw [zero_add, ite_eq_left rfl] at this
      rw [this, if_congr (nsmul_maGen_eq_zero hp (Finset.mem_range.1 hd)) rfl rfl]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_range.2 hp), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hsum2 : ∑ d ∈ Finset.range p, autoCorr E (d • maGen K r p) =
      ∑ hb, cosetSum K r p E hb * cosetSum K r p E hb := by
    calc ∑ d ∈ Finset.range p, autoCorr E (d • maGen K r p)
        = ∑ h, E h * ∑ d ∈ Finset.range p, E (h + d • maGen K r p) := by
          simp only [autoCorr, Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ h, E h * cosetSum K r p E (maQuot K r p h) := by simp only [cosetSum_eq]
      _ = ∑ hb, ∑ x ∈ fibre (maQuot K r p) hb, E x * cosetSum K r p E (maQuot K r p x) :=
          (sum_fibre _ _).symm
      _ = ∑ hb, cosetSum K r p E hb * cosetSum K r p E hb := by
          refine Finset.sum_congr rfl fun hb _ => ?_
          rw [show cosetSum K r p E hb * cosetSum K r p E hb =
            ∑ x ∈ fibre (maQuot K r p) hb, E x * cosetSum K r p E hb from Finset.sum_mul _ _ _]
          exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]
  have hC0 : autoCorr E 0 = ∑ hb, cosetSum K r p E hb := by
    simp only [autoCorr, add_zero, h01, cosetSum]
    exact (sum_fibre _ _).symm
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum2,
    hC0] at hsum1
  rw [← hsum1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- (S2): if `0 ≤ E`, every `σ < p` and (E1) holds, a nonzero difference `y − x` of the support
of `σ` occurs again: some `x' ≠ x` of the support has `x' + (y − x)` in the support. -/
theorem cosetSum_pair [hp : Fact p.Prime] {E : ZMod (r * p) × K → ℤ} {n' : ℤ}
    (hE0 : ∀ h, 0 ≤ E h) (hσ : ∀ hb, cosetSum K r p E hb < p)
    (hE1 : ∀ g (d : ℕ), autoCorr E g - autoCorr E (g + d • maGen K r p) =
      n' * ((if g = 0 then 1 else 0) - if g + d • maGen K r p = 0 then 1 else 0))
    {x y : ZMod r × K} (hx : cosetSum K r p E x ≠ 0) (hy : cosetSum K r p E y ≠ 0)
    (hxy : x ≠ y) :
    ∃ x', x' ≠ x ∧ cosetSum K r p E x' ≠ 0 ∧ cosetSum K r p E (x' + (y - x)) ≠ 0 := by
  by_contra hno
  push Not at hno
  set π := maQuot K r p with hπ
  set u := maGen K r p with hu
  obtain ⟨g, hg⟩ := maQuot_surjective K r p (y - x)
  have hσ0 : ∀ hb, 0 ≤ cosetSum K r p E hb := fun hb => Finset.sum_nonneg fun z _ => hE0 z
  have hzero : ∀ hb, cosetSum K r p E hb = 0 → ∀ z ∈ fibre π hb, E z = 0 :=
    fun hb h0 => (Finset.sum_eq_zero_iff_of_nonneg fun z _ => hE0 z).1 h0
  have hπs : ∀ z (t : ℕ), π (z + (g + t • u)) = π z + (y - x) := by
    intro z t
    rw [map_add, map_add, map_nsmul, hu, maQuot_maGen, smul_zero, add_zero, hg]
  have hrestr : ∀ t : ℕ, autoCorr E (g + t • u) = ∑ z ∈ fibre π x, E z * E (z + (g + t • u)) := by
    intro t
    rw [autoCorr, ← sum_fibre π fun z => E z * E (z + (g + t • u))]
    refine Finset.sum_eq_single x (fun hb _ hbx => Finset.sum_eq_zero fun z hz => ?_)
      (fun h => absurd (Finset.mem_univ x) h)
    have hzπ : π z = hb := (Finset.mem_filter.1 hz).2
    by_cases h0 : cosetSum K r p E hb = 0
    · rw [hzero hb h0 z hz, zero_mul]
    · have hmem : z + (g + t • u) ∈ fibre π (hb + (y - x)) := by
        simp only [fibre, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hπs, hzπ]
      rw [hzero _ (hno hb hbx h0) _ hmem, mul_zero]
  have hne : ∀ s : ℕ, g + s • u ≠ 0 := by
    intro s h
    have h' := congrArg π h
    rw [map_add, map_nsmul, hu, maQuot_maGen, smul_zero, add_zero, hg, map_zero] at h'
    exact hxy (sub_eq_zero.1 h').symm
  have hconst : ∀ t : ℕ, autoCorr E (g + t • u) = autoCorr E g := by
    intro t
    induction t with
    | zero => rw [zero_smul, add_zero]
    | succ t ih =>
      have h1 := hE1 (g + t • u) 1
      rw [ite_eq_right (hne t), show g + t • u + 1 • maGen K r p = g + (t + 1) • u by
        rw [add_smul, one_smul, add_assoc], ite_eq_right (hne (t + 1))] at h1
      linarith
  have hsumt : ∑ t ∈ Finset.range p, autoCorr E (g + t • u) =
      cosetSum K r p E x * cosetSum K r p E y := by
    rw [Finset.sum_congr rfl fun t _ => hrestr t, Finset.sum_comm, cosetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hzπ : π z = x := (Finset.mem_filter.1 hz).2
    have := cosetSum_eq E (z + g)
    simp only [add_assoc] at this
    rw [this, map_add, hzπ, hg, add_sub_cancel]
  have hdvd : (p : ℤ) ∣ cosetSum K r p E x * cosetSum K r p E y :=
    ⟨autoCorr E g, by
      rw [← hsumt, Finset.sum_congr rfl fun t _ => hconst t, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]⟩
  have hpos : ∀ hb, cosetSum K r p E hb ≠ 0 → ¬ (p : ℤ) ∣ cosetSum K r p E hb := by
    intro hb h0 hd
    have := Int.le_of_dvd (lt_of_le_of_ne (hσ0 hb) (Ne.symm h0)) hd
    exact absurd (hσ hb) (not_lt.2 this)
  rcases Int.Prime.dvd_mul' hp.out hdvd with h | h
  · exact hpos x hx h
  · exact hpos y hy h

end Cosets

end MaEPattern

open MaEPattern

section SDS

variable {G K : Type} [AddCommGroup G] [Fintype G] [AddCommGroup K] [Fintype K] [DecidableEq K]

/-- C3 on `H`: `C_Y(g) = λ c + (k − λ) [g = 0]`. -/
theorem IsSDS.autoCorr_contract {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {k : ℕ} {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D) {φ : G →+ H}
    (hφ : Function.Surjective φ) {c : ℕ} (hcard : Fintype.card G = c * Fintype.card H) (g : H) :
    autoCorr (contract φ D) g = lam * c + if g = 0 then (k : ℤ) - lam else 0 := by
  by_cases hg : g = 0
  · subst hg
    simp only [autoCorr, add_zero, ite_true]
    rw [hD.contract_sq φ, card_fibre_eq hφ hcard, Nat.cast_sub (one_le_of_card hcard),
      Nat.cast_one]
    ring
  · rw [autoCorr, hD.contract_autocorr φ g hg, card_fibre_eq hφ hcard, ite_eq_right hg,
      add_zero]

/-- C113's Theorem E: on a C21 quotient `ZMod (r p) × K` (fibres `c`) with `k − λ = p^(2b) n'`
the coset sums are `a ∘ π + p^b E` with `E ≥ 0`, `E = 0` somewhere on every coset of `⟨u⟩`,
`p^b E ≤ 2c` and (E1) `C_E(g) − C_E(g + d u) = n' ([g = 0] − [g + d u = 0])`. -/
theorem IsSDS.exists_epattern {p r i b c k : ℕ} {lam n' : ℤ} [hp : Fact p.Prime]
    [NeZero (r * p)] [NeZero r] {φ : G →+ ZMod (r * p) × K} (hφ : Function.Surjective φ)
    (hcard : Fintype.card G = c * Fintype.card (ZMod (r * p) × K)) (hi : 0 < i)
    (hc : ∀ x : K, p ^ i • x = -x) (hn : (k : ℤ) - lam = (p : ℤ) ^ (2 * b) * n')
    (hcert : CycloFacts p r) {D : G → SignType} (hD : IsSDS k lam D) :
    ∃ (a : ZMod r × K → ℤ) (E : ZMod (r * p) × K → ℤ),
      (∀ h, contract φ D h = a (maQuot K r p h) + (p : ℤ) ^ b * E h) ∧ (∀ h, 0 ≤ E h) ∧
      (∀ h, ∃ x ∈ fibre (maQuot K r p) (maQuot K r p h), E x = 0) ∧
      (∀ h, (p : ℤ) ^ b * E h ≤ 2 * c) ∧
      ∀ g (d : ℕ), autoCorr E g - autoCorr E (g + d • maGen K r p) =
        n' * ((if g = 0 then 1 else 0) - if g + d • maGen K r p = 0 then 1 else 0) := by
  classical
  set π := maQuot K r p with hπ
  set u := maGen K r p with hu
  set Y := contract φ D with hYdef
  set q : ℤ := (p : ℤ) ^ b with hq
  have hq0 : 0 < q := pow_pos (by exact_mod_cast hp.out.pos) b
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hdvd : ∀ h (m : ℕ), q ∣ Y (h + m • u) - Y h := fun h m =>
    IsSDS.dvd_contract_nsmul hφ hcard hr hi hc (e := 2 * b) (by rw [hn]; exact dvd_mul_right _ _)
      le_rfl hcert hD m h
  have hfib := card_fibre_eq hφ hcard
  have hbox : ∀ h, |Y h| ≤ c := fun h => by
    have := abs_contract_le φ D h
    rwa [hfib h] at this
  have hmemfib : ∀ h hb, π h = hb → h ∈ fibre π hb := fun h hb hh => by
    simp only [fibre, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hh
  have hne : ∀ hb : ZMod r × K, ((fibre π hb).image Y).Nonempty := fun hb => by
    obtain ⟨h, hh⟩ := maQuot_surjective K r p hb
    exact ⟨Y h, Finset.mem_image.2 ⟨h, hmemfib h hb hh, rfl⟩⟩
  obtain ⟨a, ha_mem, ha_le⟩ : ∃ a : ZMod r × K → ℤ,
      (∀ hb, ∃ x ∈ fibre π hb, Y x = a hb) ∧ ∀ h, a (π h) ≤ Y h := by
    refine ⟨fun hb => ((fibre π hb).image Y).min' (hne hb), fun hb => ?_, fun h => ?_⟩
    · obtain ⟨x, hx, e⟩ := Finset.mem_image.1 (Finset.min'_mem _ (hne hb))
      exact ⟨x, hx, e⟩
    · exact Finset.min'_le _ _ (Finset.mem_image.2 ⟨h, hmemfib h _ rfl, rfl⟩)
  have hcong : ∀ h, q ∣ Y h - a (π h) := by
    intro h
    obtain ⟨x, hx, hxa⟩ := ha_mem (π h)
    rw [fibre_maQuot] at hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    rw [← hxa]
    have := dvd_neg.2 (hdvd h i)
    rwa [neg_sub] at this
  have hYE : ∀ h, Y h = a (π h) + q * ((Y h - a (π h)) / q) := fun h => by
    rw [Int.mul_ediv_cancel' (hcong h)]
    ring
  refine ⟨a, fun h => (Y h - a (π h)) / q, hYE, fun h => Int.ediv_nonneg
    (sub_nonneg.2 (ha_le h)) hq0.le, fun h => ?_, fun h => ?_, fun g d => ?_⟩
  · obtain ⟨x, hx, hxa⟩ := ha_mem (π h)
    refine ⟨x, hx, ?_⟩
    change (Y x - a (π x)) / q = 0
    rw [(Finset.mem_filter.1 hx).2, hxa, sub_self, Int.zero_ediv]
  · change q * ((Y h - a (π h)) / q) ≤ 2 * c
    rw [Int.mul_ediv_cancel' (hcong h)]
    obtain ⟨x, -, hxa⟩ := ha_mem (π h)
    rw [← hxa]
    have h1 := abs_le.1 (hbox h)
    have h2 := abs_le.1 (hbox x)
    linarith [h1.2, h2.1]
  · have key := autoCorr_sub_of_periodic (Y := Y) (a := fun h => a (π h))
      (E := fun h => (Y h - a (π h)) / q) hYE (w := d • u)
      (fun h => congrArg a (maQuot_add_nsmul r p h d)) g
    rw [IsSDS.autoCorr_contract hD hφ hcard, IsSDS.autoCorr_contract hD hφ hcard, hn,
      hq, ← pow_mul, mul_comm b 2] at key
    have hq2 : ((p : ℤ) ^ (2 * b)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
    refine mul_left_cancel₀ hq2 ?_
    rw [← key]
    split_ifs <;> ring

end SDS

end SignedDifferenceSets
