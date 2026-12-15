module

public import SignedDifferenceSets.MaDescent
public import SignedDifferenceSets.FibreData
public import SignedDifferenceSets.Square

/-!
# S8′: line budgets on a `Z_3 × Z_3` Sylow part (G7 Angle 1, review R79)

`G` with `ρ : G →+ W` onto, `|G| = 9 |W|`, `9 ∣ k − λ`, `3` self-conjugate on `W`
(`3^i x = −x`), and two line classes `ψ₀, ψ₁ : G →+ ZMod 3 × W` over `ρ` whose first
coordinates separate the points of `ker ρ`. By Ma's step (`Ma.dvd_contract_sub`, `r = 1`,
`p = 3`, `e = 2`, `b = 1`) the three line sums of a class in one coset of `ker ρ` are congruent
mod `3`. So each coset (9 points in `{0, ±1}`) has sum `S = 3 Δ` and support `K ≤ 9`,
`K ≡ S (mod 2)`, and `|Δ| = 2` forces `K ≤ 6`: with `K = 8` one point is `0`, one is `∓1`, the
rest `±1`, and a class separating them has line sums `±2` and `±1` (`coset_six`). This is the
part of A1's coset table the rows need. With `u_j` the cosets with `|Δ| = j`:
`u₁ + 4 u₂ + 9 u₃ = (k + 8λ)/9` (`Σ S² = k + 8λ`), `k ≤ 8|W| + u₁ − 2u₂ + u₃` (`Σ K = k`) and
`s ≤ 3 (u₁ + 2u₂ + 3u₃)` (`|Σ S| = s`); `excluded` checks that no `(u₂, u₃)` passes
(`not_hasSDS`, on data `not_hasSDS_data`). Both signs of `s` are covered by `|Σ S| = s`.
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets

namespace LineBudgets

/-! ### The row check -/

/-- The counts `u₁, u₂, u₃` pass the budgets of a row (`m = |W|`). -/
def Budget (m k : ℕ) (s : ℕ) (u₁ : ℤ) (u₂ u₃ : ℕ) : Prop :=
  0 ≤ u₁ ∧ u₁ + u₂ + u₃ ≤ m ∧ (k : ℤ) ≤ 8 * m + u₁ - 2 * u₂ + u₃ ∧
    (s : ℤ) ≤ 3 * (u₁ + 2 * u₂ + 3 * u₃)

instance (m k : ℕ) (s : ℕ) (u₁ : ℤ) (u₂ u₃ : ℕ) :
    Decidable (Budget m k s u₁ u₂ u₃) := by
  unfold Budget; infer_instance

/-- The row check: no `u₂, u₃ ≤ m` with `u₁ = (k + 8λ)/9 − 4u₂ − 9u₃` passes the budgets. -/
def excluded (m k : ℕ) (lam : ℤ) (s : ℕ) : Bool :=
  (List.range (m + 1)).all fun u₂ => (List.range (m + 1)).all fun u₃ =>
    !decide (Budget m k s (((k : ℤ) + 8 * lam) / 9 - 4 * u₂ - 9 * u₃) u₂ u₃)

theorem excluded_spec {m k : ℕ} {lam : ℤ} {s : ℕ} (hex : excluded m k lam s = true)
    {U₁ U₂ U₃ : ℤ} (h₁ : 0 ≤ U₁) (h₂ : 0 ≤ U₂) (h₃ : 0 ≤ U₃) (hm : U₁ + U₂ + U₃ ≤ m)
    (hq : 9 * (U₁ + 4 * U₂ + 9 * U₃) = k + 8 * lam) (hk : (k : ℤ) ≤ 8 * m + U₁ - 2 * U₂ + U₃)
    (hs : (s : ℤ) ≤ 3 * (U₁ + 2 * U₂ + 3 * U₃)) : False := by
  have e₂ : ((U₂.toNat : ℕ) : ℤ) = U₂ := Int.toNat_of_nonneg h₂
  have e₃ : ((U₃.toNat : ℕ) : ℤ) = U₃ := Int.toNat_of_nonneg h₃
  have m₂ : U₂.toNat ∈ List.range (m + 1) := List.mem_range.2 (by omega)
  have m₃ : U₃.toNat ∈ List.range (m + 1) := List.mem_range.2 (by omega)
  have h := List.all_eq_true.1 (List.all_eq_true.1 hex _ m₂) _ m₃
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
  apply h
  have e₁ : ((k : ℤ) + 8 * lam) / 9 - 4 * ((U₂.toNat : ℕ) : ℤ) - 9 * ((U₃.toNat : ℕ) : ℤ) = U₁ := by
    rw [← hq, Int.mul_ediv_cancel_left _ (by norm_num), e₂, e₃]
    ring
  rw [e₁]
  refine ⟨h₁, ?_, ?_, ?_⟩ <;> rw [e₂, e₃] <;> linarith

/-! ### One coset -/

/-- `1` when `Δ² = j`, else `0`. -/
def ind (j Δ : ℤ) : ℤ := if Δ ^ 2 = j then 1 else 0

theorem ind_nonneg (j Δ : ℤ) : 0 ≤ ind j Δ := by
  unfold ind; split_ifs <;> norm_num

/-- A coset's arithmetic: sum `3Δ`, support `K`. -/
theorem coset_arith {Δ K : ℤ} (h1 : -K ≤ 3 * Δ) (h1' : 3 * Δ ≤ K) (h2 : K ≤ 9)
    (h3 : (2 : ℤ) ∣ K - 3 * Δ) (h4 : Δ = 2 ∨ Δ = -2 → K ≤ 6) :
    K ≤ 8 + ind 1 Δ - 2 * ind 4 Δ + ind 9 Δ ∧ Δ ^ 2 = ind 1 Δ + 4 * ind 4 Δ + 9 * ind 9 Δ ∧
      |Δ| = ind 1 Δ + 2 * ind 4 Δ + 3 * ind 9 Δ ∧ ind 1 Δ + ind 4 Δ + ind 9 Δ ≤ 1 := by
  have hl : -3 ≤ Δ := by omega
  have hu : Δ ≤ 3 := by omega
  interval_cases Δ <;> norm_num [ind] at h4 ⊢ <;> omega

/-- Values in `{0, ±1}`: `|Σ f| ≤ Σ f² ≤ |P|` and `Σ f² ≡ Σ f (mod 2)`. -/
theorem sum_bounds {ι : Type*} (P : Finset ι) (f : ι → ℤ)
    (hf : ∀ x, f x = 0 ∨ f x = 1 ∨ f x = -1) :
    |∑ x ∈ P, f x| ≤ ∑ x ∈ P, f x ^ 2 ∧ ∑ x ∈ P, f x ^ 2 ≤ P.card ∧
      (2 : ℤ) ∣ ∑ x ∈ P, f x ^ 2 - ∑ x ∈ P, f x := by
  refine ⟨(abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun x _ => by
    rcases hf x with h | h | h <;> rw [h] <;> norm_num)), ?_, ?_⟩
  · rw [card_eq_sum_ones, Nat.cast_sum]
    exact sum_le_sum fun x _ => by rcases hf x with h | h | h <;> rw [h] <;> norm_num
  · rw [← sum_sub_distrib]
    exact dvd_sum fun x _ => by rcases hf x with h | h | h <;> rw [h] <;> norm_num

section Coset

variable {G W : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup W] [Fintype W]
  [DecidableEq W]

/-- The line sum of `f` through `x` along `ψ`. -/
def lineSum (ψ : G →+ ZMod 3 × W) (f : G → ℤ) (x : G) : ℤ :=
  ∑ z ∈ univ.filter (fun z => ψ z = ψ x), f z

omit [Fintype W] [DecidableEq G] in
/-- A class separating `x₀` (value `0`) from `y₀` (value `−1`) in a coset where every other
point has value `1`: its line sums through them are `2` and `1`, not congruent mod `3`. -/
theorem line_contra {ψ : G →+ ZMod 3 × W} {ρ : G →+ W} (hρ : ∀ y, (ψ y).2 = ρ y)
    (hline : ∀ z, (univ.filter fun x => ψ x = z).card = 3) {f : G → ℤ}
    (hcong : ∀ x y, ρ x = ρ y → (3 : ℤ) ∣ lineSum ψ f x - lineSum ψ f y)
    {x₀ y₀ : G} (hxy : ρ x₀ = ρ y₀) (hx₀ : f x₀ = 0) (hy₀ : f y₀ = -1)
    (hrest : ∀ x, ρ x = ρ x₀ → x ≠ x₀ → x ≠ y₀ → f x = 1) (hne : ψ x₀ ≠ ψ y₀) : False := by
  classical
  have hρz : ∀ x z, ψ z = ψ x → ρ z = ρ x := fun x z h => by rw [← hρ, ← hρ, h]
  have hA : lineSum ψ f x₀ = 3 - 1 := by
    have e : ∀ z ∈ univ.filter (fun z => ψ z = ψ x₀), f z = 1 - if z = x₀ then 1 else 0 := by
      intro z hz
      have hz' : ψ z = ψ x₀ := (mem_filter.1 hz).2
      by_cases h : z = x₀
      · rw [ite_eq_left h, h, hx₀]; ring
      · rw [ite_eq_right h, hrest z (hρz x₀ z hz') h (fun h' => hne (h' ▸ hz').symm)]; ring
    rw [lineSum, sum_congr rfl e, sum_sub_distrib, sum_const, hline, sum_ite_eq']
    simp
  have hB : lineSum ψ f y₀ = 3 - 2 := by
    have e : ∀ z ∈ univ.filter (fun z => ψ z = ψ y₀), f z = 1 - if z = y₀ then 2 else 0 := by
      intro z hz
      have hz' : ψ z = ψ y₀ := (mem_filter.1 hz).2
      by_cases h : z = y₀
      · rw [ite_eq_left h, h, hy₀]; ring
      · have h0 : z ≠ x₀ := fun h' => hne (h' ▸ hz')
        rw [ite_eq_right h, hrest z ((hρz y₀ z hz').trans hxy.symm) h0 h]; ring
    rw [lineSum, sum_congr rfl e, sum_sub_distrib, sum_const, hline, sum_ite_eq']
    simp
  have := hcong x₀ y₀ hxy
  rw [hA, hB] at this
  omega

omit [Fintype W] [DecidableEq G] in
/-- `|Δ| = 2` forces support `≤ 6` on a coset (sum `6`; apply to `−f` for `−6`). -/
theorem coset_six {f : G → ℤ} (hf : ∀ x, f x = 0 ∨ f x = 1 ∨ f x = -1) {ρ : G →+ W}
    {ψ₀ ψ₁ : G →+ ZMod 3 × W} (hρ₀ : ∀ y, (ψ₀ y).2 = ρ y) (hρ₁ : ∀ y, (ψ₁ y).2 = ρ y)
    (hinj : ∀ x, ρ x = 0 → (ψ₀ x).1 = 0 → (ψ₁ x).1 = 0 → x = 0)
    (hline₀ : ∀ z, (univ.filter fun x => ψ₀ x = z).card = 3)
    (hline₁ : ∀ z, (univ.filter fun x => ψ₁ x = z).card = 3)
    (hcong₀ : ∀ x y, ρ x = ρ y → (3 : ℤ) ∣ lineSum ψ₀ f x - lineSum ψ₀ f y)
    (hcong₁ : ∀ x y, ρ x = ρ y → (3 : ℤ) ∣ lineSum ψ₁ f x - lineSum ψ₁ f y)
    {w : W} (hP : (fibre ρ w).card = 9) (hS : ∑ x ∈ fibre ρ w, f x = 6) :
    ∑ x ∈ fibre ρ w, f x ^ 2 ≤ 6 := by
  classical
  set P := fibre ρ w with hPdef
  have hpt : ∀ x, f x = (if f x = 1 then 1 else 0) - (if f x = -1 then 1 else 0) ∧
      f x ^ 2 = (if f x = 1 then 1 else 0) + (if f x = -1 then 1 else 0) ∧
      (1 : ℤ) = (if f x = 0 then 1 else 0) + (if f x = 1 then 1 else 0) +
        (if f x = -1 then 1 else 0) := fun x => by
    rcases hf x with h | h | h <;> rw [h] <;> norm_num
  have cO := natCast_card_filter (R := ℤ) (fun x => f x = 1) P
  have cM := natCast_card_filter (R := ℤ) (fun x => f x = -1) P
  have cZ := natCast_card_filter (R := ℤ) (fun x => f x = 0) P
  have e1 : ∑ x ∈ P, f x = (P.filter fun x => f x = 1).card -
      (P.filter fun x => f x = -1).card := by
    rw [cO, cM, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => (hpt x).1
  have e2 : ∑ x ∈ P, f x ^ 2 = (P.filter fun x => f x = 1).card +
      (P.filter fun x => f x = -1).card := by
    rw [cO, cM, ← sum_add_distrib]; exact sum_congr rfl fun x _ => (hpt x).2.1
  have e3 : (9 : ℤ) = (P.filter fun x => f x = 0).card + (P.filter fun x => f x = 1).card +
      (P.filter fun x => f x = -1).card := by
    rw [cO, cM, cZ, ← sum_add_distrib, ← sum_add_distrib,
      show (9 : ℤ) = ((P.card : ℕ) : ℤ) by rw [hP]; rfl, card_eq_sum_ones, Nat.cast_sum]
    exact sum_congr rfl fun x _ => by rw [Nat.cast_one]; exact (hpt x).2.2
  by_contra hK
  have hM : (P.filter fun x => f x = -1).card = 1 := by omega
  have hZ : (P.filter fun x => f x = 0).card = 1 := by omega
  obtain ⟨y₀, hy⟩ := card_eq_one.1 hM
  obtain ⟨x₀, hx⟩ := card_eq_one.1 hZ
  have hy₀ : y₀ ∈ P.filter fun x => f x = -1 := by rw [hy]; exact mem_singleton_self _
  have hx₀ : x₀ ∈ P.filter fun x => f x = 0 := by rw [hx]; exact mem_singleton_self _
  have hyP := (mem_filter.1 hy₀).1
  have hxP := (mem_filter.1 hx₀).1
  have hyw : ρ y₀ = w := (mem_filter.1 hyP).2
  have hxw : ρ x₀ = w := (mem_filter.1 hxP).2
  have hfy := (mem_filter.1 hy₀).2
  have hfx := (mem_filter.1 hx₀).2
  have hrest : ∀ x, ρ x = ρ x₀ → x ≠ x₀ → x ≠ y₀ → f x = 1 := by
    intro x hxr h0 h1
    have hxP' : x ∈ P := mem_filter.2 ⟨mem_univ _, hxr.trans hxw⟩
    rcases hf x with h | h | h
    · exact absurd (mem_singleton.1 (hx ▸ mem_filter.2 ⟨hxP', h⟩)) h0
    · exact h
    · exact absurd (mem_singleton.1 (hy ▸ mem_filter.2 ⟨hxP', h⟩)) h1
  have hxy : ρ x₀ = ρ y₀ := hxw.trans hyw.symm
  by_cases h0 : ψ₀ x₀ = ψ₀ y₀
  · by_cases h1 : ψ₁ x₀ = ψ₁ y₀
    · have := hinj (x₀ - y₀) (by rw [map_sub, hxy, sub_self])
        (by rw [map_sub, Prod.fst_sub, h0, sub_self])
        (by rw [map_sub, Prod.fst_sub, h1, sub_self])
      rw [sub_eq_zero.1 this] at hfx
      rw [hfx] at hfy
      norm_num at hfy
    · exact line_contra hρ₁ hline₁ hcong₁ hxy hfx hfy hrest h1
  · exact line_contra hρ₀ hline₀ hcong₀ hxy hfx hfy hrest h0

omit [Fintype W] [DecidableEq G] in
/-- A coset's sum is the sum of its three line sums along a class. -/
theorem contract_eq_sum_lines (ψ : G →+ ZMod 3 × W) (ρ : G →+ W) (hρ : ∀ y, (ψ y).2 = ρ y)
    (D : G → SignType) (w : W) : contract ρ D w = ∑ a : ZMod 3, contract ψ D (a, w) := by
  unfold contract
  rw [← sum_fiberwise (s := univ.filter fun x => ρ x = w) (g := fun x => (ψ x).1)]
  refine sum_congr rfl fun a _ => ?_
  rw [filter_filter]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and, Prod.ext_iff, hρ]
  tauto

omit [DecidableEq G] in
/-- Ma's step on one class: the line sums of a coset are congruent mod `3`. -/
theorem line_congr {k i m : ℕ} {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D)
    (hn : (3 : ℤ) ^ 2 ∣ (k : ℤ) - lam) (hi : 0 < i) (hc : ∀ x : W, 3 ^ i • x = -x)
    {ψ : G →+ ZMod 3 × W} (hψ : Function.Surjective ψ) (hm : Fintype.card W = m)
    (hcard : Fintype.card G = 9 * m) (a b : ZMod 3) (w : W) :
    (3 : ℤ) ∣ contract ψ D (a, w) - contract ψ D (b, w) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : NeZero (1 * 3) := ⟨by norm_num⟩
  have step : ∀ x : ZMod 3, (3 : ℤ) ∣ contract ψ D (x + 1, w) - contract ψ D (x, w) := by
    intro x
    have h := Ma.dvd_contract_sub (G := G) (K := W) (p := 3) (r := 1) (e := 2) (b := 1) (c := 3)
      (φ := ψ) hψ (by rw [Fintype.card_prod, ZMod.card, hcard, hm]; ring) one_pos hi hc hn
      (by norm_num) MaRows.cycloFactsP3R1 hD x w
    simpa using h
  have hind : ∀ t : ℕ, (3 : ℤ) ∣ contract ψ D (b + t, w) - contract ψ D (b, w) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have := step (b + t)
      push_cast
      rw [← add_assoc]
      exact (dvd_add this ih).trans (by ring_nf; exact dvd_refl _)
  have := hind (a - b).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this

end Coset

/-! ### The rule -/

section Rule

variable {G W : Type} [AddCommGroup G] [Fintype G] [AddCommGroup W] [Fintype W]

/-- S8′: no SDS when the row check `excluded |W| k λ s` holds (`s² = k + λ(v − 1)`). -/
theorem not_hasSDS {k i m s : ℕ} {lam : ℤ} (hn : (3 : ℤ) ^ 2 ∣ (k : ℤ) - lam) (hi : 0 < i)
    (hc : ∀ x : W, 3 ^ i • x = -x) (ρ : G →+ W) (ψ₀ ψ₁ : G →+ ZMod 3 × W)
    (hψ₀ : Function.Surjective ψ₀) (hψ₁ : Function.Surjective ψ₁)
    (hρ₀ : ∀ y, (ψ₀ y).2 = ρ y) (hρ₁ : ∀ y, (ψ₁ y).2 = ρ y) (hρs : Function.Surjective ρ)
    (hinj : ∀ x, ρ x = 0 → (ψ₀ x).1 = 0 → (ψ₁ x).1 = 0 → x = 0)
    (hm : Fintype.card W = m) (hcard : Fintype.card G = 9 * m)
    (hs : (s : ℤ) ^ 2 = k + lam * (9 * m - 1)) (hex : excluded m k lam s = true) :
    ¬ HasSDS G k lam := by
  classical
  rintro ⟨D, hD⟩
  set f : G → ℤ := fun x => (D x : ℤ) with hfdef
  have hf : ∀ x, f x = 0 ∨ f x = 1 ∨ f x = -1 := fun x => by
    simp only [hfdef]; cases D x <;> simp
  have hfn : ∀ x, -f x = 0 ∨ -f x = 1 ∨ -f x = -1 := fun x => by
    rcases hf x with h | h | h <;> rw [h] <;> norm_num
  have hc3 : Fintype.card G = 3 * Fintype.card (ZMod 3 × W) := by
    rw [Fintype.card_prod, ZMod.card, hcard, hm]; ring
  have hline₀ : ∀ z, (univ.filter fun x => ψ₀ x = z).card = 3 := card_fibre_eq hψ₀ hc3
  have hline₁ : ∀ z, (univ.filter fun x => ψ₁ x = z).card = 3 := card_fibre_eq hψ₁ hc3
  have hP : ∀ w, (fibre ρ w).card = 9 := card_fibre_eq hρs (by rw [hcard, hm])
  -- Ma's step on both classes, for `f` and `−f`
  have hcong : ∀ ψ : G →+ ZMod 3 × W, Function.Surjective ψ → (∀ y, (ψ y).2 = ρ y) →
      ∀ x y, ρ x = ρ y → (3 : ℤ) ∣ lineSum ψ f x - lineSum ψ f y := by
    intro ψ hψ hρψ x y hxy
    have ex : ψ x = ((ψ x).1, ρ x) := Prod.ext rfl (hρψ x)
    have ey : ψ y = ((ψ y).1, ρ x) := Prod.ext rfl ((hρψ y).trans hxy.symm)
    have h := line_congr hD hn hi hc hψ hm hcard (ψ x).1 (ψ y).1 (ρ x)
    rw [← ex, ← ey] at h
    exact h
  have hcongn : ∀ ψ : G →+ ZMod 3 × W, Function.Surjective ψ → (∀ y, (ψ y).2 = ρ y) →
      ∀ x y, ρ x = ρ y → (3 : ℤ) ∣ lineSum ψ (fun z => -f z) x - lineSum ψ (fun z => -f z) y := by
    intro ψ hψ hρψ x y hxy
    have h := hcong ψ hψ hρψ x y hxy
    simp only [lineSum, sum_neg_distrib] at h ⊢
    have e : -∑ z ∈ univ.filter (fun z => ψ z = ψ x), f z -
        -∑ z ∈ univ.filter (fun z => ψ z = ψ y), f z =
        -(∑ z ∈ univ.filter (fun z => ψ z = ψ x), f z -
          ∑ z ∈ univ.filter (fun z => ψ z = ψ y), f z) := by ring
    rw [e]
    exact dvd_neg.2 h
  -- one coset
  set S : W → ℤ := fun w => ∑ x ∈ fibre ρ w, f x with hSdef
  set K : W → ℤ := fun w => ∑ x ∈ fibre ρ w, f x ^ 2 with hKdef
  have hS3 : ∀ w, (3 : ℤ) ∣ S w := by
    intro w
    have e : S w = ∑ a : ZMod 3, contract ψ₀ D (a, w) := contract_eq_sum_lines ψ₀ ρ hρ₀ D w
    have h : (3 : ℤ) ∣ ∑ a : ZMod 3, (contract ψ₀ D (a, w) - contract ψ₀ D (0, w)) :=
      dvd_sum fun a _ => line_congr hD hn hi hc hψ₀ hm hcard a 0 w
    rw [sum_sub_distrib, sum_const, card_univ, ZMod.card, ← e] at h
    have e2 : S w = (S w - (3 : ℕ) • contract ψ₀ D (0, w)) + 3 * contract ψ₀ D (0, w) := by
      rw [nsmul_eq_mul]; push_cast; ring
    rw [e2]
    exact dvd_add h (dvd_mul_right _ _)
  set Δ : W → ℤ := fun w => S w / 3 with hΔdef
  have hSΔ : ∀ w, S w = 3 * Δ w := fun w => (Int.mul_ediv_cancel' (hS3 w)).symm
  have hcos : ∀ w, K w ≤ 8 + ind 1 (Δ w) - 2 * ind 4 (Δ w) + ind 9 (Δ w) ∧
      Δ w ^ 2 = ind 1 (Δ w) + 4 * ind 4 (Δ w) + 9 * ind 9 (Δ w) ∧
      |Δ w| = ind 1 (Δ w) + 2 * ind 4 (Δ w) + 3 * ind 9 (Δ w) ∧
      ind 1 (Δ w) + ind 4 (Δ w) + ind 9 (Δ w) ≤ 1 := by
    intro w
    obtain ⟨b1, b2, b3⟩ := sum_bounds (fibre ρ w) f hf
    rw [hP] at b2
    change |S w| ≤ K w at b1
    change K w ≤ ((9 : ℕ) : ℤ) at b2
    change (2 : ℤ) ∣ K w - S w at b3
    rw [hSΔ] at b1 b3
    rw [abs_le] at b1
    refine coset_arith (by linarith) (by linarith) (by exact_mod_cast b2) b3 ?_
    rintro (h | h)
    · exact coset_six hf hρ₀ hρ₁ hinj hline₀ hline₁ (hcong ψ₀ hψ₀ hρ₀) (hcong ψ₁ hψ₁ hρ₁)
        (hP w) (by change S w = 6; rw [hSΔ, h]; norm_num)
    · have h6 := coset_six hfn hρ₀ hρ₁ hinj hline₀ hline₁ (hcongn ψ₀ hψ₀ hρ₀)
        (hcongn ψ₁ hψ₁ hρ₁) (hP w) (by
          rw [sum_neg_distrib]; change -S w = 6; rw [hSΔ, h]; norm_num)
      simpa only [neg_sq] using h6
  -- the global sums
  have hk : ∑ w, K w = k := by
    rw [← hD.sum_abs]
    change ∑ w, ∑ x ∈ fibre ρ w, f x ^ 2 = _
    rw [sum_fibre]
    exact sum_congr rfl fun x _ => by
      rcases hf x with h | h | h <;> simp only [hfdef] at h ⊢ <;> rw [h] <;> norm_num
  have hQ : ∑ w, S w * S w = k + lam * 8 := by
    have h := hD.contract_sq ρ
    rw [hP] at h
    exact h
  have hsum : |∑ w, S w| = s := by
    have h1 : ∑ w, S w = ∑ x, f x := sum_fibre ρ f
    have h2 := hD.sum_sq
    rw [hcard] at h2
    push_cast at h2
    rw [← hs] at h2
    rw [h1, (sq_eq_sq_iff_abs_eq_abs _ _).1 h2, abs_of_nonneg (by positivity)]
  have hU : ∀ j, 0 ≤ ∑ w, ind j (Δ w) := fun j => sum_nonneg fun w _ => ind_nonneg _ _
  have hm' : ∑ w, ind 1 (Δ w) + ∑ w, ind 4 (Δ w) + ∑ w, ind 9 (Δ w) ≤ m := by
    have h := sum_le_sum fun w (_ : w ∈ univ) => (hcos w).2.2.2
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, hm] at h
    simpa using h
  have hq : ∑ w, S w * S w = ∑ w, (9 * ind 1 (Δ w) + 36 * ind 4 (Δ w) + 81 * ind 9 (Δ w)) :=
    sum_congr rfl fun w _ => by
      rw [hSΔ, show 3 * Δ w * (3 * Δ w) = 9 * Δ w ^ 2 by ring, (hcos w).2.1]
      ring
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hQ] at hq
  have hkb := sum_le_sum fun w (_ : w ∈ univ) => (hcos w).1
  rw [hk, sum_add_distrib, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, hm,
    ← mul_sum, nsmul_eq_mul] at hkb
  have hsb : |∑ w, S w| ≤ ∑ w, (3 * ind 1 (Δ w) + 6 * ind 4 (Δ w) + 9 * ind 9 (Δ w)) :=
    (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun w _ => by
      rw [hSΔ, abs_mul, (hcos w).2.2.1]
      norm_num
      ring))
  rw [hsum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hsb
  exact excluded_spec hex (hU 1) (hU 4) (hU 9) hm' (by linarith) (by linarith)
    (by linarith)

end Rule

/-! ### Rows given as data -/

section Data

variable {ms : List ℕ} {v : ℕ} {vs : List ℕ} [Fintype (Grp ms)]

/-- S8′ on a row given as data: the forms `a₀`, `a₁` (onto `ZMod 3`) and `vA` (`ρ`, onto
`W = Grp (v :: vs)`) of one map `Φ : Grp ms → ZMod 3 × ZMod 3 × W`, onto by `SurjCert`, hence
bijective (`|G| = 9 |W|`); its coordinates give `ρ` and the two classes, and bijectivity is
the separation on `ker ρ`. -/
theorem not_hasSDS_data {k i s : ℕ} {lam : ℤ} (a₀ a₁ : List ℕ) (vA P : List (List ℕ))
    (h : MapOk ms (3 :: 3 :: v :: vs) (a₀ :: a₁ :: vA))
    (hsurj : SurjCert ms (3 :: 3 :: v :: vs) (a₀ :: a₁ :: vA) P)
    (hn : (3 : ℤ) ^ 2 ∣ (k : ℤ) - lam) (hi : 0 < i) (hvs : ∀ d ∈ v :: vs, d ∣ 3 ^ i + 1)
    (hcard : ms.prod = 9 * (v :: vs).prod)
    (hs : (s : ℤ) ^ 2 = k + lam * (9 * ((v :: vs).prod : ℕ) - 1))
    (hex : excluded (v :: vs).prod k lam s = true) : ¬ HasSDS (Grp ms) k lam := by
  have hpos : ∀ d ∈ v :: vs, 0 < d := fun d hd => Nat.pos_of_dvd_of_pos (hvs d hd) (by positivity)
  let _ : Fintype (Grp (v :: vs)) := Grp.fintype _ hpos
  let _ : Fintype (Grp (3 :: 3 :: v :: vs)) := Grp.fintype _ fun d hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · norm_num
    rcases List.mem_cons.1 hd with rfl | hd
    · norm_num
    exact hpos d hd
  have hc (x : Grp (v :: vs)) : 3 ^ i • x = -x := by
    have := Grp.nsmul_eq_zero (N := 3 ^ i + 1) (v :: vs) hvs x
    rw [add_smul, one_smul] at this
    exact eq_neg_of_add_eq_zero_left this
  have hρ : MapOk ms (v :: vs) vA := h.2.2
  have h₀ : MapOk ms (3 :: v :: vs) (a₀ :: vA) := ⟨h.1, h.2.2⟩
  have h₁ : MapOk ms (3 :: v :: vs) (a₁ :: vA) := ⟨h.2.1, h.2.2⟩
  have hΦ : Function.Surjective (linMap ms (3 :: 3 :: v :: vs) (a₀ :: a₁ :: vA) h) :=
    linMap_surjective h hsurj
  have hΦi : Function.Injective (linMap ms (3 :: 3 :: v :: vs) (a₀ :: a₁ :: vA) h) :=
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hΦ, by
      rw [Grp.card_eq, Grp.card_eq, hcard]; simp only [List.prod_cons]; ring⟩).1
  have e : ∀ x, linMap ms (3 :: 3 :: v :: vs) (a₀ :: a₁ :: vA) h x =
      ((linMap ms (3 :: v :: vs) (a₀ :: vA) h₀ x).1,
        ((linMap ms (3 :: v :: vs) (a₁ :: vA) h₁ x).1, linMap ms (v :: vs) vA hρ x)) :=
    fun x => rfl
  have e₀ : ∀ x, linMap ms (3 :: v :: vs) (a₀ :: vA) h₀ x =
      ((linMap ms (3 :: v :: vs) (a₀ :: vA) h₀ x).1, linMap ms (v :: vs) vA hρ x) := fun x => rfl
  have e₁ : ∀ x, linMap ms (3 :: v :: vs) (a₁ :: vA) h₁ x =
      ((linMap ms (3 :: v :: vs) (a₁ :: vA) h₁ x).1, linMap ms (v :: vs) vA hρ x) := fun x => rfl
  refine not_hasSDS hn hi hc (linMap ms (v :: vs) vA hρ) (linMap ms (3 :: v :: vs) (a₀ :: vA) h₀)
    (linMap ms (3 :: v :: vs) (a₁ :: vA) h₁) ?_ ?_ (fun y => rfl) (fun y => rfl) ?_ ?_
    (Grp.card_eq _) (by rw [Grp.card_eq, hcard]) hs hex
  · rintro ⟨a, w⟩
    obtain ⟨x, hx⟩ := hΦ (a, (0, w))
    rw [e, Prod.mk.injEq, Prod.mk.injEq] at hx
    exact ⟨x, by rw [e₀, hx.1, hx.2.2]⟩
  · rintro ⟨a, w⟩
    obtain ⟨x, hx⟩ := hΦ (0, (a, w))
    rw [e, Prod.mk.injEq, Prod.mk.injEq] at hx
    exact ⟨x, by rw [e₁, hx.2.1, hx.2.2]⟩
  · intro w
    obtain ⟨x, hx⟩ := hΦ (0, (0, w))
    rw [e, Prod.mk.injEq, Prod.mk.injEq] at hx
    exact ⟨x, hx.2.2⟩
  · intro x hx h0 h1
    apply hΦi
    rw [e, map_zero, hx, h0, h1]
    rfl

end Data

end LineBudgets

end SignedDifferenceSets
