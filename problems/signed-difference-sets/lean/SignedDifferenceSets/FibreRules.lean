module

public import SignedDifferenceSets.FibreBlock
public import SignedDifferenceSets.Complement
public import SignedDifferenceSets.Rigid
public import SignedDifferenceSets.Square

/-!
# F3's rules B (pigeonhole) and M1 on the block structure (hand-over H130)

For an SDS with `k − λ = p^(2a)`, `ρ : G →+ V` (`V = G/U`, `p` self-conjugate on `V`) and the
classes `ψ_j : G →+ ZMod (r_j p) × V` over `ρ`, `IsSDS.block_cls` gives each class one point `h_j`
and one sign; its fibre `(h_j).2` owns the class.

**B** (`false_of_blocking`): when `p^(a+1)` divides the bracket on `ker ρ` (classes of a
quotient of order `p^(a+1)`), inversion mod `p^(a+1)` makes every fibre with `p^(a+1) ∤ t_c` own a
class with `r = 1`; distinct fibres own distinct classes, so there are at least `|V|` of them.

**M1** (`false_of_mass`, `p = 2`, `a ≥ 2`): let the fibre `c₀` of `X = 1 − D` have mass `m = 2^a`.
For a class it owns, `X`'s coset sums along `ψ_j` jump by `m` between `h_j` and `h_j + u`, so one
of them carries all of the fibre's mass: `ψ_j` is constant on the support `S` of `X` there. For a
class it does not own, `prim_j` vanishes on the fibre. Exact inversion then makes `D` constant on
`S` and `S + (x₂ − x₁) ⊆ S` for `x₁, x₂ ∈ S`, so the difference `x₂ − x₁ ≠ 0` occurs with weight
`κ² |S| = κ m ≥ m` in `X`'s autocorrelation, which is `μ = v − 2s + λ` (T-A7). `μ < m`: no SDS.
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets

namespace FibreBlock

variable {G V : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup V] [Fintype V]
  [DecidableEq V]

omit [DecidableEq G] in
/-- C3 along a surjective map, in the form `n [g = 0] + μ`. -/
theorem IsSDS.autocorr_contract {k : ℕ} {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D)
    {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] {ψ : G →+ H}
    (hψ : Function.Surjective ψ) (g : H) :
    ∑ z, contract ψ D z * contract ψ D (z + g) =
      (if g = 0 then (k : ℤ) - lam else 0) + lam * (fibre ψ 0).card := by
  by_cases hg : g = 0
  · subst hg
    simp only [add_zero, ite_true]
    rw [hD.contract_sq ψ]
    have h1 : 1 ≤ (fibre ψ 0).card := card_pos.2 ⟨0, by simp [fibre]⟩
    rw [Nat.cast_sub h1]
    push_cast
    ring
  · rw [hD.contract_autocorr ψ g hg, card_fibre hψ g, ite_eq_right hg, zero_add]

omit [Fintype V] [DecidableEq V] in
/-- `p` has no torsion on `V` when it is self-conjugate there. -/
theorem torsionFree_of_selfConj {p i : ℕ} (hi : 0 < i) (hc : ∀ x : V, p ^ i • x = -x) :
    ∀ x : V, p • x = 0 → x = 0 := fun x hx => by
  have h := hc x
  obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [hj, pow_succ, mul_smul, hx, smul_zero] at h
  exact neg_eq_zero.1 h.symm

omit [DecidableEq G] [Fintype V] in
/-- The block lemma for a class of an SDS. -/
theorem IsSDS.block_cls {p a k i : ℕ} {lam : ℤ} [Finite V] [hp : Fact p.Prime] {D : G → SignType}
    (hD : IsSDS k lam D) (hn : (k : ℤ) - lam = (p : ℤ) ^ (2 * a)) (hi : 0 < i)
    (hc : ∀ x : V, p ^ i • x = -x) (c : Cls G V p) (hr : 0 < c.r) (hcert : CycloFacts p c.r)
    (hψ : Function.Surjective c.ψ) :
    ∃ h₀ : ZMod (c.r * p) × V, ∃ η : ℤ, (η = 1 ∨ η = -1) ∧
      ∀ z, prim c.r p (icontract c.ψ fun x => (D x : ℤ)) z = (p : ℤ) ^ a *
        if p • (z - h₀) = 0 then η * (1 - p * if z = h₀ then 1 else 0) else 0 := by
  have : Fintype V := Fintype.ofFinite V
  have : NeZero (c.r * p) := ⟨Nat.mul_ne_zero hr.ne' hp.out.ne_zero⟩
  exact block hr hi hc hcert fun g => by
    have := IsSDS.autocorr_contract hD hψ g
    rw [hn] at this
    exact this

omit [Fintype V] in
/-- `prim` vanishes off the owning fibre. -/
theorem prim_eq_zero_of_ne {p a r : ℕ} {Y : ZMod (r * p) × V → ℤ} {h₀ : ZMod (r * p) × V}
    {η : ℤ} (htf : ∀ x : V, p • x = 0 → x = 0)
    (hY : ∀ z, prim r p Y z = (p : ℤ) ^ a *
      if p • (z - h₀) = 0 then η * (1 - p * if z = h₀ then 1 else 0) else 0)
    {z : ZMod (r * p) × V} (hz : z.2 ≠ h₀.2) : prim r p Y z = 0 := by
  rw [hY z, ite_eq_right fun h => hz ?_, mul_zero]
  have := htf _ (congrArg Prod.snd h)
  rw [Prod.snd_sub] at this
  exact sub_eq_zero.1 this

omit [DecidableEq G] in
/-- Rigid fibre sums: `t = b + ε q [c₀]` with `|V| b + ε q = Σ D` (`Rigid.eq_rigid`). -/
theorem IsSDS.rigid_fibres {q k : ℕ} {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D)
    {ρ : G →+ V} (hρ : Function.Surjective ρ) (hq : (k : ℤ) - lam = q * q) (hq0 : q ≠ 0)
    (hsc : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ q → ∃ i : ℕ, 0 < i ∧ ∀ x : V, p ^ i • x = -x)
    (hcop : IsCoprime (Fintype.card V : ℤ) q) (hV : 2 ≤ Fintype.card V) :
    ∃ b : ℤ, ∃ c₀ : V, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (∀ c, contract ρ D c = b + if c = c₀ then ε * q else 0) ∧
      (Fintype.card V : ℤ) * b + ε * q = ∑ x, (D x : ℤ) := by
  have ha : ∀ g, ∑ h, contract ρ D h * contract ρ D (h + g) =
      (if g = 0 then (q : ℤ) * q else 0) + lam * (fibre ρ 0).card := fun g => by
    rw [IsSDS.autocorr_contract hD hρ g, hq]
  have hq0' : (q : ℤ) ≠ 0 := by exact_mod_cast hq0
  obtain ⟨g, hg⟩ := Fintype.exists_ne_of_one_lt_card hV 0
  have hcong := Rigid.congr_mod_of_selfConj hq0' ha hsc hcop ⟨g, hg⟩
  obtain ⟨b, c₀, ε, hε, hb⟩ := Rigid.eq_rigid hq0' ha hcong hV
  refine ⟨b, c₀, ε, hε, hb, ?_⟩
  have hsum : ∑ c, contract ρ D c = ∑ x, (D x : ℤ) := sum_fibre ρ _
  rw [← hsum, sum_congr rfl fun c _ => hb c, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, sum_ite_eq' univ c₀ (fun _ => ε * (q : ℤ)), ite_eq_left (mem_univ c₀)]

omit [DecidableEq G] in
/-- Rule B as a pigeonhole: fibres with `p^(a+1) ∤ t_c` own distinct classes with `r = 1`. -/
theorem false_of_blocking {p a k i J : ℕ} {lam : ℤ} [hp : Fact p.Prime] {D : G → SignType}
    (hD : IsSDS k lam D) (hn : (k : ℤ) - lam = (p : ℤ) ^ (2 * a)) (hi : 0 < i)
    (hc : ∀ x : V, p ^ i • x = -x) (cls : Fin J → Cls G V p) (hr : ∀ j, 0 < (cls j).r)
    (hr1 : ∀ j, (cls j).r = 1 ∨ p ∣ (cls j).r) (hcert : ∀ j, CycloFacts p (cls j).r)
    (hψ : ∀ j, Function.Surjective (cls j).ψ) (ρ : G →+ V) (hρ : ∀ j y, ((cls j).ψ y).2 = ρ y)
    (hρs : Function.Surjective ρ) (hId : ∀ y, ρ y = 0 → (p : ℤ) ^ (a + 1) ∣ bracket cls y)
    (hcount : (univ.filter fun j => (cls j).r = 1).card < Fintype.card V)
    (ht : ∀ c, ¬ (p : ℤ) ^ (a + 1) ∣ contract ρ D c) : False := by
  have hp0 : 0 < p := hp.out.pos
  have htf := torsionFree_of_selfConj hi hc
  choose h₀ η hη hY using fun j =>
    IsSDS.block_cls hD hn hi hc (cls j) (hr j) (hcert j) (hψ j)
  -- every fibre owns a class with `r = 1`
  have hown : ∀ c, ∃ j, (cls j).r = 1 ∧ (h₀ j).2 = c := by
    intro c
    by_contra hcon
    push Not at hcon
    obtain ⟨x, rfl⟩ := hρs c
    have hdvd := dvd_inversion hp0 cls ρ hρ hr htf (N := (p : ℤ) ^ (a + 1)) hId
      (fun x => (D x : ℤ)) x
    have hterm : ∀ j, (p : ℤ) ^ (a + 1) ∣ ((cls j).r : ℤ) *
        prim (cls j).r p (icontract (cls j).ψ fun x => (D x : ℤ)) ((cls j).ψ x) := by
      intro j
      rcases hr1 j with h1 | ⟨s, hs⟩
      · rw [prim_eq_zero_of_ne htf (hY j) (by rw [hρ]; exact (hcon j h1).symm), mul_zero]
        exact dvd_zero _
      · have hs' : ((cls j).r : ℤ) = p * s := by exact_mod_cast hs
        rw [hY j, hs', pow_succ']
        exact mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _)
    have := (dvd_add_left (dvd_sum fun j _ => hterm j)).1 hdvd
    exact ht _ this
  choose f hf using hown
  have hinj : Set.InjOn f ↑(univ : Finset V) := fun c _ c' _ h => by
    rw [← (hf c).2, ← (hf c').2, h]
  have := card_le_card_of_injOn (t := univ.filter fun j => (cls j).r = 1) f
    (by intro c _; exact mem_filter.2 ⟨mem_univ _, (hf c).1⟩) hinj
  rw [card_univ] at this
  omega

omit [Fintype V] [DecidableEq V] in
/-- `prim` at `p = 2`: `Y z − Y (z + u)`. -/
theorem prim_two {r : ℕ} (Y : ZMod (r * 2) × V → ℤ) (z : ZMod (r * 2) × V) :
    prim r 2 Y z = Y z - Y (z + pgen r 2) := by
  unfold prim cosetSum
  rw [sum_range_succ, sum_range_one, zero_nsmul, add_zero, one_nsmul]
  push_cast
  ring

omit [Fintype V] in
/-- Rule M1 at `p = 2`: a fibre of `1 − D` of mass `m = 2^a ≥ 4` forces a difference of weight
`≥ m` in `1 − D`, so `μ = v − 2s + λ ≥ m`. -/
theorem false_of_mass {a k i J : ℕ} {lam : ℤ} [Finite V] {D : G → SignType} (hD : IsSDS k lam D)
    (hn : (k : ℤ) - lam = 2 ^ (2 * a)) (ha : 2 ≤ a) (hi : 0 < i) (hc : ∀ x : V, 2 ^ i • x = -x)
    (cls : Fin J → Cls G V 2) (hr : ∀ j, 0 < (cls j).r) (hcert : ∀ j, CycloFacts 2 (cls j).r)
    (hψ : ∀ j, Function.Surjective (cls j).ψ) (ρ : G →+ V) (hρ : ∀ j y, ((cls j).ψ y).2 = ρ y)
    {N : ℤ} (hN : N ≠ 0) (hId : ∀ y, ρ y = 0 → bracket cls y = N * if y = 0 then 1 else 0)
    (c₀ : V) (hT : ((fibre ρ c₀).card : ℤ) = contract ρ D c₀ + 2 ^ a)
    (hμ : (Fintype.card G : ℤ) - 2 * ∑ x, (D x : ℤ) + lam < 2 ^ a) : False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype V := Fintype.ofFinite V
  have htf := torsionFree_of_selfConj hi hc
  set m : ℤ := 2 ^ a with hm
  have hm4 : 4 ≤ m := by
    rw [hm]
    calc (4 : ℤ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
  obtain ⟨X, hX⟩ : ∃ X : G → ℤ, X = compl D := ⟨_, rfl⟩
  have hX0 : ∀ x, 0 ≤ X x := fun x => by
    rw [hX, compl_eq]; linarith [zInd_nonneg D x, nInd_nonneg D x]
  have hX2 : ∀ x, X x ≤ 2 := fun x => by
    rw [hX]; unfold compl; cases D x <;> decide
  -- the fibre's mass
  have hmass : ∑ x ∈ univ.filter (fun x => ρ x = c₀), X x = m := by
    simp only [hX, compl, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    change ((fibre ρ c₀).card : ℤ) - contract ρ D c₀ = m
    rw [hT]; ring
  choose h₀ η hη hY using fun j =>
    IsSDS.block_cls hD hn hi hc (cls j) (hr j) (hcert j) (hψ j)
  -- an owned class is constant on the support of `X` in the fibre
  have hconst : ∀ j, (h₀ j).2 = c₀ → ∃ w, ∀ x, ρ x = c₀ → X x ≠ 0 → (cls j).ψ x = w := by
    intro j hj
    have : NeZero ((cls j).r * 2) := ⟨by have := hr j; omega⟩
    set ψ := (cls j).ψ
    set u : ZMod ((cls j).r * 2) × V := pgen (cls j).r 2
    -- `X`'s coset sums
    have hXC : ∀ z, icontract ψ X z = (fibre ψ z).card - icontract ψ (fun x => (D x : ℤ)) z :=
      fun z => by
        simp only [icontract, hX, compl, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
        rfl
    have hjump : icontract ψ X (h₀ j + u) - icontract ψ X (h₀ j) = -(m * η j) := by
      rw [hXC, hXC, card_fibre (hψ j) (h₀ j + u), card_fibre (hψ j) (h₀ j)]
      have h1 := hY j (h₀ j)
      rw [prim_two, ite_eq_left (by rw [sub_self, smul_zero]), ite_eq_left rfl] at h1
      linear_combination h1
    have hXCnn : ∀ z, 0 ≤ icontract ψ X z := fun z => sum_nonneg fun x _ => hX0 x
    obtain ⟨w, hw2, hwm⟩ : ∃ w : ZMod ((cls j).r * 2) × V, w.2 = c₀ ∧ m ≤ icontract ψ X w := by
      rcases hη j with he | he <;> rw [he] at hjump
      · exact ⟨h₀ j, hj, by linarith [hXCnn (h₀ j + u)]⟩
      · refine ⟨h₀ j + u, ?_, by linarith [hXCnn (h₀ j)]⟩
        rw [Prod.snd_add, hj]
        simp [u, pgen]
    refine ⟨w, fun x hx hX1 => ?_⟩
    by_contra hne
    -- the fibre splits into `ψ = w` (mass `≥ m`) and the rest
    have hsub : univ.filter (fun x => ψ x = w) =
        (univ.filter fun x => ρ x = c₀).filter fun x => ψ x = w := by
      ext y
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro h; exact ⟨by rw [← hρ j, h, hw2], h⟩
      · exact fun h => h.2
    have hsplit := sum_filter_add_sum_filter_not (univ.filter fun x => ρ x = c₀)
      (fun x => ψ x = w) X
    have hrest : 0 < ∑ y ∈ (univ.filter fun x => ρ x = c₀).filter (fun x => ¬ ψ x = w), X y :=
      lt_of_lt_of_le (lt_of_le_of_ne (hX0 x) (Ne.symm hX1))
        (single_le_sum (fun y _ => hX0 y) (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hx⟩, hne⟩))
    have hw : icontract ψ X w = ∑ y ∈ (univ.filter fun x => ρ x = c₀).filter
        (fun x => ψ x = w), X y := by rw [icontract, hsub]
    linarith
  -- inversion: `D` is determined by the owned classes' values on the fibre
  have hdet : ∀ x y, ρ x = c₀ → ρ y = c₀ →
      (∀ j, (h₀ j).2 = c₀ → (cls j).ψ x = (cls j).ψ y) → D x = D y := by
    intro x y hx hy hxy
    have ex := inversion (by norm_num) cls ρ hρ hr htf hId (fun x => (D x : ℤ)) x
    have ey := inversion (by norm_num) cls ρ hρ hr htf hId (fun x => (D x : ℤ)) y
    have e : (N * (D x : ℤ)) = N * (D y : ℤ) := by
      rw [ex, ey, hx, hy]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : (h₀ j).2 = c₀
      · rw [hxy j hj]
      · rw [prim_eq_zero_of_ne htf (hY j) (by rw [hρ, hx]; exact Ne.symm hj),
          prim_eq_zero_of_ne htf (hY j) (by rw [hρ, hy]; exact Ne.symm hj)]
    have h' := mul_left_cancel₀ hN e
    generalize D x = u at h' ⊢
    generalize D y = w at h' ⊢
    revert h'
    cases u <;> cases w <;> decide
  choose w hw using hconst
  -- the support `S` of `X` in the fibre
  set S := univ.filter fun x => ρ x = c₀ ∧ X x ≠ 0 with hS
  have hSsum : ∑ x ∈ S, X x = m := by
    rw [← hmass, hS, ← filter_filter]
    exact sum_filter_ne_zero _
  obtain ⟨x₁, hx₁⟩ : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h, sum_empty] at hSsum
    linarith
  have hx₁' := (mem_filter.1 hx₁).2
  obtain ⟨x₂, hx₂, h12⟩ : ∃ x₂ ∈ S, x₂ ≠ x₁ := by
    by_contra h
    push Not at h
    have : S = {x₁} := eq_singleton_iff_unique_mem.2 ⟨hx₁, h⟩
    rw [this, sum_singleton] at hSsum
    linarith [hX2 x₁]
  have hx₂' := (mem_filter.1 hx₂).2
  set g := x₂ - x₁ with hg
  have hg0 : g ≠ 0 := sub_ne_zero.2 h12
  -- on `S`, `X = X x₁` and `S + g ⊆ S`
  have hval : ∀ z ∈ S, X z = X x₁ ∧ X (z + g) = X x₁ := by
    intro z hz
    have hz' := (mem_filter.1 hz).2
    have h1 : D z = D x₁ := hdet z x₁ hz'.1 hx₁'.1 fun j hj =>
      (hw j hj z hz'.1 hz'.2).trans (hw j hj x₁ hx₁'.1 hx₁'.2).symm
    have hρg : ρ (z + g) = c₀ := by rw [map_add, hg, map_sub, hz'.1, hx₂'.1, hx₁'.1]; abel
    have h2 : D (z + g) = D z := hdet (z + g) z hρg hz'.1 fun j hj => by
      rw [map_add, hg, map_sub, hw j hj x₂ hx₂'.1 hx₂'.2, hw j hj x₁ hx₁'.1 hx₁'.2, sub_self,
        add_zero]
    refine ⟨by simp only [hX, compl, h1], by simp only [hX, compl, h2, h1]⟩
  have hκ : ∑ x ∈ S, X x * X (x + g) = m * X x₁ := by
    rw [← hSsum, sum_mul]
    exact sum_congr rfl fun z hz => by rw [(hval z hz).1, (hval z hz).2]
  have hκ1 : 1 ≤ X x₁ := lt_of_le_of_ne (hX0 x₁) (Ne.symm hx₁'.2)
  have hlow : m ≤ pairCount X X g := by
    calc m ≤ m * X x₁ := by nlinarith
      _ = ∑ x ∈ S, X x * X (x + g) := hκ.symm
      _ ≤ ∑ x, X x * X (x + g) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun x _ _ => mul_nonneg (hX0 x) (hX0 _)
  have := hD.pairCount_compl hg0
  rw [← hX] at this
  linarith

end FibreBlock

end SignedDifferenceSets
