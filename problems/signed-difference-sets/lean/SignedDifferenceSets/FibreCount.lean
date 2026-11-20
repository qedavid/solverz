module

public import SignedDifferenceSets.FibreRules
public import SignedDifferenceSets.MaRows.Polys

/-!
# Parseval per fibre and the class count (F3's rule Z2 rows on `U = (ZMod 3)³`)

Multiplying the inversion formula by `f` and summing over a fibre `c` gives Parseval
`N Σ_{ρ x = c} f² = T(c)² + Σ_{j owned by c} r_j p^(2a) (p − 1)` (`parseval`): a class's `prim`
pairs with the coset sums only on its own coset, where it gives `−p^a η prim(h₀)`.

`false_of_count3`: `p = 3`, `m = 9`, `|ker ρ| = 27`, every class of order `3` (`r = 1`,
fibres of `ψ` with `9` elements), fibre sums `18` and `9` (one special fibre `c₀`). A plain fibre
owns only classes with `η = 1` (else a coset sum `12 > 9`), so `27 ∣ 18 + 9 N` (inversion
mod 27) and Parseval `27 k = 324 + 162 N ≤ 27²` leave `N = 1`. The special fibre owns at most
`4` (Parseval), and not `4`: then it has no zeros, so its coset sums are odd, but an owned class
puts `(9 + 9 η)/3 ∈ {0, 6}` on a coset. Every class has one owner: `J ≤ (|V| − 1) + 3`.
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets

namespace FibreBlock

variable {G V : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup V] [Fintype V]
  [DecidableEq V]

/-- A sum over the coset `h₀ + P`, as a filtered sum. -/
theorem sum_filter_coset {r p : ℕ} [NeZero (r * p)] (hr : 0 < r) (hp : 0 < p)
    (htf : ∀ x : V, p • x = 0 → x = 0) (g : ZMod (r * p) × V → ℤ) (h₀ : ZMod (r * p) × V) :
    ∑ z, (if p • (z - h₀) = 0 then g z else 0) = ∑ t ∈ range p, g (h₀ + t • pgen r p) := by
  have e : ∀ t ∈ range p, g (h₀ + t • pgen r p) =
      ∑ z, if z = h₀ + t • pgen r p then g z else 0 := fun t _ => by
    rw [sum_ite_eq']; simp
  rw [sum_congr rfl e, sum_comm]
  exact sum_congr rfl fun z _ => (sum_ite_coset hr hp htf h₀ z (g z)).symm

omit [Fintype V] [DecidableEq G] in
/-- Grouping a fibre of `ρ` by a class `ψ` over `ρ`. -/
theorem sum_fibre_mul {r p : ℕ} [NeZero (r * p)] [Fintype V] (ψ : G →+ ZMod (r * p) × V)
    (ρ : G →+ V) (hρ : ∀ y, (ψ y).2 = ρ y) (f : G → ℤ) (c : V) (P : ZMod (r * p) × V → ℤ) :
    ∑ x ∈ univ.filter (fun x => ρ x = c), f x * P (ψ x) =
      ∑ z, (if z.2 = c then icontract ψ f z * P z else 0) := by
  rw [← sum_filter, ← sum_fiberwise_of_maps_to (s := univ.filter fun x => ρ x = c)
    (t := univ.filter fun z : ZMod (r * p) × V => z.2 = c) (g := ψ)
    (fun x hx => by simp only [mem_filter, mem_univ, true_and] at hx ⊢; rw [hρ, hx])]
  refine sum_congr rfl fun z hz => ?_
  have hz' : z.2 = c := (mem_filter.1 hz).2
  have hset : (univ.filter fun x => ρ x = c).filter (fun x => ψ x = z) =
      univ.filter fun x => ψ x = z := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨by rw [← hρ, h, hz'], h⟩⟩
  rw [hset, icontract, sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]

/-- A class pairs with the coset sums of its own fibre only: `Σ_{z.2 = c} Y prim = p^(2a) (p − 1)`
when `c` owns it, else `0`. -/
theorem sum_mul_prim {r p a : ℕ} [NeZero (r * p)] (hr : 0 < r) (hp : 0 < p)
    (htf : ∀ x : V, p • x = 0 → x = 0) (Y : ZMod (r * p) × V → ℤ) (h₀ : ZMod (r * p) × V)
    {η : ℤ} (hη : η = 1 ∨ η = -1)
    (hY : ∀ z, prim r p Y z = (p : ℤ) ^ a *
      if p • (z - h₀) = 0 then η * (1 - p * if z = h₀ then 1 else 0) else 0) (c : V) :
    ∑ z, (if z.2 = c then Y z * prim r p Y z else 0) =
      if h₀.2 = c then (p : ℤ) ^ (2 * a) * (p - 1) else 0 := by
  split_ifs with hc
  · have e : ∀ z, (if z.2 = c then Y z * prim r p Y z else 0) =
        (p : ℤ) ^ a * η * ((if p • (z - h₀) = 0 then Y z else 0) -
          p * if z = h₀ then Y z else 0) := fun z => by
      rw [hY z]
      by_cases hz : p • (z - h₀) = 0
      · have h2 : z.2 = c := by
          rw [← hc]; exact sub_eq_zero.1 (htf _ (by
            have := congrArg Prod.snd hz; rwa [Prod.smul_snd, Prod.snd_sub] at this))
        rw [ite_eq_left h2, ite_eq_left hz, ite_eq_left hz]
        split_ifs <;> ring
      · rw [ite_eq_right hz, ite_eq_right hz,
          ite_eq_right (show ¬ z = h₀ from fun h => hz (by rw [h, sub_self, smul_zero]))]
        split_ifs <;> ring
    simp only [e, ← mul_sum, sum_sub_distrib]
    rw [sum_filter_coset hr hp htf, sum_ite_eq' univ h₀, ite_eq_left (mem_univ _)]
    have h0 := hY h₀
    rw [ite_eq_left (by rw [sub_self, smul_zero]), ite_eq_left rfl] at h0
    unfold prim cosetSum at h0
    have hηη : η * η = 1 := by rcases hη with rfl | rfl <;> norm_num
    linear_combination (-(p : ℤ) ^ a * η) * h0 + (p : ℤ) ^ (2 * a) * ((p : ℤ) - 1) * hηη
  · refine sum_eq_zero fun z _ => ?_
    split_ifs with hz
    · rw [prim_eq_zero_of_ne htf hY (by rw [hz]; exact Ne.symm hc), mul_zero]
    · rfl

omit [Fintype V] in
/-- Parseval on a fibre, from inversion and the block structure. -/
theorem parseval {p a J : ℕ} [Finite V] (hp : 0 < p) (cls : Fin J → Cls G V p) (ρ : G →+ V)
    (hρ : ∀ j y, ((cls j).ψ y).2 = ρ y) (hr : ∀ j, 0 < (cls j).r)
    (htf : ∀ x : V, p • x = 0 → x = 0) {N : ℤ}
    (hId : ∀ y, ρ y = 0 → bracket cls y = N * if y = 0 then 1 else 0) (f : G → ℤ)
    (h₀ : (j : Fin J) → ZMod ((cls j).r * p) × V) (η : Fin J → ℤ) (hη : ∀ j, η j = 1 ∨ η j = -1)
    (hY : ∀ j z, prim (cls j).r p (icontract (cls j).ψ f) z = (p : ℤ) ^ a *
      if p • (z - h₀ j) = 0 then η j * (1 - p * if z = h₀ j then 1 else 0) else 0) (c : V) :
    N * ∑ x ∈ univ.filter (fun x => ρ x = c), f x * f x = icontract ρ f c * icontract ρ f c +
      ∑ j, if (h₀ j).2 = c then ((cls j).r : ℤ) * ((p : ℤ) ^ (2 * a) * (p - 1)) else 0 := by
  have : Fintype V := Fintype.ofFinite V
  have hinv : ∀ x ∈ univ.filter (fun x => ρ x = c), N * (f x * f x) = f x * icontract ρ f c +
      ∑ j, ((cls j).r : ℤ) * (f x * prim (cls j).r p (icontract (cls j).ψ f) ((cls j).ψ x)) :=
    fun x hx => by
      have e := inversion hp cls ρ hρ hr htf hId f x
      rw [(mem_filter.1 hx).2] at e
      rw [mul_left_comm, e, mul_add, mul_sum]
      exact congrArg _ (sum_congr rfl fun j _ => by ring)
  rw [mul_sum, sum_congr rfl hinv, sum_add_distrib, ← sum_mul, sum_comm]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have : NeZero ((cls j).r * p) := ⟨Nat.mul_ne_zero (hr j).ne' hp.ne'⟩
  rw [← mul_sum, sum_fibre_mul (cls j).ψ ρ (hρ j) f c (prim (cls j).r p (icontract (cls j).ψ f)),
    sum_mul_prim (hr j) hp htf _ (h₀ j) (hη j) (hY j) c]
  split_ifs <;> ring

omit [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] in
/-- At `r = 1` the coset of `P` is the whole fibre: `p (w − z) = 0 ↔ w.2 = z.2`. -/
theorem psmul_sub_eq_zero_iff_one {r p : ℕ} (hr1 : r = 1) (htf : ∀ x : V, p • x = 0 → x = 0)
    (z w : ZMod (r * p) × V) : p • (w - z) = 0 ↔ w.2 = z.2 := by
  constructor
  · intro h
    have := congrArg Prod.snd h
    rw [Prod.smul_snd, Prod.snd_sub] at this
    exact sub_eq_zero.1 (htf _ this)
  · intro h
    refine Prod.ext ?_ ?_
    · change p • (w - z).1 = 0
      have hp0 : ((p : ℕ) : ZMod (r * p)) = 0 := by
        rw [ZMod.natCast_eq_zero_iff, hr1, one_mul]
      rw [nsmul_eq_mul, hp0, zero_mul]
    · change p • (w - z).2 = 0
      rw [Prod.snd_sub, h, sub_self, smul_zero]

omit [DecidableEq G] [Fintype V] in
/-- At `r = 1`, `cosetSum` is the fibre sum. -/
theorem cosetSum_one {r p : ℕ} [Finite V] [NeZero (r * p)] (hr1 : r = 1) (hp : 0 < p)
    (htf : ∀ x : V, p • x = 0 → x = 0) (ψ : G →+ ZMod (r * p) × V) (ρ : G →+ V)
    (hρ : ∀ y, (ψ y).2 = ρ y) (f : G → ℤ) (z : ZMod (r * p) × V) :
    cosetSum r p (icontract ψ f) z = icontract ρ f z.2 := by
  have : Fintype V := Fintype.ofFinite V
  unfold cosetSum
  rw [← sum_filter_coset (by omega) hp htf]
  have h1 := sum_fibre_mul ψ ρ hρ f z.2 (fun _ => 1)
  simp only [mul_one] at h1
  rw [icontract, h1]
  exact sum_congr rfl fun w _ => if_congr (psmul_sub_eq_zero_iff_one hr1 htf z w) rfl rfl

/-- The class count on `U = (ZMod 3)³` (rule Z2's rows): see the module doc. -/
theorem false_of_count3 {k i J : ℕ} {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D)
    (hn : (k : ℤ) - lam = (3 : ℕ) ^ (2 * 2)) (hi : 0 < i) (hc : ∀ x : V, 3 ^ i • x = -x)
    (cls : Fin J → Cls G V 3) (hr : ∀ j, (cls j).r = 1)
    (hψ : ∀ j, Function.Surjective (cls j).ψ) (ρ : G →+ V) (hρ : ∀ j y, ((cls j).ψ y).2 = ρ y)
    (hId : ∀ y, ρ y = 0 → bracket cls y = 27 * if y = 0 then 1 else 0)
    (hψc : ∀ j z, (fibre (cls j).ψ z).card = 9) (hρc : ∀ c, (fibre ρ c).card = 27)
    (c₀ : V) (hT : ∀ c, contract ρ D c = if c = c₀ then 9 else 18)
    (hJ : Fintype.card V + 2 < J) : False := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have htf := torsionFree_of_selfConj hi hc
  have hr0 : ∀ j, 0 < (cls j).r := fun j => by rw [hr j]; norm_num
  choose h₀ η hη hY using fun j => IsSDS.block_cls (a := 2) hD hn hi hc (cls j) (hr0 j)
    ((hr j) ▸ MaRows.cycloFactsP3R1) (hψ j)
  set f : G → ℤ := fun x => (D x : ℤ) with hf
  have hT' : ∀ c, icontract ρ f c = if c = c₀ then 9 else 18 := hT
  -- the class's coset sums on its fibre
  have hYat : ∀ j z, z.2 = (h₀ j).2 → 3 * icontract (cls j).ψ f z - icontract ρ f z.2 =
      9 * (η j * (1 - 3 * if z = h₀ j then 1 else 0)) := fun j z hz => by
    have : NeZero ((cls j).r * 3) := ⟨by rw [hr j]; norm_num⟩
    have e := hY j z
    rw [ite_eq_left ((psmul_sub_eq_zero_iff_one (hr j) htf _ _).2 hz)] at e
    unfold prim at e
    rw [cosetSum_one (hr j) (by norm_num) htf _ ρ (hρ j)] at e
    push_cast at e
    linarith
  have hbound : ∀ j z, |icontract (cls j).ψ f z| ≤ 9 := fun j z => by
    have := abs_contract_le (cls j).ψ D z
    rw [hψc j z] at this
    exact_mod_cast this
  -- Parseval with `27 k_c ≤ 27²`
  have hpars := parseval (a := 2) (by norm_num) cls ρ hρ hr0 htf hId f h₀ η hη hY
  have hle1 : ∀ x, f x * f x ≤ 1 := fun x => by simp only [hf]; cases D x <;> decide
  have hK : ∀ c, ∑ x ∈ univ.filter (fun x => ρ x = c), f x * f x ≤ 27 := fun c => by
    have := sum_le_sum (s := univ.filter fun x => ρ x = c) fun x _ => hle1 x
    rw [sum_const, nsmul_eq_mul, mul_one] at this
    change _ ≤ (((fibre ρ c).card : ℕ) : ℤ) at this
    rw [hρc c] at this
    exact_mod_cast this
  set own : V → Finset (Fin J) := fun c => univ.filter fun j => (h₀ j).2 = c with hown
  have hparsN : ∀ c, 27 * ∑ x ∈ univ.filter (fun x => ρ x = c), f x * f x =
      icontract ρ f c * icontract ρ f c + 162 * (own c).card := fun c => by
    rw [hpars c, card_eq_sum_ones, Nat.cast_sum, mul_sum, ← sum_filter]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [hr j]; norm_num
  -- a point of each fibre
  have hpt : ∀ c, ∃ x, ρ x = c := fun c => by
    have : 0 < (fibre ρ c).card := by rw [hρc]; norm_num
    obtain ⟨x, hx⟩ := card_pos.1 this
    exact ⟨x, (mem_filter.1 hx).2⟩
  -- plain fibres own exactly one class
  have hplain : ∀ c, c ≠ c₀ → (own c).card = 1 := by
    intro c hc0
    have hTc : icontract ρ f c = 18 := by rw [hT', ite_eq_right hc0]
    have hη1 : ∀ j ∈ own c, η j = 1 := fun j hj => by
      have hj' := (mem_filter.1 hj).2
      have e := hYat j (h₀ j) rfl
      rw [ite_eq_left rfl, hj', hTc] at e
      have hb := abs_le.1 (hbound j (h₀ j))
      rcases hη j with h | h
      · exact h
      · rw [h] at e; linarith [hb.2]
    obtain ⟨x, hx⟩ := hpt c
    have e := inversion (by norm_num) cls ρ hρ hr0 htf hId f x
    rw [hx, hTc] at e
    have hsum : ∑ j, ((cls j).r : ℤ) * prim (cls j).r 3 (icontract (cls j).ψ f) ((cls j).ψ x) =
        ∑ j ∈ own c, (9 - 27 * if (cls j).ψ x = h₀ j then (1 : ℤ) else 0) := by
      rw [← sum_filter_add_sum_filter_not univ (fun j => (h₀ j).2 = c)]
      rw [sum_eq_zero (s := univ.filter fun j => ¬ (h₀ j).2 = c) fun j hj => by
        rw [prim_eq_zero_of_ne htf (hY j) (by rw [hρ, hx]; exact Ne.symm (mem_filter.1 hj).2),
          mul_zero], add_zero]
      refine sum_congr rfl fun j hj => ?_
      have hj' := (mem_filter.1 hj).2
      have hrj : ((cls j).r : ℤ) = 1 := by exact_mod_cast hr j
      rw [hrj, one_mul, hY j, ite_eq_left ((psmul_sub_eq_zero_iff_one (hr j) htf
        _ _).2 (by rw [hρ, hx, hj'])), hη1 j hj]
      push_cast; ring
    have hcnt : ∑ j ∈ own c, (9 - 27 * if (cls j).ψ x = h₀ j then (1 : ℤ) else 0) =
        9 * (own c).card - 27 * ∑ j ∈ own c, (if (cls j).ψ x = h₀ j then (1 : ℤ) else 0) := by
      rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      ring
    rw [hsum, hcnt] at e
    have hle := hparsN c
    rw [hTc] at hle
    have hK0 := hK c
    omega
  -- the special fibre owns at most three
  have hspecial : (own c₀).card ≤ 3 := by
    have hTc : icontract ρ f c₀ = 9 := by rw [hT', ite_eq_left rfl]
    have hle := hparsN c₀
    rw [hTc] at hle
    have hK0 := hK c₀
    by_contra hgt
    have h4 : (own c₀).card = 4 := by omega
    have hfull : ∀ x, ρ x = c₀ → f x * f x = 1 := by
      have hsum27 : ∑ x ∈ univ.filter (fun x => ρ x = c₀), f x * f x = 27 := by
        rw [h4] at hle; push_cast at hle; linarith
      intro x hx
      by_contra hne
      have hlt : f x * f x < 1 := lt_of_le_of_ne (hle1 x) hne
      have := sum_lt_sum (s := univ.filter fun x => ρ x = c₀) (fun y _ => hle1 y)
        ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩, hlt⟩
      rw [hsum27, sum_const, nsmul_eq_mul, mul_one] at this
      change _ < (((fibre ρ c₀).card : ℕ) : ℤ) at this
      rw [hρc c₀] at this
      norm_num at this
    obtain ⟨j, hj⟩ : (own c₀).Nonempty := card_pos.1 (by omega)
    have hj' := (mem_filter.1 hj).2
    have : NeZero ((cls j).r * 3) := ⟨by rw [hr j]; norm_num⟩
    obtain ⟨z, hz⟩ : ∃ z, z = h₀ j + pgen (cls j).r 3 := ⟨_, rfl⟩
    have hz2 : z.2 = (h₀ j).2 := by rw [hz, add_pgen]
    have hzne : z ≠ h₀ j := fun h => by
      have h1 : 1 • pgen (K := V) (cls j).r 3 = 0 • pgen (cls j).r 3 := by
        rw [one_nsmul, zero_nsmul]
        rw [hz] at h
        exact add_eq_left.1 h
      exact absurd (nsmul_pgen_inj (hr0 j) (by norm_num) (by norm_num) h1) (by norm_num)
    have e := hYat j z hz2
    rw [ite_eq_right hzne, hz2, hj', hTc] at e
    -- `Y z` is odd: nine values `±1`
    have hev : Even (icontract (cls j).ψ f z - 9) := by
      have h9 := hψc j z
      have : icontract (cls j).ψ f z - 9 = ∑ x ∈ fibre (cls j).ψ z, (f x - 1) := by
        rw [sum_sub_distrib, sum_const, h9, icontract]
        simp [fibre]
      rw [this]
      refine Finset.even_sum _ fun x hx => ?_
      have hx2 : ρ x = c₀ := by
        rw [← hρ j, (mem_filter.1 hx).2, hz2, hj']
      have hfx : f x = 1 ∨ f x = -1 := by
        have := hfull x hx2
        simp only [hf] at this ⊢
        revert this
        cases D x <;> decide
      rcases hfx with h | h <;> rw [h]
      · exact ⟨0, by norm_num⟩
      · exact ⟨-1, by norm_num⟩
    obtain ⟨w, hw⟩ := hev
    rcases hη j with h | h <;> rw [h] at e <;> omega
  -- every class has one owner
  have hcount : ∑ c, (own c).card = J := by
    have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin J))) (t := (univ : Finset V))
      (f := fun j => (h₀ j).2) (fun j _ => mem_univ _)
    rw [card_univ, Fintype.card_fin] at this
    exact this.symm
  have hV1 : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨c₀⟩
  have hsplit := sum_erase_add univ (fun c => (own c).card) (mem_univ c₀)
  rw [hcount, sum_congr rfl fun c hc => hplain c (ne_of_mem_erase hc), sum_const,
    card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul, mul_one] at hsplit
  omega

end FibreBlock

end SignedDifferenceSets
