module

public import SignedDifferenceSets.TwoPowerSlices
public import SignedDifferenceSets.KleinTomography
public import SignedDifferenceSets.MaTower
public import SignedDifferenceSets.Complement
public import SignedDifferenceSets.TwoAdicJoin
public import SignedDifferenceSets.Symmetry

/-!
# SC2 (R89, target 3): the rule on a group

`Φ = (ψ, ε) : G → ℤ/2^(B+1) × Z₂^r` onto, fibres of size `c`, `n = 4^e`. The twists
`f_a(t) = Σ_{ψ x = t} (−1)^{a·ε x} D(x)` have autocorrelation `n·[i = 0] + μ`; halving
(`halve_ac`) gives the contraction `f t + f (t + K)` the same form and the difference
`f t − f (t + K)` a negacyclic autocorrelation `n·[i = 0]`, so `2^e` divides it
(`TwoPowerRing.two_pow_dvd_of_negacyclic`) and exactly one position carries `±2^e`
(`level_of_ac`). Hence (`false_of_sc2`): the contractions of `D` form a path in `lvl` from
`s = Σ D`; for each direction `a` exactly one slice `j < L = 2^B` is active; the slice
`(D̄(j, y), D̄(j + L, y))_y` has spectrum `0, ±2^e` and inverts by the Walsh table `S`
(`inversion`), so `PrefOK` (`sliceCheckP`) bounds its cost; the costs sum to at most
`|N| = (k − s)/2`
(the minus points). `rowCheck` then refutes every leaf. Rows: `not_hasSDS_of_sc2Row` on
`Grp ms` with `ψ`, `ε` linear forms onto, given by generators.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace TwoPowerSlices

open Finset KleinTomography

/-! ### Halving -/

theorem halve_ac {K : ℕ} {f : ℕ → ℤ} (hper : ∀ t, f (t + 2 * K) = f t) {σ : ℤ}
    (hσ : σ * σ = 1) (i : ℕ) :
    ∑ t ∈ range K, (f t + σ * f (t + K)) * (f (t + i) + σ * f (t + i + K)) =
      ∑ t ∈ range (2 * K), f t * f (t + i) +
        σ * ∑ t ∈ range (2 * K), f t * f (t + (i + K)) := by
  rw [two_mul, sum_range_add, sum_range_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  rw [show ∀ a b c d : ℤ, a + b + (c + d) = (a + c) + (b + d) from fun a b c d => by ring,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  have e1 : f (K + t + (i + K)) = f (t + i) := by
    rw [show K + t + (i + K) = t + i + 2 * K by ring, hper]
  rw [e1, show K + t = t + K by ring, show t + K + i = t + i + K by ring,
    show t + (i + K) = t + i + K by ring]
  linear_combination (f (t + K) * f (t + i + K)) * hσ

theorem level_of_ac {m e : ℕ} {f : ℕ → ℤ} {μ : ℤ} (hper : ∀ t, f (t + 2 * 2 ^ m) = f t)
    (hac : ∀ i < 2 * 2 ^ m, ∑ t ∈ range (2 * 2 ^ m), f t * f (t + i) =
      (if i = 0 then 4 ^ e else 0) + μ) :
    ∃ j0 < 2 ^ m, ∃ sg : ℤ, (sg = 1 ∨ sg = -1) ∧
      ∀ t < 2 ^ m, f t - f (t + 2 ^ m) = if t = j0 then sg * 2 ^ e else 0 := by
  set d : ℕ → ℤ := fun t => f t - f (t + 2 ^ m) with hd
  have hanti : ∀ t, d (t + 2 ^ m) = -d t := fun t => by
    simp only [hd]; rw [show t + 2 ^ m + 2 ^ m = t + 2 * 2 ^ m by ring, hper]; ring
  have hneg : ∀ i < 2 ^ m, ∑ u ∈ range (2 ^ m), d u * d (u + i) =
      if i = 0 then 4 ^ e else 0 := by
    intro i hi
    have h := halve_ac hper (σ := -1) (by norm_num) i
    have hne : i + 2 ^ m ≠ 0 := by positivity
    rw [hac i (by omega), hac (i + 2 ^ m) (by omega)] at h
    simp only [hne, ↓reduceIte] at h
    calc ∑ u ∈ range (2 ^ m), d u * d (u + i)
        = ∑ t ∈ range (2 ^ m), (f t + -1 * f (t + 2 ^ m)) *
            (f (t + i) + -1 * f (t + i + 2 ^ m)) :=
          sum_congr rfl fun t _ => by simp only [hd]; ring
      _ = _ := h
      _ = _ := by split_ifs <;> ring
  have hdvd := TwoPowerRing.two_pow_dvd_of_negacyclic hanti hneg
  have hs0 := hneg 0 (by positivity)
  simp only [add_zero, ite_true] at hs0
  obtain ⟨hcard, hvals⟩ := one_active (fun j _ => hdvd j) hs0
  obtain ⟨j0, hj0⟩ := card_eq_one.1 hcard
  have hmem : j0 ∈ (range (2 ^ m)).filter fun j => d j ≠ 0 := by
    rw [hj0]; exact mem_singleton_self _
  rw [mem_filter, mem_range] at hmem
  have hzero : ∀ t < 2 ^ m, t ≠ j0 → d t = 0 := fun t ht htj => by
    by_contra hne
    have : t ∈ (range (2 ^ m)).filter fun j => d j ≠ 0 := mem_filter.2 ⟨mem_range.2 ht, hne⟩
    rw [hj0, mem_singleton] at this; exact htj this
  rcases hvals j0 hmem.1 with h | h | h
  · exact absurd h hmem.2
  · refine ⟨j0, hmem.1, 1, Or.inl rfl, fun t ht => ?_⟩
    split_ifs with htj
    · subst htj; rw [one_mul]; exact h
    · exact hzero t ht htj
  · refine ⟨j0, hmem.1, -1, Or.inr rfl, fun t ht => ?_⟩
    split_ifs with htj
    · subst htj; rw [neg_one_mul]; exact h
    · exact hzero t ht htj

/-- `f`'s contractions: step `k + 1` folds period `2^(B−k+1)` to `2^(B−k)`. -/
def down (f : ℕ → ℤ) (B : ℕ) : ℕ → ℕ → ℤ
  | 0 => f
  | k + 1 => fun t => down f B k t + down f B k (t + 2 ^ (B - k))

theorem down_ac {f : ℕ → ℤ} {B e : ℕ} {μ : ℤ} (hper : ∀ t, f (t + 2 * 2 ^ B) = f t)
    (hac : ∀ i < 2 * 2 ^ B, ∑ t ∈ range (2 * 2 ^ B), f t * f (t + i) =
      (if i = 0 then 4 ^ e else 0) + μ) :
    ∀ k ≤ B, (∀ t, down f B k (t + 2 * 2 ^ (B - k)) = down f B k t) ∧
      ∃ μ' : ℤ, ∀ i < 2 * 2 ^ (B - k), ∑ t ∈ range (2 * 2 ^ (B - k)),
        down f B k t * down f B k (t + i) = (if i = 0 then 4 ^ e else 0) + μ'
  | 0, _ => ⟨by simpa [down] using hper, μ, by simpa [down] using hac⟩
  | k + 1, hk => by
    obtain ⟨hp, μ', hμ⟩ := down_ac hper hac k (by omega)
    have hK : 2 * 2 ^ (B - (k + 1)) = 2 ^ (B - k) := by
      rw [← pow_succ', show B - (k + 1) + 1 = B - k by omega]
    rw [hK]
    refine ⟨fun t => ?_, μ' + μ', fun i hi => ?_⟩
    · simp only [down]
      rw [show t + 2 ^ (B - k) + 2 ^ (B - k) = t + 2 * 2 ^ (B - k) by ring, hp]; ring
    · have h := halve_ac hp (σ := 1) (by norm_num) i
      simp only [one_mul] at h
      have hne : i + 2 ^ (B - k) ≠ 0 := by positivity
      rw [hμ i (by omega), hμ (i + 2 ^ (B - k)) (by omega)] at h
      simp only [hne, ↓reduceIte] at h
      simp only [down]
      rw [h]; ring

theorem down_sum {f : ℕ → ℤ} {B : ℕ} :
    ∀ k ≤ B + 1, ∑ t ∈ range (2 ^ (B + 1 - k)), down f B k t = ∑ t ∈ range (2 ^ (B + 1)), f t
  | 0, _ => by simp [down]
  | k + 1, hk => by
    rw [← down_sum k (by omega), show B + 1 - k = (B - k) + 1 by omega,
      show B + 1 - (k + 1) = B - k by omega, pow_succ, mul_two, sum_range_add]
    simp only [down, sum_add_distrib]
    congr 1
    exact sum_congr rfl fun t _ => by rw [add_comm]

/-! ### Points of `Z₂^r` -/

/-- `a · y` in `ZMod 2`. -/
def dotY {r : ℕ} (a y : Fin r → ZMod 2) : ZMod 2 := ((List.finRange r).map fun i => a i * y i).sum

theorem dotY_eq {r : ℕ} (a y : Fin r → ZMod 2) : dotY a y = ∑ i, a i * y i := by
  rw [dotY, Fin.sum_univ_def]

/-- The character `(−1)^(a·y)`. -/
def chi {r : ℕ} (a y : Fin r → ZMod 2) : ℤ := bitSign (dotY a y)

/-- `y ↦ a · y`. -/
def dotHom {r : ℕ} (a : Fin r → ZMod 2) : (Fin r → ZMod 2) →+ ZMod 2 :=
  AddMonoidHom.mk' (dotY a) fun x y => by
    simp only [dotY_eq, Pi.add_apply, mul_add, sum_add_distrib]

theorem bitSign_sum {ι : Type*} (s : Finset ι) (g : ι → ZMod 2) :
    bitSign (∑ i ∈ s, g i) = ∏ i ∈ s, bitSign (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bitSign]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, bitSign_add, ih]

theorem sum_chi {r : ℕ} (z : Fin r → ZMod 2) :
    ∑ a, chi a z = if z = 0 then (2 : ℤ) ^ r else 0 := by
  simp only [chi, dotY_eq, bitSign_sum]
  have h := Finset.prod_univ_sum (t := fun _ : Fin r => (univ : Finset (ZMod 2)))
    (f := fun i x => bitSign (x * z i))
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  have h2 : ∀ w : ZMod 2, ∑ x : ZMod 2, bitSign (x * w) = if w = 0 then 2 else 0 := by
    intro w; fin_cases w <;> decide
  simp only [h2]
  split_ifs with hz
  · subst hz; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
    have hi' : z i ≠ 0 := hi
    exact prod_eq_zero (mem_univ i) (by simp [hi'])

theorem chi_add {r : ℕ} (a y y' : Fin r → ZMod 2) : chi a (y + y') = chi a y * chi a y' := by
  simp only [chi, dotY_eq, Pi.add_apply, mul_add, sum_add_distrib, bitSign_add]

/-- The points of `Z₂^r`, by bits. -/
def ysOf : (r : ℕ) → List (Fin r → ZMod 2)
  | 0 => [Fin.elim0]
  | r + 1 => (ysOf r).flatMap fun y => [Fin.cons 0 y, Fin.cons 1 y]

theorem length_ysOf : ∀ r, (ysOf r).length = 2 ^ r
  | 0 => rfl
  | r + 1 => by
    simp only [ysOf, List.length_flatMap, List.length_cons, List.length_nil]
    rw [List.map_const', List.sum_replicate, length_ysOf r, smul_eq_mul, pow_succ]

theorem sum_ys {r : ℕ} (hnd : (ysOf r).Nodup) {M : Type*} [AddCommMonoid M]
    (g : (Fin r → ZMod 2) → M) : ((ysOf r).map g).sum = ∑ y, g y := by
  classical
  have hu : (ysOf r).toFinset = univ := eq_univ_of_card _ (by
    rw [List.toFinset_card_of_nodup hnd, length_ysOf]; simp)
  rw [← List.sum_toFinset g hnd, hu]

theorem countP_map {α : Type*} (w : α → ℤ) :
    ∀ l : List α, (l.map w).countP (· != 0) = (l.map fun a => if w a ≠ 0 then 1 else 0).sum
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, List.countP_cons, countP_map w l, List.map_cons, List.sum_cons]
    by_cases h : w a = 0 <;> simp [h, add_comm]

theorem cast_sum_toNat {α : Type*} (F : α → ℤ) :
    ∀ l : List α, (∀ x ∈ l, 0 ≤ F x) →
      (((l.map fun x => (F x).toNat).sum : ℕ) : ℤ) = (l.map F).sum
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [Int.toNat_of_nonneg (h a List.mem_cons_self),
      cast_sum_toNat F l fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-! ### The group -/

section Group

variable {G : Type*} [AddCommGroup G] [Fintype G] {r B : ℕ}

/-- `x ↦ (a · ε x)`. -/
def epsA (εs : Fin r → G →+ ZMod 2) (a : Fin r → ZMod 2) : G →+ ZMod 2 :=
  (dotHom a).comp (AddMonoidHom.pi εs)

/-- `Φ = (ψ, ε)`. -/
def phi (ψ : G →+ ZMod (2 ^ (B + 1))) (εs : Fin r → G →+ ZMod 2) :
    G →+ ZMod (2 ^ (B + 1)) × (Fin r → ZMod 2) :=
  ψ.prod (AddMonoidHom.pi εs)

/-- The twist `f_a` along `ψ`, read on `ℕ`. -/
def fA (ψ : G →+ ZMod (2 ^ (B + 1))) (εs : Fin r → G →+ ZMod 2) (D : G → SignType)
    (a : Fin r → ZMod 2) (t : ℕ) : ℤ :=
  twist (epsA εs a) ψ D (t : ZMod (2 ^ (B + 1)))

variable (ψ : G →+ ZMod (2 ^ (B + 1))) (εs : Fin r → G →+ ZMod 2) (D : G → SignType)

theorem fA_eq (a : Fin r → ZMod 2) (t : ℕ) :
    fA ψ εs D a t = ∑ y, chi a y * contract (phi ψ εs) D ((t : ZMod (2 ^ (B + 1))), y) := by
  unfold fA twist contract fibre
  rw [← sum_fiberwise (univ.filter fun x => ψ x = (t : ZMod (2 ^ (B + 1)))) (AddMonoidHom.pi εs)]
  refine sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum, filter_filter]
  refine sum_congr ?_ fun x hx => ?_
  · ext x; simp [phi, Prod.ext_iff]
  · rw [mem_filter] at hx
    have hy : AddMonoidHom.pi εs x = y := by simpa [phi] using congrArg Prod.snd hx.2
    simp only [epsA, AddMonoidHom.comp_apply, chi]
    rw [hy]; rfl

theorem inversion (y0 : Fin r → ZMod 2) (t : ℕ) :
    ∑ a, chi a y0 * fA ψ εs D a t =
      2 ^ r * contract (phi ψ εs) D ((t : ZMod (2 ^ (B + 1))), y0) := by
  simp only [fA_eq, Finset.mul_sum]
  rw [sum_comm]
  have hneg : ∀ y : Fin r → ZMod 2, y0 + y = 0 ↔ y = y0 := fun y => by
    rw [add_eq_zero_iff_neg_eq, show -y0 = y0 from funext fun i => ZMod.neg_eq_self_mod_two _,
      eq_comm]
  calc ∑ y, ∑ a, chi a y0 * (chi a y * contract (phi ψ εs) D ((t : ZMod (2 ^ (B + 1))), y))
      = ∑ y, (∑ a, chi a (y0 + y)) * contract (phi ψ εs) D ((t : ZMod (2 ^ (B + 1))), y) := by
        refine sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
        exact sum_congr rfl fun a _ => by rw [chi_add]; ring
    _ = _ := by
        simp only [sum_chi, hneg, ite_mul, zero_mul]
        rw [sum_ite_eq']; simp

theorem twist_epsA_zero (h : ZMod (2 ^ (B + 1))) :
    twist (epsA εs 0) ψ D h = contract ψ D h := by
  simp only [twist, contract, fibre]
  refine sum_congr rfl fun x _ => ?_
  have : epsA εs 0 x = 0 := by
    simp [epsA, dotHom, dotY_eq]
  rw [this]; simp [bitSign]

theorem chi_zero (y : Fin r → ZMod 2) : chi 0 y = 1 := by simp [chi, dotY_eq, bitSign]

theorem fA_period (a : Fin r → ZMod 2) (t : ℕ) :
    fA ψ εs D a (t + 2 * 2 ^ B) = fA ψ εs D a t := by
  simp only [fA]
  rw [show t + 2 * 2 ^ B = t + 2 ^ (B + 1) by ring, Nat.cast_add, ZMod.natCast_self, add_zero]

theorem fA_ac {k : ℕ} {lam : ℤ} (hD : IsSDS k lam D) (hΦ : Function.Surjective (phi ψ εs))
    {c : ℕ} (hcard : Fintype.card G = c * (2 ^ (B + 1) * 2 ^ r)) {e : ℕ}
    (hn : (k : ℤ) - lam = 4 ^ e) (a : Fin r → ZMod 2) :
    ∃ μ : ℤ, ∀ i < 2 * 2 ^ B, ∑ t ∈ range (2 * 2 ^ B),
      fA ψ εs D a t * fA ψ εs D a (t + i) = (if i = 0 then 4 ^ e else 0) + μ := by
  rw [← pow_succ']
  have hψ : Function.Surjective ψ := fun t => by
    obtain ⟨x, hx⟩ := hΦ (t, 0)
    exact ⟨x, by simpa [phi] using congrArg Prod.fst hx⟩
  have hconv : ∀ i, ∑ t ∈ range (2 ^ (B + 1)), fA ψ εs D a t * fA ψ εs D a (t + i) =
      ∑ h, twist (epsA εs a) ψ D h * twist (epsA εs a) ψ D (h + (i : ZMod (2 ^ (B + 1)))) := by
    intro i
    rw [TwoAdicJoin.sum_zmod]
    exact sum_congr rfl fun t _ => by simp only [fA, Nat.cast_add]
  have hi0 : ∀ i : ℕ, i < 2 ^ (B + 1) → (((i : ℕ) : ZMod (2 ^ (B + 1))) = 0 ↔ i = 0) :=
      fun i hi => by
    rw [ZMod.natCast_eq_zero_iff]
    exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h hi, fun h => h ▸ dvd_zero _⟩
  by_cases ha : a = 0
  · subst ha
    have hfib : ∀ h, (fibre ψ h).card = c * 2 ^ r := card_fibre_eq hψ (by
      rw [hcard, ZMod.card]; ring)
    have hc : 1 ≤ c * 2 ^ r := by
      rcases Nat.eq_zero_or_pos c with h | h
      · have := Fintype.card_pos (α := G); rw [hcard, h] at this; omega
      · exact Nat.one_le_iff_ne_zero.2 (by positivity)
    refine ⟨lam * (c * 2 ^ r : ℕ), fun i hi => ?_⟩
    rw [hconv]
    simp only [twist_epsA_zero]
    by_cases h0 : i = 0
    · subst h0
      simp only [Nat.cast_zero, add_zero, ite_true]
      rw [hD.contract_sq, hfib, Nat.cast_sub hc]
      push_cast; linear_combination hn
    · rw [hD.contract_autocorr ψ _ (by rw [Ne, hi0 i hi]; exact h0), hfib]
      simp only [h0, ↓reduceIte, zero_add]
  · obtain ⟨i0, hi0'⟩ : ∃ i0, a i0 = 1 := by
      obtain ⟨i0, h⟩ := Function.ne_iff.1 ha
      have h' : a i0 ≠ 0 := h
      exact ⟨i0, by revert h'; generalize a i0 = u; revert u; decide⟩
    obtain ⟨u, hu⟩ := hΦ (0, Pi.single i0 1)
    have hu1 : ψ u = 0 := by simpa [phi] using congrArg Prod.fst hu
    have hu2 : epsA εs a u = 1 := by
      have : AddMonoidHom.pi εs u = Pi.single i0 1 := by simpa [phi] using congrArg Prod.snd hu
      simp only [epsA, AddMonoidHom.comp_apply, this, dotHom, AddMonoidHom.mk'_apply, dotY_eq]
      rw [Finset.sum_eq_single i0 (fun b _ hb => by simp [hb]) (by simp)]
      simp [hi0']
    refine ⟨0, fun i hi => ?_⟩
    rw [hconv, twist_autocorr_of_isSDS hD _ ψ hu1 hu2, add_zero]
    simp only [hi0 i hi, hn]

theorem sum_neg_le {H : Type*} [AddCommGroup H]
    [Fintype H] [DecidableEq H] (Φ : G →+ H) :
    ∑ u, max (-contract Φ D u) 0 ≤ ∑ x, nInd D x := by
  rw [← sum_fiberwise univ Φ (nInd D)]
  refine sum_le_sum fun u _ => max_le ?_ (sum_nonneg fun x _ => nInd_nonneg D x)
  unfold contract
  rw [← sum_neg_distrib]
  refine sum_le_sum fun x _ => ?_
  unfold nInd; cases D x <;> simp

/-- SC2 on a group: no SDS when `PrefOK` and `rowCheck` hold. -/
theorem false_of_sc2 {k : ℕ} {lam : ℤ} (hD : IsSDS k lam D)
    (hΦ : Function.Surjective (phi ψ εs)) {c : ℕ}
    (hcard : Fintype.card G = c * (2 ^ (B + 1) * 2 ^ r)) {e : ℕ} (hn : (k : ℤ) - lam = 4 ^ e)
    {s0 : ℤ} (hs : ∑ x, (D x : ℤ) = s0) {NN : ℕ} (hNN : 2 * (NN : ℤ) = k - s0)
    (hnd : (ysOf r).Nodup) {S : List (List ℤ)}
    (hS : S = (ysOf r).map fun y => (ysOf r).map fun a => chi a y) {T : List (List ℕ)}
    (hsl : PrefOK (2 ^ r) c (2 ^ e) S T [])
    {p : ℤ} {Gl : List ℤ}
    (hrow : rowCheck T (2 ^ r) c (2 ^ e) s0 B NN p Gl = true) : False := by
  set f0 := fA ψ εs D 0 with hf0
  set Db : ℕ → (Fin r → ZMod 2) → ℤ :=
    fun t y => contract (phi ψ εs) D ((t : ZMod (2 ^ (B + 1))), y) with hDb
  have hf0Db : ∀ t, f0 t = ∑ y, Db t y := fun t => by
    rw [hf0, fA_eq]; simp only [chi_zero, one_mul, hDb]
  have hcard' : Fintype.card G = c * Fintype.card (ZMod (2 ^ (B + 1)) × (Fin r → ZMod 2)) := by
    rw [hcard]; simp [Fintype.card_prod, ZMod.card]
  have hDbc : ∀ t y, |Db t y| ≤ c := fun t y => by
    have := abs_contract_le (phi ψ εs) D ((t : ZMod (2 ^ (B + 1))), y)
    rwa [card_fibre_eq hΦ hcard'] at this
  have hlev : ∀ a, ∃ j0 < 2 ^ B, ∃ sg : ℤ, (sg = 1 ∨ sg = -1) ∧ ∀ t < 2 ^ B,
      fA ψ εs D a t - fA ψ εs D a (t + 2 ^ B) = if t = j0 then sg * 2 ^ e else 0 := by
    intro a
    obtain ⟨μ, hμ⟩ := fA_ac ψ εs D hD hΦ hcard hn a
    exact level_of_ac (fA_period ψ εs D a) hμ
  obtain ⟨μ0, hμ0⟩ := fA_ac ψ εs D hD hΦ hcard hn 0
  have hacd := down_ac (fA_period ψ εs D 0) hμ0
  set g : ℕ → ℕ → ℤ := fun l => down f0 B (B + 1 - l) with hg
  have hstep : ∀ l < B, LevelStep (2 ^ e) g l := by
    intro l hl
    have e1 : B + 1 - (l + 1) = B - l := by omega
    have e2 : B + 1 - l = (B - l) + 1 := by omega
    have e3 : B - (B - l) = l := by omega
    obtain ⟨hp, μ', hμ'⟩ := hacd (B - l) (by omega)
    rw [e3] at hp hμ'
    obtain ⟨j0, hj0, sg, hsg, hd⟩ := level_of_ac hp hμ'
    refine ⟨fun t _ => ?_, j0, hj0, sg, hsg, fun t ht => ?_⟩
    · simp only [hg, e1, e2, down, e3]
    · simp only [hg, e1]; exact hd t ht
  have h0 : g 0 0 = s0 := by
    have h := down_sum (f := f0) (B := B) (B + 1) le_rfl
    simp only [Nat.sub_self, pow_zero, sum_range_one] at h
    simp only [hg, Nat.sub_zero]
    rw [h, hf0, ← hs]
    simp only [fA]
    rw [← TwoAdicJoin.sum_zmod (fun h => twist (epsA εs 0) ψ D h)]
    simp only [twist_epsA_zero]
    exact sum_fiberwise univ ψ fun x => (D x : ℤ)
  have hgB : ∀ j, g B j = f0 j + f0 (j + 2 ^ B) := fun j => by
    simp only [hg, show B + 1 - B = 0 + 1 by omega, down, Nat.sub_zero]
  set pqs : ℕ → List (ℤ × ℤ) := fun j => (ysOf r).map fun y => (Db j y, Db (j + 2 ^ B) y)
    with hpqs
  set W : ℕ → List ℤ := fun j => (ysOf r).map fun a => fA ψ εs D a j - fA ψ εs D a (j + 2 ^ B)
    with hW
  set hh : ℕ → ℕ := fun j => (W j).countP (· != 0) with hhh
  set cost : ℕ → ℕ := fun j => (((pqs j).map (pairOf c)).map Prod.snd).sum with hcost
  have hpos2 : 0 < 2 ^ r := by positivity
  have hslice : ∀ j < 2 ^ B, tget T (((pqs j).map (pairOf c)).map Prod.fst).sum (hh j) ≤
      cost j := by
    intro j hj
    refine slice_le hpos2 hsl (fun x hx => ?_) (by simp [hW, length_ysOf])
      (by simp [hpqs, length_ysOf]) (fun pq hpq => ?_) ?_
    · simp only [hW, List.mem_map] at hx
      obtain ⟨a, -, rfl⟩ := hx
      obtain ⟨j0, -, sg, hsg, hd⟩ := hlev a
      rw [hd j hj]
      split_ifs
      · rcases hsg with rfl | rfl <;> simp
      · exact Or.inl rfl
    · simp only [hpqs, List.mem_map] at hpq
      obtain ⟨y, -, rfl⟩ := hpq
      exact ⟨hDbc _ _, hDbc _ _⟩
    · rw [hS, List.map_map, hpqs, List.map_map]
      refine List.map_congr_left fun y _ => ?_
      simp only [Function.comp_apply, colSum, hW, List.zipWith_map, List.zipWith_self]
      rw [sum_ys hnd (fun a => chi a y * (fA ψ εs D a j - fA ψ εs D a (j + 2 ^ B)))]
      simp only [mul_sub, sum_sub_distrib, inversion, hDb]
      push_cast; ring
  have hmass : ∀ j, ((((pqs j).map (pairOf c)).map Prod.fst).sum : ℤ) =
      2 * ((2 ^ r : ℕ) : ℤ) * c - g B j := by
    intro j
    simp only [hpqs, List.map_map, Function.comp_def, pairOf]
    rw [cast_sum_toNat _ _ (fun y _ => by
      have := abs_le.1 (hDbc j y); have := abs_le.1 (hDbc (j + 2 ^ B) y); linarith)]
    rw [sum_ys hnd (fun y => 2 * (c : ℤ) - Db j y - Db (j + 2 ^ B) y), hgB, hf0Db, hf0Db]
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hM : ∀ j < 2 ^ B, 0 ≤ 2 * ((2 ^ r : ℕ) : ℤ) * c - g B j := fun j _ => by
    rw [← hmass]; positivity
  have hT : ∀ j < 2 ^ B, tget T (2 * ((2 ^ r : ℕ) : ℤ) * c - g B j).toNat (hh j) ≤ cost j := by
    intro j hj
    rw [← hmass, Int.toNat_natCast]
    exact hslice j hj
  have hsumh : ∑ j ∈ range (2 ^ B), hh j = 2 ^ r := by
    have he : ∀ j, hh j = ∑ a : Fin r → ZMod 2,
        if fA ψ εs D a j - fA ψ εs D a (j + 2 ^ B) ≠ 0 then 1 else 0 := fun j => by
      simp only [hhh, hW]
      rw [countP_map, sum_ys hnd]
    simp only [he]
    rw [sum_comm]
    have he2 : ∀ a : Fin r → ZMod 2, ∑ j ∈ range (2 ^ B),
        (if fA ψ εs D a j - fA ψ εs D a (j + 2 ^ B) ≠ 0 then 1 else 0) = 1 := fun a => by
      obtain ⟨j0, hj0, sg, hsg, hd⟩ := hlev a
      have hsg0 : sg * 2 ^ e ≠ 0 := by rcases hsg with rfl | rfl <;> simp
      have hj' : ∀ j ∈ range (2 ^ B), (if fA ψ εs D a j - fA ψ εs D a (j + 2 ^ B) ≠ 0 then 1
          else 0) = if j = j0 then 1 else 0 := fun j hj => by
        rw [hd j (mem_range.1 hj)]; split_ifs <;> simp_all
      rw [sum_congr rfl hj', sum_ite_eq']
      simp [hj0]
    simp only [he2, sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hcostle : ∑ j ∈ range (2 ^ B), cost j ≤ NN := by
    have hA : ∀ j, (cost j : ℤ) = ∑ y, max (-Db j y) 0 + ∑ y, max (-Db (j + 2 ^ B) y) 0 := by
      intro j
      simp only [hcost, hpqs, List.map_map, Function.comp_def, pairOf]
      rw [cast_sum_toNat _ _ (fun y _ => by positivity), sum_ys hnd, ← sum_add_distrib]
    have hsum : ∑ j ∈ range (2 ^ B), (cost j : ℤ) =
        ∑ u, max (-contract (phi ψ εs) D u) 0 := by
      simp only [hA, sum_add_distrib]
      have hr : range (2 ^ (B + 1)) = range (2 ^ B + 2 ^ B) := by rw [pow_succ, mul_two]
      rw [Fintype.sum_prod_type, TwoAdicJoin.sum_zmod (fun t => ∑ y,
        max (-contract (phi ψ εs) D (t, y)) 0), hr, sum_range_add]
      simp only [hDb, Nat.cast_add]
      congr 1
      exact sum_congr rfl fun j _ => sum_congr rfl fun y _ => by
        rw [show ((j : ℕ) : ZMod (2 ^ (B + 1))) + ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))) =
          ((2 ^ B : ℕ) : ZMod (2 ^ (B + 1))) + ((j : ℕ) : ZMod (2 ^ (B + 1))) from add_comm _ _]
    have hneg := sum_neg_le D (phi ψ εs)
    have h2 := hD.two_sum_nInd
    rw [hs] at h2
    have : ((∑ j ∈ range (2 ^ B), cost j : ℕ) : ℤ) ≤ (NN : ℤ) := by push_cast; linarith
    exact_mod_cast this
  exact false_of_rowCheck hrow h0 hstep hM hT hsumh hcostle

end Group

/-! ### Rows -/

theorem phi_surjective {G : Type*} [AddCommGroup G] {r B : ℕ}
    (Φ : G →+ ZMod (2 ^ (B + 1)) × (Fin r → ZMod 2)) (x0 : G) (h0 : Φ x0 = (1, 0))
    (xs : Fin r → G) (hx : ∀ i, Φ (xs i) = (0, Pi.single i 1)) : Function.Surjective Φ := by
  rintro ⟨t, y⟩
  refine ⟨t.val • x0 + ∑ i, (y i).val • xs i, ?_⟩
  rw [map_add, map_nsmul, map_sum, h0]
  simp only [map_nsmul, hx]
  refine Prod.ext ?_ (funext fun j => ?_)
  · simp [Prod.fst_sum]
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, Pi.zero_apply, smul_zero, zero_add]
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp

/-- SC2 on `Grp ms`: `ψ = form aψ` onto `ℤ/2^(B+1)`, `εᵢ = form aεᵢ` into `ZMod 2`, with
`(ψ, ε)` hitting `(1, 0)` at `u0` and `(0, eᵢ)` at `usᵢ`; fibres of size `c`, `n = 4^e`,
`s0² = k + λ(v − 1)`, `2 |N| = k − s0`; no SDS when the slice table passes `PrefOK` and
every leaf fails (`rowCheck`). -/
theorem not_hasSDS_of_sc2Row {ms aψ u0 : List ℕ} {aε us : List (List ℕ)} {r B c k e NN : ℕ}
    {lam s0 : ℤ} {S : List (List ℤ)} {T : List (List ℕ)}
    (hFψ : FormOk (2 ^ (B + 1)) aψ ms) (hFε : ∀ i : Fin r, FormOk 2 (aε.getD i []) ms)
    (hprod : ms.prod = c * (2 ^ (B + 1) * 2 ^ r))
    (h0ψ : (dotL ms aψ u0 : ZMod (2 ^ (B + 1))) = 1)
    (h0ε : ∀ i : Fin r, (dotL ms (aε.getD i []) u0 : ZMod 2) = 0)
    (hxψ : ∀ i : Fin r, (dotL ms aψ (us.getD i []) : ZMod (2 ^ (B + 1))) = 0)
    (hxε : ∀ i j : Fin r, (dotL ms (aε.getD j []) (us.getD i []) : ZMod 2) =
      if j = i then 1 else 0)
    (hn : (k : ℤ) - lam = 4 ^ e) (hs0 : s0 * s0 = k + lam * ((ms.prod : ℤ) - 1))
    (hNN : 2 * (NN : ℤ) = k - s0) (hnd : (ysOf r).Nodup)
    (hS : S = (ysOf r).map fun y => (ysOf r).map fun a => chi a y)
    (hsl : PrefOK (2 ^ r) c (2 ^ e) S T [])
    {p : ℤ} {Gl : List ℤ}
    (hrow : rowCheck T (2 ^ r) c (2 ^ e) s0 B NN p Gl = true) (inst : Fintype (Grp ms)) :
    ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨D', hD', hsum⟩ := hD.exists_sum_eq (s := s0) (by rw [hs0, Grp.card_eq])
  set ψ := form (2 ^ (B + 1)) aψ ms hFψ
  set εs : Fin r → Grp ms →+ ZMod 2 := fun i => form 2 (aε.getD i []) ms (hFε i)
  have hΦ : Function.Surjective (phi ψ εs) := by
    refine phi_surjective _ (Grp.ofList ms u0) ?_ (fun i => Grp.ofList ms (us.getD i [])) ?_
    · refine Prod.ext ?_ (funext fun i => ?_)
      · simp only [phi, AddMonoidHom.prod_apply, ψ, form_ofList, h0ψ]
      · simp only [phi, AddMonoidHom.prod_apply, AddMonoidHom.pi_apply, εs, form_ofList, h0ε,
          Pi.zero_apply]
    · intro i
      refine Prod.ext ?_ (funext fun j => ?_)
      · simp only [phi, AddMonoidHom.prod_apply, ψ, form_ofList, hxψ]
      · simp only [phi, AddMonoidHom.prod_apply, AddMonoidHom.pi_apply, εs, form_ofList, hxε,
          Pi.single_apply]
  exact false_of_sc2 ψ εs D' hD' hΦ (by rw [Grp.card_eq, hprod]) hn hsum hNN hnd hS hsl hrow

end TwoPowerSlices

end SignedDifferenceSets
