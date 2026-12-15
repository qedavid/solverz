module

public import SignedDifferenceSets.MaDescentFull
public import SignedDifferenceSets.Moments

/-!
# G6 angle A: edge splitting for a non-cyclic Sylow 2-subgroup (R76)

At Ma's edge (`4^a ∣ k − λ`, exponent of the Sylow 2-subgroup `2^j`, `j = u − a + 1`, `2`
self-conjugate mod the odd part) take `h` of order 2 in `2^(j−1) U` and the `m = 2^(a−1)` maps
`φ_W : G → ZMod 2^j × K` with `φ_W h = (2^(j−1), 0)`, one per kernel `W`. Ma's step
(`Ma.dvd_contract_sub`, `b = a`) gives `2^a ∣ Y_W(φ_W x + φ_W h) − Y_W(φ_W x)`; summed over `W`
with A1, `Σ_W ([φ_W t = 0] − [φ_W (t − h) = 0]) = m ([t = 0] − [t = h])`, it is
`m (D(x + h) − D(x))`, so `D(x + h) ≡ D(x)` mod 2 (`IsSDS.two_dvd_sub_of_edge`). Halving along
`G → G/⟨h⟩` then gives an SDS `(v/2, (k + λ)/4, λ/2)` (`hasSDS_half_of_parity`). `EdgeCert`
checks A1 per row as a permutation of kernel lists; a row dies when the halved row breaks
`k'² ≥ k' + λ'(v' − 1)` (E1, `EdgeCert.not_hasSDS_sq`) or has no SDS (E3, `EdgeCert.not_hasSDS`).
-/

@[expose] public section

namespace SignedDifferenceSets

open Ma

/-- A2: at the edge, `D(x + h) ≡ D(x)` mod 2, given A1 for the maps `φ`. -/
theorem IsSDS.two_dvd_sub_of_edge {G K : Type} [AddCommGroup G] [Fintype G] [AddCommGroup K]
    [Fintype K] [DecidableEq K] [DecidableEq G] {r i e b c m k n : ℕ} {lam : ℤ}
    [NeZero (r * 2)] (φ : Fin n → G →+ ZMod (r * 2) × K) (hφ : ∀ w, Function.Surjective (φ w))
    (hcard : Fintype.card G = c * Fintype.card (ZMod (r * 2) × K)) (hr : 0 < r) (hi : 0 < i)
    (hc : ∀ x : K, 2 ^ i • x = -x) (hn : (2 : ℤ) ^ e ∣ (k : ℤ) - lam) (hb : 2 * b ≤ e)
    (hcert : CycloFacts 2 r) (h : G) (hh : ∀ w, φ w h = ((r : ZMod (r * 2)), 0))
    (hm : 2 ^ b = 2 * m)
    (hid : ∀ t, ∑ w, ((if φ w t = 0 then 1 else 0) - (if φ w (t - h) = 0 then 1 else 0) : ℤ) =
      m * ((if t = 0 then 1 else 0) - (if t = h then 1 else 0)))
    {D : G → SignType} (hD : IsSDS k lam D) (x : G) :
    (2 : ℤ) ∣ D (x + h) - D x := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hY : ∀ w z, contract (φ w) D z = ∑ y, if φ w y = z then (D y : ℤ) else 0 := by
    intro w z
    rw [contract, Finset.sum_filter]
  have hterm : ∀ w, (2 : ℤ) ^ b ∣
      contract (φ w) D (φ w x + φ w h) - contract (φ w) D (φ w x) := by
    intro w
    have e1 : φ w x + φ w h = ((φ w x).1 + (r : ZMod (r * 2)), (φ w x).2) := by
      rw [hh w]
      ext <;> simp
    rw [e1]
    exact Ma.dvd_contract_sub (hφ w) hcard hr hi hc hn hb hcert hD (φ w x).1 (φ w x).2
  have hsum := Finset.dvd_sum (s := Finset.univ) fun w _ => hterm w
  have hS : ∑ w, (contract (φ w) D (φ w x + φ w h) - contract (φ w) D (φ w x)) =
      (m : ℤ) * ((D (x + h) : ℤ) - D x) := by
    have e2 : ∀ w, contract (φ w) D (φ w x + φ w h) - contract (φ w) D (φ w x) =
        -∑ y, (D y : ℤ) * ((if φ w (y - x) = 0 then 1 else 0) -
          (if φ w (y - x - h) = 0 then 1 else 0)) := by
      intro w
      rw [hY, hY, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have i1 : (φ w y = φ w x + φ w h) ↔ φ w (y - x - h) = 0 := by
        rw [map_sub, map_sub, sub_sub, sub_eq_zero]
      have i2 : (φ w y = φ w x) ↔ φ w (y - x) = 0 := by
        rw [map_sub, sub_eq_zero]
      by_cases a1 : φ w (y - x - h) = 0 <;> by_cases a2 : φ w (y - x) = 0
      · rw [ite_eq_left (i1.2 a1), ite_eq_left (i2.2 a2), ite_eq_left a1, ite_eq_left a2]
        ring
      · rw [ite_eq_left (i1.2 a1), ite_eq_right (mt i2.1 a2), ite_eq_left a1, ite_eq_right a2]
        ring
      · rw [ite_eq_right (mt i1.1 a1), ite_eq_left (i2.2 a2), ite_eq_right a1, ite_eq_left a2]
        ring
      · rw [ite_eq_right (mt i1.1 a1), ite_eq_right (mt i2.1 a2), ite_eq_right a1,
          ite_eq_right a2]
        ring
    rw [Finset.sum_congr rfl fun w _ => e2 w, Finset.sum_neg_distrib, Finset.sum_comm]
    have e3 : ∀ y, ∑ w, (D y : ℤ) * ((if φ w (y - x) = 0 then 1 else 0) -
        (if φ w (y - x - h) = 0 then 1 else 0)) =
        m * ((if y = x then (D y : ℤ) else 0) - (if y = x + h then (D y : ℤ) else 0)) := by
      intro y
      rw [← Finset.mul_sum, hid (y - x)]
      by_cases b1 : y = x <;> by_cases b2 : y = x + h
      · rw [ite_eq_left (sub_eq_zero.2 b1), ite_eq_left (sub_eq_iff_eq_add'.2 b2),
          ite_eq_left b1, ite_eq_left b2]
        ring
      · rw [ite_eq_left (sub_eq_zero.2 b1), ite_eq_right (mt sub_eq_iff_eq_add'.1 b2),
          ite_eq_left b1, ite_eq_right b2]
        ring
      · rw [ite_eq_right (mt sub_eq_zero.1 b1), ite_eq_left (sub_eq_iff_eq_add'.2 b2),
          ite_eq_right b1, ite_eq_left b2]
        ring
      · rw [ite_eq_right (mt sub_eq_zero.1 b1), ite_eq_right (mt sub_eq_iff_eq_add'.1 b2),
          ite_eq_right b1, ite_eq_right b2]
        ring
    rw [Finset.sum_congr rfl fun y _ => e3 y, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_eq_left]
    ring
  rw [hS] at hsum
  have hm0 : (m : ℤ) ≠ 0 := by
    have : 0 < 2 ^ b := pow_pos two_pos b
    omega
  have h2 : (m : ℤ) * 2 ∣ (m : ℤ) * ((D (x + h) : ℤ) - D x) := by
    have : ((2 : ℤ) ^ b) = (m : ℤ) * 2 := by exact_mod_cast (hm.trans (mul_comm 2 m))
    rwa [this] at hsum
  exact (mul_dvd_mul_iff_left hm0).1 h2

/-- Halving along `χ : G → H` with kernel `{0, h}` when `D(x + h) ≡ D(x)` mod 2: an SDS
`(v/2, (k + λ)/4, λ/2)` on `H`. -/
theorem hasSDS_half_of_parity {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H]
    [Fintype H] {k k' : ℕ} {lam lam' : ℤ} {χ : G →+ H}
    (hχ : Function.Surjective χ) (hcard : Fintype.card G = 2 * Fintype.card H) {h : G}
    (hh0 : h ≠ 0) (hχh : χ h = 0) {D : G → SignType} (hD : IsSDS k lam D)
    (hpar : ∀ x, (2 : ℤ) ∣ D (x + h) - D x) (hk' : 4 * (k' : ℤ) = k + lam)
    (hl' : 2 * lam' = lam) : HasSDS H k' lam' := by
  classical
  set W := contract χ D with hWdef
  have hfib : ∀ x : G, Finset.univ.filter (fun y => χ y = χ x) = {x, x + h} := by
    intro x
    symm
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> simp [map_add, hχh]
    · have h2 := card_fibre_eq hχ hcard (χ x)
      rw [fibre] at h2
      rw [h2, Finset.card_pair (fun e => hh0 (by simpa using e.symm))]
  have hW : ∀ x, W (χ x) = D x + D (x + h) := by
    intro x
    rw [hWdef, contract, hfib x, Finset.sum_pair (fun e => hh0 (by simpa using e.symm))]
  have hWeven : ∀ y, (2 : ℤ) ∣ W y := by
    intro y
    obtain ⟨x, rfl⟩ := hχ y
    obtain ⟨t, ht⟩ := hpar x
    exact ⟨D x + t, by rw [hW x]; linarith⟩
  have hWle : ∀ y, |W y| ≤ 2 := by
    intro y
    have := abs_contract_le χ D y
    rwa [card_fibre_eq hχ hcard, Nat.cast_ofNat] at this
  let Z : H → SignType := fun y => if 0 < W y then 1 else if W y < 0 then -1 else 0
  have hZ : ∀ y, 2 * (Z y : ℤ) = W y := by
    intro y
    obtain ⟨t, ht⟩ := hWeven y
    have hb := hWle y
    rw [abs_le] at hb
    have : t = -1 ∨ t = 0 ∨ t = 1 := by omega
    rcases this with rfl | rfl | rfl <;> simp [Z, ht]
  have hsqW := hD.contract_sq χ
  rw [← hWdef, card_fibre_eq hχ hcard] at hsqW
  refine ⟨Z, ?_, fun g hg => ?_⟩
  · have hsum : ∑ y, (Z y : ℤ) * (Z y : ℤ) = k' := by
      have h4 : 4 * ∑ y, (Z y : ℤ) * (Z y : ℤ) = 4 * (k' : ℤ) := by
        rw [Finset.mul_sum, hk']
        have : ∑ y, 4 * ((Z y : ℤ) * (Z y : ℤ)) = ∑ y, W y * W y :=
          Finset.sum_congr rfl fun y _ => by rw [← hZ y]; ring
        rw [this, hsqW]
        push_cast
        ring
      linarith
    have hcardZ : (((Finset.univ.filter fun y => Z y ≠ 0).card : ℕ) : ℤ) =
        ∑ y, (Z y : ℤ) * (Z y : ℤ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      cases Z y <;> simp
    exact_mod_cast hcardZ.trans hsum
  · have hac := hD.contract_autocorr χ g hg
    rw [← hWdef, card_fibre_eq hχ hcard] at hac
    have h4 : 4 * ∑ y, (Z y : ℤ) * (Z (y + g) : ℤ) = 4 * lam' := by
      rw [Finset.mul_sum]
      have : ∑ y, 4 * ((Z y : ℤ) * (Z (y + g) : ℤ)) = ∑ y, W y * W (y + g) :=
        Finset.sum_congr rfl fun y _ => by rw [← hZ y, ← hZ (y + g)]; ring
      rw [this, hac]
      push_cast
      linarith
    linarith

/-- C1 with `|s| ≤ k`: an SDS has `k + λ(v − 1) ≤ k²`. -/
theorem HasSDS.add_le_sq {H : Type} [AddCommGroup H] [Fintype H] {k : ℕ}
    {lam : ℤ} (hS : HasSDS H k lam) : (k : ℤ) + lam * (Fintype.card H - 1) ≤ (k : ℤ) ^ 2 := by
  classical
  obtain ⟨D, hD⟩ := hS
  have hsq := hD.sum_contract_sq (AddMonoidHom.id H) Function.surjective_id
    (c := 1) (by rw [one_mul])
  have habs : |∑ y, contract (AddMonoidHom.id H) D y| ≤ k :=
    (Finset.abs_sum_le_sum_abs _ _).trans (hD.sum_abs_contract_le _)
  have h0 : (0 : ℤ) ≤ k := by positivity
  rw [Nat.cast_one, one_mul] at hsq
  rw [← hsq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- One of the maps `φ_W` onto `ZMod (2r) × Grp ks`: forms `A`, preimages `P`, kernel `L`. -/
structure EdgeMap where
  A : List (List ℕ)
  P : List (List ℕ)
  L : List (List ℕ)
  deriving DecidableEq

/-- An edge certificate: `r = 2^(j−1)`, `2^i ≡ −1` on `Grp ks`, `b = a`, the element `h`, the
maps `φ_W` (`m = maps.length` of them), and the halving map onto `Grp ms'` (forms `B`,
preimages `Q`) with the halved row `(k', λ')`. -/
structure EdgeCert where
  r : ℕ
  i : ℕ
  b : ℕ
  ks : List ℕ
  h : List ℕ
  maps : List EdgeMap
  ms' : List ℕ
  k' : ℕ
  lam' : ℤ
  B : List (List ℕ)
  Q : List (List ℕ)
  deriving DecidableEq

/-- The per-map checks: a valid onto map sending `h` to `(r, 0)` whose kernel is the `m`
distinct elements of `L`. -/
def EdgeMap.Ok (ms ds : List ℕ) (r m : ℕ) (h : List ℕ) (M : EdgeMap) : Prop :=
  MapOk ms ds M.A ∧ SurjCert ms ds M.A M.P ∧ ModEqs ds (evalMap ms h ds M.A) [r] ∧
    (∀ x ∈ M.L, ModEqs ds (evalMap ms x ds M.A) []) ∧ M.L.length = m ∧
    (M.L.map (Grp.ofList ms)).Nodup

instance (ms ds : List ℕ) (r m : ℕ) (h : List ℕ) (M : EdgeMap) :
    Decidable (M.Ok ms ds r m h) := by
  unfold EdgeMap.Ok; infer_instance

/-- A1 as lists: the kernels and `m` copies of `h` are the kernels shifted by `h` and `m` zeros. -/
def EdgeCert.A1 (ms : List ℕ) (c : EdgeCert) : Prop :=
  List.Perm ((c.maps.flatMap fun M => M.L.map (Grp.ofList ms)) ++
      List.replicate c.maps.length (Grp.ofList ms c.h))
    ((c.maps.flatMap fun M => M.L.map fun x => Grp.ofList ms x + Grp.ofList ms c.h) ++
      List.replicate c.maps.length 0)

instance (ms : List ℕ) (c : EdgeCert) : Decidable (c.A1 ms) := by
  unfold EdgeCert.A1; infer_instance

/-- The edge certificate fits the row. -/
def EdgeCert.Ok (w : Row) (c : EdgeCert) : Prop :=
  0 < c.r ∧ 0 < c.i ∧ c.ks ≠ [] ∧ (∀ d ∈ c.ks, d ∣ 2 ^ c.i + 1) ∧ (2, c.r) ∈ MaRows.maPairs ∧
    (2 : ℤ) ^ (2 * c.b) ∣ (w.k : ℤ) - w.lam ∧ 2 ^ c.b = 2 * c.maps.length ∧
    w.ms.prod = c.maps.length * (c.r * 2 * c.ks.prod) ∧
    (∀ M ∈ c.maps, M.Ok w.ms (c.r * 2 :: c.ks) c.r c.maps.length c.h) ∧ c.A1 w.ms ∧
    MapOk w.ms c.ms' c.B ∧ SurjCert w.ms c.ms' c.B c.Q ∧ w.ms.prod = 2 * c.ms'.prod ∧
    ModEqs c.ms' (evalMap w.ms c.h c.ms' c.B) [] ∧ Grp.ofList w.ms c.h ≠ 0 ∧
    4 * (c.k' : ℤ) = w.k + w.lam ∧ 2 * c.lam' = w.lam

instance (w : Row) (c : EdgeCert) : Decidable (c.Ok w) := by
  unfold EdgeCert.Ok; infer_instance

/-- A list-checked kernel: `t` lies in it iff `φ t = 0`, and it counts each element once. -/
theorem count_kernel {G H : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup H]
    [Fintype H] [DecidableEq H] {φ : G →+ H} (hφ : Function.Surjective φ) {c : ℕ}
    (hcard : Fintype.card G = c * Fintype.card H) {L : List G} (hL : ∀ x ∈ L, φ x = 0)
    (hlen : L.length = c) (hnd : L.Nodup) (t : G) :
    L.count t = if φ t = 0 then 1 else 0 := by
  have hset : L.toFinset = fibre φ 0 := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · simp only [fibre, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hL x (List.mem_toFinset.1 hx)
    · rw [card_fibre_eq hφ hcard, List.toFinset_card_of_nodup hnd, hlen]
  have hmem : t ∈ L ↔ φ t = 0 := by
    rw [← List.mem_toFinset, hset]
    simp [fibre]
  by_cases ht : φ t = 0
  · rw [ite_eq_left ht]
    exact List.count_eq_one_of_mem hnd (hmem.2 ht)
  · rw [ite_eq_right ht]
    exact List.count_eq_zero_of_not_mem fun hm => ht (hmem.1 hm)

/-- E3 and E1 share this: an edge row with an SDS gives the halved row an SDS. -/
theorem EdgeCert.hasSDS_half {w : Row} {c : EdgeCert} (hok : c.Ok w)
    (inst : Fintype (Grp w.ms)) (inst' : Fintype (Grp c.ms'))
    (hS : @HasSDS (Grp w.ms) _ inst w.k w.lam) : @HasSDS (Grp c.ms') _ inst' c.k' c.lam' := by
  obtain ⟨hr, hi, hne, hks, hpair, hn, hm, hprod, hmaps, hA1, hmapB, hsurjB, hprodB, hBh, hh0,
    hk', hl'⟩ := hok
  obtain ⟨D, hD⟩ := hS
  obtain ⟨k₀, ks, hks0⟩ := List.exists_cons_of_ne_nil hne
  have : NeZero (c.r * 2) := ⟨(Nat.mul_pos hr two_pos).ne'⟩
  rw [hks0] at hks hprod hmaps
  let _ : Fintype (Grp (k₀ :: ks)) :=
    Grp.fintype _ fun d hd => Nat.pos_of_dvd_of_pos (hks d hd) (by positivity)
  set ds := c.r * 2 :: k₀ :: ks with hds
  have hmok : ∀ w' : Fin c.maps.length, c.maps[w'].Ok w.ms ds c.r c.maps.length c.h :=
    fun w' => hmaps _ (List.getElem_mem _)
  let φ : Fin c.maps.length → Grp w.ms →+ ZMod (c.r * 2) × Grp (k₀ :: ks) :=
    fun w' => linMap w.ms ds c.maps[w'].A (hmok w').1
  have hφ : ∀ w', Function.Surjective (φ w') := fun w' =>
    linMap_surjective (hmok w').1 (hmok w').2.1
  have hcard : Fintype.card (Grp w.ms) =
      c.maps.length * Fintype.card (ZMod (c.r * 2) × Grp (k₀ :: ks)) := by
    rw [Fintype.card_prod, ZMod.card, Grp.card_eq, Grp.card_eq, hprod, mul_assoc]
  have hconj (x : Grp (k₀ :: ks)) : 2 ^ c.i • x = -x := by
    have := Grp.nsmul_eq_zero (N := 2 ^ c.i + 1) (k₀ :: ks) hks x
    rw [add_smul, one_smul] at this
    exact eq_neg_of_add_eq_zero_left this
  set h := Grp.ofList w.ms c.h with hhdef
  have hh : ∀ w', φ w' h = ((c.r : ZMod (c.r * 2)), 0) := by
    intro w'
    change linMap w.ms ds _ _ (Grp.ofList w.ms c.h) = _
    rw [linMap_ofList, Grp.ofList_eq_of_modEqs _ _ _ (hmok w').2.2.1]
    exact Prod.ext rfl (Grp.ofList_nil _)
  have hcnt : ∀ (w' : Fin c.maps.length) (t : Grp w.ms),
      (c.maps[w'].L.map (Grp.ofList w.ms)).count t = if φ w' t = 0 then 1 else 0 := by
    intro w' t
    refine count_kernel (hφ w') hcard (fun x hx => ?_) ?_ (hmok w').2.2.2.2.2 t
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      change linMap w.ms ds _ _ (Grp.ofList w.ms y) = 0
      rw [linMap_ofList, Grp.ofList_eq_of_modEqs _ _ _ ((hmok w').2.2.2.1 y hy)]
      exact Grp.ofList_nil ds
    · rw [List.length_map, (hmok w').2.2.2.2.1]
  have e1 : ∀ (M : EdgeMap) (t : Grp w.ms), (M.L.map fun x => Grp.ofList w.ms x + h).count t =
      (M.L.map (Grp.ofList w.ms)).count (t - h) := by
    intro M t
    have hm : (M.L.map fun x => Grp.ofList w.ms x + h) =
        (M.L.map (Grp.ofList w.ms)).map (· + h) := by
      rw [List.map_map]
      rfl
    rw [hm]
    conv_lhs => rw [show t = (t - h) + h from (sub_add_cancel t h).symm]
    exact List.count_map_of_injective _ (· + h) (add_left_injective h) (t - h)
  have hid : ∀ t, ∑ w', ((if φ w' t = 0 then 1 else 0) -
      (if φ w' (t - h) = 0 then 1 else 0) : ℤ) =
      c.maps.length * ((if t = 0 then 1 else 0) - (if t = h then 1 else 0)) := by
    intro t
    have hp := hA1.count_eq t
    rw [List.count_append, List.count_append, List.count_flatMap, List.count_flatMap,
      List.count_replicate, List.count_replicate] at hp
    have hF : ∀ w' : Fin c.maps.length, ((if φ w' t = 0 then 1 else 0) -
        (if φ w' (t - h) = 0 then 1 else 0) : ℤ) =
        ((c.maps[w'].L.map (Grp.ofList w.ms)).count t : ℤ) -
          ((c.maps[w'].L.map fun x => Grp.ofList w.ms x + h).count t : ℤ) := by
      intro w'
      rw [e1, hcnt, hcnt]
      push_cast
      rfl
    rw [Finset.sum_congr rfl fun w' _ => hF w', Finset.sum_sub_distrib]
    simp only [Fin.getElem_fin]
    rw [Fin.sum_univ_fun_getElem c.maps fun M => ((M.L.map (Grp.ofList w.ms)).count t : ℤ),
      Fin.sum_univ_fun_getElem c.maps
        fun M => ((M.L.map fun x => Grp.ofList w.ms x + h).count t : ℤ)]
    have c1 : ∀ f : EdgeMap → List (Grp w.ms), (c.maps.map fun M => ((f M).count t : ℤ)).sum =
        (((c.maps.map (List.count t ∘ f)).sum : ℕ) : ℤ) := by
      intro f
      rw [Nat.cast_list_sum, List.map_map]
      rfl
    rw [c1 (fun M => M.L.map (Grp.ofList w.ms)),
      c1 (fun M => M.L.map fun x => Grp.ofList w.ms x + h)]
    simp only [beq_iff_eq] at hp
    have hp' := congrArg (Nat.cast : ℕ → ℤ) hp
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_ite, Nat.cast_ite, Nat.cast_zero] at hp'
    by_cases ht0 : t = 0 <;> by_cases hth : t = h
    · exact absurd (hth.symm.trans ht0) hh0
    · rw [ite_eq_right (fun e => hth e.symm), ite_eq_left ht0.symm] at hp'
      rw [ite_eq_left ht0, ite_eq_right hth]
      linarith
    · rw [ite_eq_left hth.symm, ite_eq_right (fun e => ht0 e.symm)] at hp'
      rw [ite_eq_right ht0, ite_eq_left hth]
      linarith
    · rw [ite_eq_right (fun e => hth e.symm), ite_eq_right (fun e => ht0 e.symm)] at hp'
      rw [ite_eq_right ht0, ite_eq_right hth]
      linarith
  have hpar := hD.two_dvd_sub_of_edge (e := 2 * c.b) (b := c.b) φ hφ hcard hr hi hconj hn
    le_rfl (MaRows.cycloFacts_of_mem_maPairs hpair) h hh hm hid
  let χ : Grp w.ms →+ Grp c.ms' := linMap w.ms c.ms' c.B hmapB
  have hχ : Function.Surjective χ := linMap_surjective hmapB hsurjB
  have hχh : χ h = 0 := by
    change linMap w.ms c.ms' c.B hmapB (Grp.ofList w.ms c.h) = 0
    rw [linMap_ofList, Grp.ofList_eq_of_modEqs _ _ _ hBh]
    exact Grp.ofList_nil _
  have hcard2 : Fintype.card (Grp w.ms) = 2 * Fintype.card (Grp c.ms') := by
    rw [Grp.card_eq, Grp.card_eq, hprodB]
  exact hasSDS_half_of_parity hχ hcard2 hh0 hχh hD hpar hk' hl'

/-- E1: the halved row breaks `k'² ≥ k' + λ'(v' − 1)`, so the edge row has no SDS. -/
theorem EdgeCert.not_hasSDS_sq {w : Row} {c : EdgeCert} (hok : c.Ok w)
    (hpos : ∀ m ∈ c.ms', 0 < m)
    (hsq : (c.k' : ℤ) ^ 2 < c.k' + c.lam' * ((c.ms'.prod : ℤ) - 1))
    (inst : Fintype (Grp w.ms)) : ¬ @HasSDS (Grp w.ms) _ inst w.k w.lam := by
  intro hS
  let inst' : Fintype (Grp c.ms') := Grp.fintype _ hpos
  have := (c.hasSDS_half hok inst inst' hS).add_le_sq
  rw [Grp.card_eq] at this
  linarith

/-- E3: the halved row has no SDS, so the edge row has none. -/
theorem EdgeCert.not_hasSDS {w : Row} {c : EdgeCert} (hok : c.Ok w)
    (inst' : Fintype (Grp c.ms')) (hred : ¬ @HasSDS (Grp c.ms') _ inst' c.k' c.lam')
    (inst : Fintype (Grp w.ms)) : ¬ @HasSDS (Grp w.ms) _ inst w.k w.lam :=
  fun hS => hred (c.hasSDS_half hok inst inst' hS)

end SignedDifferenceSets
