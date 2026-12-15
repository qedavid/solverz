module

public import SignedDifferenceSets.ChannelMultiplierPow
public import SignedDifferenceSets.IntegerChannel
public import SignedDifferenceSets.CosetSearch
public import SignedDifferenceSets.MultiplierWitt

/-!
# Arasu–Ma 2001 in SDS form on `ZMod (p w)` (A1 of R86)

Let `D` be an SDS on `ZMod m`, `m = p w`, `p` an odd prime prime to `w`, `n = k − λ = p^e` with
`n / p ≡ 3 (mod 4)`, and `t` a primitive root mod `p` with `t ≡ 1 (mod w)`. Write
`U = {p z = 0}` (order `p`) and `V = {w z = 0}` (order `w`).

* (S1, `exists_twist_rel`) C82 (`IsSDS.exists_channel_twist`, `b = 0`, `s = w`, `φ = id`,
  `T = t⁻¹`) gives `χ_(u t)(D) = ε ζ^(u k') χ_u(D)` at every `u` with `w u ≠ 0`.
* (S2/S3, `exists_fixed_translate`) a translate kills the `U`-part of `k'`; `ε = −1`, or a twist
  `δ ≠ 0` in `V` (`(p − 1) δ = 0` by iterating at `u = 1`) seen as `−1` on a class of
  `4`-torsion, would give `n = p (A² + B²)` (`IntegerChannel.sign_pos`); so a translate `f` has
  `f (t x) = f x` (`IntegerChannel.fixed_of_rel`).
* (S4, `exists_flat_x0`) on `ZMod p × ZMod w` (`crt`, the CRT map built from `K`) `f` is `A` off
  `i = 0` and `A + X₀` at `i = 0`; `X₀ = F(0, ·) − F(1, ·)` has `|X₀| ≤ 2` and autocorrelation
  `n [g = 0]` on `ZMod w`.
* (S5, `false_of_x0`) C9 (`exists_translate_fixed_of_autocorr'`) fixes a translate of `X₀`
  by `p`; `x0Check`, the coset search of `CosetSearch.lean` with values `|x| ≤ 2`, `Σ x² = n` and
  zero correlation (`valSearch0`, no `Σ |x|` or `maxMarked` leaf checks), finds none.

* (count, `two_mul_sub_le`) the shift `(1, 0)` gives `p Σ A² + 2 Σ A X₀ = λ`, `A = F(1, ·)`;
  for `p ≥ 10` each point adds at least `2 X₀² − 2`, so `λ ≥ 2 n − 2 w`.

`not_hasSDS_of_a1Row` (search) and `not_hasSDS_of_a1CountRow` (count) close a row whose
`A1Row` / `A1CountRow` holds by `decide +kernel`.
Source: K. T. Arasu, S. L. Ma, J. Algebraic Combin. 14 (2001), Lemma 3.2, Thm 3.1; R86 Finding 3.
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets

namespace ArasuMa

open CosetSearch OrbitSearch

/-! ### The search for `X₀` -/

/-- `CosetSearch.valSearch` with the leaf demands `Σ u = ST`, `Σ x² = QN` only (no `Σ |x|` or
`maxMarked` checks) and target correlation `0`. -/
def valSearch0 (Ws : List (List (List ℕ))) (C QN ST : ℕ) :
    List (ℕ × ℕ) → ℕ → List ℕ → ℕ → ℕ → Bool
  | [], _, pre, su, sq => !(Nat.beq su ST && Nat.beq sq QN) || leafKilledN Ws 0 C pre.reverse
  | (_, z) :: cls, rem, pre, su, sq =>
    allNat (fun u => !keepN C QN ST z rem su sq u ||
        valSearch0 Ws C QN ST cls (Nat.sub rem z) (u :: pre) (Nat.add su (Nat.mul z u))
          (Nat.add sq (Nat.mul z (Nat.mul (ndist C u) (ndist C u)))))
      (spanN C ST z rem su).1 (spanN C ST z rem su).2

theorem valSearch0_cons (Ws : List (List (List ℕ))) (C QN ST : ℕ) (r z : ℕ)
    (cls : List (ℕ × ℕ)) (rem : ℕ) (pre : List ℕ) (su sq : ℕ) :
    valSearch0 Ws C QN ST ((r, z) :: cls) rem pre su sq =
      allNat (fun u => !keepN C QN ST z rem su sq u ||
          valSearch0 Ws C QN ST cls (rem - z) (u :: pre) (su + z * u)
            (sq + z * (ndist C u * ndist C u)))
        (spanN C ST z rem su).1 (spanN C ST z rem su).2 := rfl

/-- `valSearch_sound` without the `Σ |x|` and `maxMarked` demands. -/
theorem valSearch0_sound {Ws : List (List (List ℕ))} {C QN ST : ℕ} (τ : ℕ → ℤ) :
    ∀ (cls : List (ℕ × ℕ)) (rem : ℕ) (pre : List ℕ) (su sq : ℕ),
      valSearch0 Ws C QN ST cls rem pre su sq = true →
      rem = wsumN (fun _ => 1) cls → (∀ cz ∈ cls, |τ cz.1| ≤ C) →
      su + wsumN (fun r => shiftVal C (τ r)) cls = ST →
      sq + wsumN (fun r => (τ r).natAbs * (τ r).natAbs) cls = QN →
      leafKilled Ws 0 (unshift C (pre.reverse ++ cls.map fun cz => shiftVal C (τ cz.1))) = true
  | [], _, pre, su, sq, h, _, _, hs, hq => by
    simp only [wsumN, add_zero] at hs hq
    have hl : (Nat.beq su ST && Nat.beq sq QN) = true := by
      simp only [Bool.and_eq_true, Nat.beq_eq]
      exact ⟨hs, hq⟩
    simp only [valSearch0, hl, Bool.not_true, Bool.false_or] at h
    simpa using leafKilled_of_leafKilledN h
  | (r, z) :: cls, rem, pre, su, sq, h, hr, hc, hs, hq => by
    simp only [List.mem_cons, forall_eq_or_imp] at hc
    simp only [wsumN, mul_one] at hr hs hq
    have hnd := ndist_shiftVal hc.1
    have hu2 := shiftVal_le hc.1
    have hW := wsumN_shift_le τ cls hc.2
    have hcs := rest_cs τ cls hc.2
    have hR : rem - z = wsumN (fun _ => 1) cls := by omega
    have e1 : ST - (su + z * shiftVal C (τ r)) = wsumN (fun r => shiftVal C (τ r)) cls := by
      omega
    have e2 : QN - (sq + z * ((τ r).natAbs * (τ r).natAbs)) =
        wsumN (fun r => (τ r).natAbs * (τ r).natAbs) cls := by
      omega
    have hkeep : keepN C QN ST z rem su sq (shiftVal C (τ r)) = true := by
      simp only [keepN_eq, Bool.and_eq_true, Nat.ble_eq, hnd, hR, e1, e2]
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, hcs⟩
    have hspan : (spanN C ST z rem su).1 ≤ shiftVal C (τ r) ∧
        shiftVal C (τ r) < (spanN C ST z rem su).1 + (spanN C ST z rem su).2 := by
      rw [spanN_eq]
      split_ifs with hz
      · exact ⟨Nat.zero_le _, by omega⟩
      · have hz' : 0 < z := Nat.pos_of_ne_zero hz
        have h1 : (ST - su - 2 * C * (rem - z) + z - 1) / z ≤ shiftVal C (τ r) := by
          refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hz').2 ?_)
          have e : (shiftVal C (τ r)).succ * z = z * shiftVal C (τ r) + z := by
            rw [Nat.succ_mul, Nat.mul_comm]
          rw [e, hR]
          omega
        have h2 : shiftVal C (τ r) ≤ (ST - su) / z := by
          rw [Nat.le_div_iff_mul_le hz', mul_comm]
          omega
        dsimp only
        exact ⟨h1, by omega⟩
    simp only [valSearch0_cons, allNat_iff] at h
    have hx := h _ hspan.1 hspan.2
    rw [hkeep, Bool.not_true, Bool.false_or] at hx
    have ih := valSearch0_sound τ cls _ _ _ _ hx hR hc.2 (by omega) (by rw [hnd]; omega)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.map_cons]
      using ih

/-- The coset search for an `X₀`: `true` when no `f` on `0, …, v − 1` constant on the cycles of
`t` has `|f| ≤ 2`, `Σ f = s`, `Σ f² = n` and correlation `0` at every shift (`x0Check_sound`). -/
def x0Check (v : ℕ) (add : ℕ → ℕ → ℕ) (n t : ℕ) (s : ℤ) : Bool :=
  cycLabelsOK v add t &&
    valSearch0 (shiftWs v add t) 2 n (s + 2 * v).toNat (sortedCls v add t)
      (wsumN (fun _ => 1) (sortedCls v add t)) [] 0 0

/-- `x0Check` on `ZMod w`. -/
def x0Search (w n t : ℕ) (s : ℤ) : Bool :=
  x0Check w (fun a b => (a + b) % w) n t s

/-- `x0Check` is `true` only if no `f` on `0, …, v − 1` fixed by `t` (through `mulIdx`) has
`|f| ≤ 2`, `Σ f = s`, `Σ f² = n` and correlation `0` at every shift `0 < g < v`. -/
theorem x0Check_sound {v : ℕ} {add : ℕ → ℕ → ℕ} {n t : ℕ} {s : ℤ}
    (h : x0Check v add n t s = true) (f : ℕ → ℤ) (hb : ∀ y < v, |f y| ≤ 2)
    (hinv : ∀ y < v, f (mulIdx add y t t) = f y) (hs : ∑ y ∈ range v, f y = s)
    (hq : ∑ y ∈ range v, f y * f y = n)
    (hadd : ∀ y g, y < v → g < v → add y g < v)
    (hcorr : ∀ g, 0 < g → g < v → ∑ y ∈ range v, f y * f (add y g) = 0) :
    False := by
  simp only [x0Check, Bool.and_eq_true] at h
  obtain ⟨hl, hv⟩ := h
  have hlab := labelsOK_spec (f := f) hl hinv
  have hperm : (sortedCls v add t).Perm (classes v (cycLab v add t) (cycDist v add t)) :=
    perm_sortBySize _
  have hw (F : ℤ → ℤ) :
      wsum (fun r => F (f r)) (sortedCls v add t) = ∑ y ∈ range v, F (f y) := by
    rw [wsum_perm _ hperm, sum_range_eq_wsum hlab F]
  have hkeys : (classes v (cycLab v add t) (cycDist v add t)).map Prod.fst =
      roots v (cycDist v add t) := by
    simp [classes, List.map_map, Function.comp_def]
  have hrs : ((sortedCls v add t).map Prod.fst).Perm (roots v (cycDist v add t)) := by
    rw [← hkeys]
    exact hperm.map Prod.fst
  have hnodup : ((sortedCls v add t).map Prod.fst).Nodup :=
    hrs.nodup_iff.2 (List.nodup_range.filter _)
  have hroot : ∀ y < v, cycLab v add t y ∈ (sortedCls v add t).map Prod.fst := fun y hy =>
    hrs.mem_iff.2 (by
      simp only [roots, List.mem_filter, List.mem_range, beq_iff_eq]
      exact ⟨(hlab y hy).1, (hlab y hy).2.1⟩)
  have hlt : ∀ cz ∈ sortedCls v add t, cz.1 < v := fun cz hcz => by
    have h := hrs.mem_iff.1 (List.mem_map_of_mem (f := Prod.fst) hcz)
    simp only [roots, List.mem_filter, List.mem_range] at h
    exact h.1
  have hb' : ∀ cz ∈ sortedCls v add t, |f cz.1| ≤ (2 : ℕ) := fun cz hcz => by
    exact_mod_cast hb _ (hlt cz hcz)
  have hv1 : wsum (fun _ => 1) (sortedCls v add t) = v := by
    rw [hw fun _ => 1]
    simp
  have hsu : wsumN (fun r => shiftVal 2 (f r)) (sortedCls v add t) = (s + 2 * v).toNat := by
    have e : (wsumN (fun r => shiftVal 2 (f r)) (sortedCls v add t) : ℤ) = s + 2 * v := by
      rw [natCast_wsumN_shift f _ hb', hv1, ← hs, hw fun x => x]
      push_cast
      ring
    rw [← e, Int.toNat_natCast]
  have hsq : wsumN (fun r => (f r).natAbs * (f r).natAbs) (sortedCls v add t) = n := by
    have e : (wsumN (fun r => (f r).natAbs * (f r).natAbs) (sortedCls v add t) : ℤ) = n := by
      rw [natCast_wsumN_sq, ← hq]
      exact hw fun x => x * x
    exact_mod_cast e
  have hk := valSearch0_sound f _ _ [] 0 0 hv rfl hb' (by rw [zero_add, hsu])
    (by rw [zero_add, hsq])
  have hsl : unshift 2 ([].reverse ++ (sortedCls v add t).map fun cz => shiftVal 2 (f cz.1)) =
      ((sortedCls v add t).map Prod.fst).map f := by
    simp only [unshift, List.reverse_nil, List.nil_append, List.map_map]
    refine List.map_congr_left fun cz hcz => ?_
    simp only [Function.comp_apply]
    rw [natCast_shiftVal (hb' cz hcz)]
    ring
  rw [hsl] at hk
  simp only [leafKilled, shiftWs, List.any_eq_true, List.mem_map, bne_iff_ne, ne_eq] at hk
  obtain ⟨_, ⟨g, hgm, rfl⟩, hne⟩ := hk
  have hgv : g < v ∧ g ≠ 0 := by
    simp only [roots, List.mem_filter, List.mem_range, bne_iff_ne, ne_eq] at hgm
    exact ⟨hgm.1.1, hgm.2⟩
  apply hne
  rw [corrW_weights hnodup hroot (fun y hy => hroot _ (hadd y g hy hgv.1)) f]
  refine Eq.trans ?_ (hcorr g (Nat.pos_of_ne_zero hgv.2) hgv.1)
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.mem_range] at hy
  rw [← (hlab y hy).2.2, ← (hlab _ (hadd y g hy hgv.1)).2.2]

section Group

variable {H : Type*} [AddCommGroup H] [Fintype H] [Indexed H]

/-- If `x0Check` holds on `H`'s numbers, no `a : H → ℤ` fixed by `x ↦ t x` has `|a| ≤ 2`,
`Σ a² = n`, correlation `0` off `0` and `Σ a = s`. -/
theorem false_of_x0Check {n t : ℕ} {s : ℤ}
    (h : x0Check (Indexed.size H) (Indexed.addIdx H) n t s = true) {a : H → ℤ}
    (hb : ∀ x, |a x| ≤ 2) (hq : ∑ x, a x * a x = n)
    (hc : ∀ g, g ≠ 0 → ∑ x, a x * a (x + g) = 0)
    (ht : ∀ x, a (t • x) = a x) (hs : ∑ x, a x = s) : False := by
  classical
  let f : ℕ → ℤ := fun y =>
    if hy : y < Indexed.size H then a (Indexed.equiv.symm ⟨y, hy⟩) else 0
  have hfe (x : H) : f (Indexed.equiv x) = a x := by simp [f]
  have hsurj (y : ℕ) (hy : y < Indexed.size H) : ∃ x : H, (Indexed.equiv x : ℕ) = y :=
    ⟨Indexed.equiv.symm ⟨y, hy⟩, by simp⟩
  have hsum (F : ℤ → ℤ) : ∑ y ∈ Finset.range (Indexed.size H), F (f y) = ∑ x, F (a x) := by
    rw [← sum_equiv (G := H) fun y => F (f y)]
    simp only [hfe]
  refine x0Check_sound h f (fun y hy => ?_) (fun y hy => ?_) ?_ ?_ (fun y g hy hg => ?_)
    (fun g hg0 hg => ?_)
  · obtain ⟨x, rfl⟩ := hsurj y hy
    rw [hfe]
    exact hb x
  · obtain ⟨x, rfl⟩ := hsurj y hy
    rw [← Indexed.equiv_nsmul x t t le_rfl, hfe, hfe, ht]
  · rw [← hs]
    exact hsum fun x => x
  · rw [hsum fun x => x * x]
    exact hq
  · obtain ⟨x, rfl⟩ := hsurj y hy
    obtain ⟨x', rfl⟩ := hsurj g hg
    rw [← Indexed.equiv_add]
    exact (Indexed.equiv _).isLt
  · obtain ⟨gH, rfl⟩ := hsurj g hg
    have hne : gH ≠ 0 := by
      rintro rfl
      rw [Indexed.equiv_zero] at hg0
      omega
    rw [← hc gH hne,
      ← sum_equiv (G := H) fun y => f y * f (Indexed.addIdx H y (Indexed.equiv gH))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Indexed.equiv_add, hfe, hfe]

end Group

/-! ### Small facts on `ZMod (p w)` -/

section Cyclic

variable {m : ℕ} [NeZero m]

theorem contract_id (D : ZMod m → SignType) (x : ZMod m) :
    contract (AddMonoidHom.id (ZMod m)) D x = D x := by
  simp [contract, Finset.filter_eq']

theorem chi_const_mul (u : ZMod m) (ε : ℤ) (g : ZMod m → ℤ) :
    Descent.chi u (fun x => ε * g x) = ε * Descent.chi u g := by
  simp only [Descent.chi, Int.cast_mul, Finset.mul_sum]
  exact sum_congr rfl fun x _ => by ring

/-- A `w`-periodic function has `χ_u = 0` when `w u ≠ 0`. -/
theorem chi_eq_zero_of_periodic {w : ℕ} {C : ZMod m → ℤ} (hC : ∀ x, C (x + w) = C x)
    {u : ZMod m} (hu : (w : ZMod m) * u ≠ 0) : Descent.chi u C = 0 := by
  have h := FieldDescent.chi_translate u (w : ZMod m) C
  simp only [hC] at h
  have hne : (ZMod.stdAddChar (u * -(w : ZMod m)) : ℂ) ≠ 1 := by
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := m)), Ne,
      ZMod.injective_stdAddChar.eq_iff]
    intro h0
    apply hu
    linear_combination -h0
  have h2 : (1 - (ZMod.stdAddChar (u * -(w : ZMod m)) : ℂ)) * Descent.chi u C = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd (sub_eq_zero.1 h3).symm hne
  · exact h3

/-- `U · V = 0`. -/
theorem mul_eq_zero_of_UV {p w : ℕ} (hm : m = p * w) (hp : 0 < p) (hw : 0 < w)
    {a b : ZMod m} (ha : (p : ZMod m) * a = 0) (hb : (w : ZMod m) * b = 0) : a * b = 0 := by
  have hm' : m = w * p := by rw [hm, mul_comm]
  have ea := IntegerChannel.eq_natCast_mul hm' hp ha
  have eb := IntegerChannel.eq_natCast_mul hm hw hb
  have hwp : (w : ZMod m) * (p : ZMod m) = 0 := by
    rw [← Nat.cast_mul, ← hm', ZMod.natCast_self]
  rw [ea, eb]
  linear_combination ((a.val / w : ℕ) : ZMod m) * ((b.val / p : ℕ) : ZMod m) * hwp

theorem stdAddChar_eq_neg_one {x : ZMod m} (h2 : 2 * x = 0) (h0 : x ≠ 0) :
    (ZMod.stdAddChar x : ℂ) = -1 := by
  have hsq : (ZMod.stdAddChar x : ℂ) * ZMod.stdAddChar x = 1 := by
    rw [← AddChar.map_add_eq_mul, ← two_mul, h2, AddChar.map_zero_eq_one]
  have hne : (ZMod.stdAddChar x : ℂ) ≠ 1 := by
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := m)), Ne,
      ZMod.injective_stdAddChar.eq_iff]
    exact h0
  rcases mul_self_eq_one_iff.1 hsq with h | h
  · exact absurd h hne
  · exact h

omit [NeZero m] in
theorem natCast_ne_zero_of_lt {w : ℕ} (hw : 0 < w) (hwm : w < m) : (w : ZMod m) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact absurd (Nat.le_of_dvd hw h) (by omega)

/-! ### S1: the twist from C82 -/

/-- **S1.** C82 at `b = 0`, `s = w`, `φ = id`, `T = t⁻¹` (`t' t = 1`, `t' ≡ 1 mod w`, so the
Kronecker condition for `n = p^e` holds at `q = p` with `a = 1`): `χ_(u t)(D) = ε ζ^(u k') χ_u(D)`
at every `u` with `w u ≠ 0`. -/
theorem exists_twist_rel {k : ℕ} {lam : ℤ} {D : ZMod m → SignType} (hD : IsSDS k lam D)
    {p w e : ℕ} [hpF : Fact p.Prime] (hm : m = p * w) (hpw : Nat.Coprime p w)
    (hn : (k : ℤ) - lam = ((p ^ e : ℕ) : ℤ)) {t t' : ℕ} (htt : (t' : ZMod m) * t = 1)
    (ht'w : t' % w = 1 % w) :
    ∃ (k' : ZMod m) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ ∀ u : ZMod m, (w : ZMod m) * u ≠ 0 →
      Descent.chi (u * (t : ZMod m)) (fun x => (D x : ℤ)) =
        ε * ZMod.stdAddChar (u * k') * Descent.chi u (fun x => (D x : ℤ)) := by
  have hp := hpF.out
  let T : (ZMod m)ˣ := ⟨t', t, htt, by rw [mul_comm]; exact htt⟩
  have hn0 : 0 < (k : ℤ) - lam := by
    rw [hn]
    exact_mod_cast pow_pos hp.pos e
  have hnw : Nat.Coprime ((k : ℤ) - lam).toNat w := by
    rw [hn, Int.toNat_natCast]
    exact hpw.pow_left e
  obtain ⟨k', ε, hε, C, hC, h⟩ := hD.exists_channel_twist (p := p) (b := 0) (w := w) (c := 1)
    (s := w) hm (by rw [pow_zero, one_mul]) (AddMonoidHom.id _) (fun x => ⟨x, rfl⟩)
    (by rw [ZMod.card, one_mul]) hn0 hnw T (fun q hq hqd => by
      rw [hn] at hqd
      have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).1
        (hq.dvd_of_dvd_pow (Int.natCast_dvd_natCast.1 hqd))
      rw [hqp]
      refine ⟨1, 0, by rw [pow_one, hm]; exact dvd_mul_right _ _, ?_⟩
      have hmq : m / p ^ 1 = w := by rw [pow_one, hm, Nat.mul_div_cancel_left _ hp.pos]
      have hwm : w ∣ m := by rw [hm]; exact dvd_mul_left _ _
      rw [hmq, pow_zero]
      change (t' : ZMod m).val % w = 1 % w
      rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ hwm, ht'w])
  refine ⟨k', ε, hε, fun u hu => ?_⟩
  have h1 : Descent.chi u (fun x => (D ((T : ZMod m) * x) : ℤ)) =
      Descent.chi (u * (t : ZMod m)) (fun x => (D x : ℤ)) :=
    KroneckerDescent.chi_comp_mul u T (fun x => (D x : ℤ))
  have h2 : (fun x => (D ((T : ZMod m) * x) : ℤ)) =
      fun x => ε * (D (x + -k') : ℤ) + C x := by
    funext x
    have := h x
    simp only [contract_id] at this
    rw [this, sub_eq_add_neg]
  have h3 := FieldDescent.chi_translate u (-k') (fun y => (D y : ℤ))
  beta_reduce at h3
  rw [neg_neg] at h3
  rw [← h1, h2, IntegerChannel.chi_add, chi_const_mul, chi_eq_zero_of_periodic hC hu, h3,
    add_zero]
  ring

/-! ### S2/S3: a fixed translate -/

/-- **S2/S3.** From `χ_(u t)(f) = ε ζ^(u k') χ_u(f)` on every `u` with `w u ≠ 0`: a translate
`b` (with `(t − 1) b` the `U`-part of `k'`) leaves the twist `δ` in `V`; `ε = −1` or `δ ≠ 0`
(`(p − 1) δ = 0`, and `hinv` gives a class of `4`-torsion where `ζ^(u δ) = −1`) would make
`n = p (A² + B²)`; so `f (t x + b) = f (x + b)`. -/
theorem exists_fixed_translate {f : ZMod m → ℤ} {n : ℕ} {μ : ℤ}
    (hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (n : ℤ) else 0) + μ) (hn0 : n ≠ 0)
    {p w : ℕ} (hm : m = p * w) (hp1 : 1 < p) (hw : 0 < w) (hpw : Nat.Coprime p w)
    (hnp : n % p = 0) (hn4 : n / p % 4 = 3) (t : (ZMod m)ˣ)
    (htV : ∀ z : ZMod m, (w : ZMod m) * z = 0 → (t : ZMod m) * z = z)
    (htp : (t : ZMod m) ^ (p - 1) = 1)
    (hgen : ∀ x : ZMod m, (w : ZMod m) * x ≠ 0 → ∃ i : ℕ,
      (w : ZMod m) * x = (w : ZMod m) * (t : ZMod m) ^ i)
    (hP : (univ.filter fun z : ZMod m => (p : ZMod m) * z = 0).card = p)
    (hV : (univ.filter fun z : ZMod m => (w : ZMod m) * z = 0).card = w)
    {K b0 : ZMod m} (hpK : (p : ZMod m) * K = 0) (hwK : (w : ZMod m) * (1 - K) = 0)
    (hb0 : ((t : ZMod m) - 1) * b0 = w)
    (hinv : ∀ d : ZMod m, (w : ZMod m) * d = 0 → ((p - 1 : ℕ) : ZMod m) * d = 0 → d ≠ 0 →
      ∃ uV : ZMod m, 4 * uV = 0 ∧ (w : ZMod m) * uV = 0 ∧ 2 * (uV * d) = 0 ∧ uV * d ≠ 0)
    {k' : ZMod m} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hrel : ∀ u : ZMod m, (w : ZMod m) * u ≠ 0 →
      Descent.chi (u * (t : ZMod m)) f = ε * ZMod.stdAddChar (u * k') * Descent.chi u f) :
    ∃ b : ZMod m, ∀ x, f ((t : ZMod m) * x + b) = f (x + b) := by
  have hp0 : 0 < p := by omega
  have hwm : w < m := by rw [hm]; nlinarith
  have : Fact (1 < m) := ⟨by omega⟩
  obtain ⟨y, hy⟩ : ∃ y, y = K * k' := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (1 - K) * k' := ⟨_, rfl⟩
  have hpy : (p : ZMod m) * y = 0 := by rw [hy, ← mul_assoc, hpK, zero_mul]
  have hwδ : (w : ZMod m) * δ = 0 := by rw [hδ, ← mul_assoc, hwK, zero_mul]
  have hkk : k' = y + δ := by rw [hy, hδ]; ring
  have hm' : m = w * p := by rw [hm, mul_comm]
  obtain ⟨b, hbdef⟩ : ∃ b : ZMod m, b = ((y.val / w : ℕ) : ZMod m) * b0 := ⟨_, rfl⟩
  have hb : ((t : ZMod m) - 1) * b = y := by
    conv_rhs => rw [IntegerChannel.eq_natCast_mul hm' hp0 hpy]
    rw [hbdef]
    linear_combination ((y.val / w : ℕ) : ZMod m) * hb0
  have hf'ac := IntegerChannel.autocorr_translate hf b
  have hrel2 : ∀ u : ZMod m, (w : ZMod m) * u ≠ 0 →
      Descent.chi (u * (t : ZMod m)) (fun x => f (x + b)) =
        (ε * ZMod.stdAddChar (u * δ)) * Descent.chi u (fun x => f (x + b)) := by
    intro u hu
    refine IntegerChannel.chi_translate_rel ?_ hb
    rw [hrel u hu, hkk, mul_add, AddChar.map_add_eq_mul]
    ring
  have huδ : ∀ u : ZMod m, (p : ZMod m) * u = 0 → u * δ = 0 := fun u hu =>
    mul_eq_zero_of_UV hm hp0 hw hu hwδ
  -- `ε = 1`
  have hε1 : ε = 1 := by
    rcases hε with h | h
    · exact h
    exfalso
    obtain ⟨A, B, hAB⟩ := IntegerChannel.sign_pos (f := fun x => f (x + b)) hf'ac hm hp1 hw hpw
      t htV hgen hP
      hV (uV := 0) (by rw [mul_zero]) (by rw [mul_zero]) (fun u hu hpu => by
        rw [hrel2 u hu, h, huδ u (by simpa using hpu), AddChar.map_zero_eq_one]
        push_cast
        ring)
    exact IntegerChannel.ne_mul_sq_add_sq hp0 hnp hn4 A B hAB
  have hU1 : ∀ u : ZMod m, (w : ZMod m) * u ≠ 0 →
      Descent.chi (u * (t : ZMod m)) (fun x => f (x + b)) =
        ZMod.stdAddChar (u * δ) * Descent.chi u (fun x => f (x + b)) := by
    intro u hu
    rw [hrel2 u hu, hε1]
    push_cast
    ring
  -- `(p − 1) δ = 0`
  have htδ : ∀ i : ℕ, (t : ZMod m) ^ i * δ = δ := by
    intro i
    induction i with
    | zero => rw [pow_zero, one_mul]
    | succ i ih => rw [pow_succ, mul_assoc, htV δ hwδ, ih]
  have hwne : ∀ i : ℕ, (w : ZMod m) * (t : ZMod m) ^ i ≠ 0 := by
    intro i h0
    apply natCast_ne_zero_of_lt (m := m) hw hwm
    have h1 : (w : ZMod m) * ((t ^ i : (ZMod m)ˣ) : ZMod m) *
        (((t ^ i)⁻¹ : (ZMod m)ˣ) : ZMod m) = w := by
      rw [mul_assoc, Units.mul_inv, mul_one]
    rw [← h1, Units.val_pow_eq_pow_val, h0, zero_mul]
  have hpow : ∀ i : ℕ, Descent.chi ((t : ZMod m) ^ i) (fun x => f (x + b)) =
      ZMod.stdAddChar ((i : ZMod m) * δ) * Descent.chi 1 (fun x => f (x + b)) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, hU1 _ (hwne i), htδ, ih, ← mul_assoc, ← AddChar.map_add_eq_mul,
        show δ + (i : ZMod m) * δ = ((i + 1 : ℕ) : ZMod m) * δ by push_cast; ring]
  have hpδ : ((p - 1 : ℕ) : ZMod m) * δ = 0 := by
    have h1 := hpow (p - 1)
    rw [htp] at h1
    have hne : Descent.chi 1 (fun x => f (x + b)) ≠ 0 := by
      intro h0
      have h := Descent.chi_mul_conj_eq (f := fun x => f (x + b)) (n := (n : ℤ)) hf'ac
        one_ne_zero
      rw [h0, zero_mul] at h
      exact hn0 (by exact_mod_cast h.symm)
    have h2 : (ZMod.stdAddChar (((p - 1 : ℕ) : ZMod m) * δ) : ℂ) = 1 := by
      have h3 : (1 - (ZMod.stdAddChar (((p - 1 : ℕ) : ZMod m) * δ) : ℂ)) *
          Descent.chi 1 (fun x => f (x + b)) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact (sub_eq_zero.1 h4).symm
      · exact absurd h4 hne
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := m))] at h2
    exact ZMod.injective_stdAddChar h2
  -- `δ = 0`
  have hδ0 : δ = 0 := by
    by_contra hδne
    obtain ⟨uV, h4, hwV, h2, h0⟩ := hinv δ hwδ hpδ hδne
    obtain ⟨A, B, hAB⟩ := IntegerChannel.sign_pos (f := fun x => f (x + b)) hf'ac hm hp1 hw hpw
      t htV hgen hP
      hV h4 hwV (fun u hu hpu => by
        have e : u * δ = uV * δ := by
          have := huδ (u - uV) hpu
          linear_combination this
        rw [hU1 u hu, e, stdAddChar_eq_neg_one h2 h0]
        ring)
    exact IntegerChannel.ne_mul_sq_add_sq hp0 hnp hn4 A B hAB
  refine ⟨b, IntegerChannel.fixed_of_rel (f := fun x => f (x + b)) hm hw t htV hpK hwK
    fun u hu => ?_⟩
  rw [hU1 u hu, hδ0, mul_zero, AddChar.map_zero_eq_one, one_mul]

/-! ### S4: `X₀` on `ZMod w` -/

/-- The CRT map `ZMod p × ZMod w → ZMod (p w)` built from `K` (`p K = 0`, `w (1 − K) = 0`). -/
def crt (p w : ℕ) (K : ZMod m) (y : ZMod p × ZMod w) : ZMod m :=
  K * (y.1.val : ZMod m) + (1 - K) * (y.2.val : ZMod m)

omit [NeZero m] in
theorem mul_natCast_mod {p : ℕ} {K : ZMod m} (hK : (p : ZMod m) * K = 0) (a : ℕ) :
    K * ((a % p : ℕ) : ZMod m) = K * (a : ZMod m) := by
  conv_rhs => rw [← Nat.mod_add_div a p]
  push_cast
  linear_combination (-(((a / p : ℕ) : ZMod m))) * hK

variable {p w : ℕ} {K : ZMod m}

omit [NeZero m] in
theorem crt_add [NeZero p] [NeZero w] (hpK : (p : ZMod m) * K = 0)
    (hwK : (w : ZMod m) * (1 - K) = 0) (y z : ZMod p × ZMod w) :
    crt p w K (y + z) = crt p w K y + crt p w K z := by
  simp only [crt, Prod.fst_add, Prod.snd_add, ZMod.val_add]
  rw [mul_natCast_mod hpK, mul_natCast_mod hwK]
  push_cast
  ring

theorem crt_natCast_val (hpK : (p : ZMod m) * K = 0) (hwK : (w : ZMod m) * (1 - K) = 0)
    (x : ZMod m) : crt p w K ((x.val : ZMod p), (x.val : ZMod w)) = x := by
  simp only [crt, ZMod.val_natCast]
  rw [mul_natCast_mod hpK, mul_natCast_mod hwK, ZMod.natCast_zmod_val]
  ring

theorem crt_bijective [NeZero p] [NeZero w] (hm : m = p * w) (hpK : (p : ZMod m) * K = 0)
    (hwK : (w : ZMod m) * (1 - K) = 0) : Function.Bijective (crt p w K) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨fun x => ⟨_, crt_natCast_val hpK hwK x⟩, ?_⟩
  simp [ZMod.card, hm]

theorem crt_mul [NeZero p] (hm : m = p * w) (hp : 0 < p) (hw : 0 < w)
    (hpK : (p : ZMod m) * K = 0) (hwK : (w : ZMod m) * (1 - K) = 0) {t : ℕ}
    (hpt : (p : ZMod m) * ((t : ZMod m) - 1) = 0) (i : ZMod p) (j : ZMod w) :
    (t : ZMod m) * crt p w K (i, j) = crt p w K ((t : ZMod p) * i, j) := by
  have h1 : ((t : ZMod m) - 1) * ((1 - K) * (j.val : ZMod m)) = 0 := by
    rw [← mul_assoc, mul_eq_zero_of_UV hm hp hw hpt hwK, zero_mul]
  have h2 : K * (((t % p * i.val) % p : ℕ) : ZMod m) = (t : ZMod m) * (K * (i.val : ZMod m)) := by
    rw [mul_natCast_mod hpK, Nat.cast_mul, ← mul_assoc, mul_natCast_mod hpK]
    ring
  simp only [crt, ZMod.val_mul, ZMod.val_natCast]
  rw [h2]
  linear_combination h1

/-- The autocorrelation of `F (i, j) = A j + [i = 0] X j` on `ZMod p × ZMod w`. -/
theorem sum_prod_autocorr [NeZero p] [NeZero w] (F : ZMod p × ZMod w → ℤ) (A X : ZMod w → ℤ)
    (hF : ∀ i j, F (i, j) = A j + if i = 0 then X j else 0) (a : ZMod p) (g : ZMod w) :
    ∑ y, F y * F (y + (a, g)) = p * ∑ j, A j * A (j + g) + ∑ j, A j * X (j + g) +
      ∑ j, X j * A (j + g) + if a = 0 then ∑ j, X j * X (j + g) else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Prod.mk_add_mk, hF]
  rw [Finset.sum_comm]
  have key : ∀ j, ∑ i : ZMod p, (A j + if i = 0 then X j else 0) *
      (A (j + g) + if i + a = 0 then X (j + g) else 0) = p * (A j * A (j + g)) +
        A j * X (j + g) + X j * A (j + g) + if a = 0 then X j * X (j + g) else 0 := by
    intro j
    have hia : ∀ i : ZMod p, (i + a = 0) ↔ (i = -a) := fun i => add_eq_zero_iff_eq_neg
    simp only [add_mul, mul_add, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_add_distrib,
      hia, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, neg_eq_zero]
    ring
  rw [Finset.sum_congr rfl fun j _ => key j]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  split_ifs <;> simp

/-- **S4.** If `f (t x) = f x` (values `0, ±1`, autocorrelation `n [g = 0] + μ`), then on
`ZMod p × ZMod w` it is `A` off `i = 0` (`t` generates `(ZMod p)ˣ`) and `X₀ = F(0, ·) − F(1, ·)`
has `|X₀| ≤ 2` and autocorrelation `n [g = 0]`; `A` and `A + X₀` take values `0, ±1`, and the
shift `(1, 0)` gives `p Σ A² + 2 Σ A X₀ = μ` (the count of Arasu–Ma's Thm 3.1). -/
theorem exists_flat_x0 [NeZero p] [NeZero w] {f : ZMod m → ℤ} {n : ℕ} {μ : ℤ}
    (hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (n : ℤ) else 0) + μ)
    (hf1 : ∀ x, f x = -1 ∨ f x = 0 ∨ f x = 1)
    (hm : m = p * w) (hp1 : 1 < p) (hw : 0 < w) {t : ℕ}
    (hfix : ∀ x, f ((t : ZMod m) * x) = f x) (hpt : (p : ZMod m) * ((t : ZMod m) - 1) = 0)
    (hpK : (p : ZMod m) * K = 0) (hwK : (w : ZMod m) * (1 - K) = 0)
    (hgenp : ∀ i : ZMod p, i ≠ 0 → ∃ l : ℕ, i = (t : ZMod p) ^ l) :
    ∃ X A : ZMod w → ℤ, (∀ j, (A j = -1 ∨ A j = 0 ∨ A j = 1) ∧
      (A j + X j = -1 ∨ A j + X j = 0 ∨ A j + X j = 1)) ∧ (∀ j, |X j| ≤ 2) ∧
      (∀ g, ∑ j, X j * X (j + g) = if g = 0 then (n : ℤ) else 0) ∧
      (p : ℤ) * ∑ j, A j * A j + 2 * ∑ j, A j * X j = μ := by
  have : Fact (1 < p) := ⟨hp1⟩
  have hp0 : 0 < p := by omega
  have hbij := crt_bijective (m := m) (p := p) (w := w) hm hpK hwK
  set F : ZMod p × ZMod w → ℤ := fun y => f (crt p w K y) with hF
  have hcrt0 : crt p w K 0 = 0 := by simp [crt]
  have hFac : ∀ g, ∑ y, F y * F (y + g) = (if g = 0 then (n : ℤ) else 0) + μ := by
    intro g
    have e : ∑ y, F y * F (y + g) = ∑ x, f x * f (x + crt p w K g) := by
      simp only [hF, crt_add hpK hwK]
      exact hbij.sum_comp (fun x => f x * f (x + crt p w K g))
    rw [e, hf]
    by_cases hg : g = 0
    · subst hg
      simp [hcrt0]
    · have : crt p w K g ≠ 0 := fun h => hg (hbij.1 (h.trans hcrt0.symm))
      simp [hg, this]
  have hFt : ∀ (l : ℕ) (j : ZMod w), F ((t : ZMod p) ^ l, j) = F (1, j) := by
    intro l j
    induction l with
    | zero => rw [pow_zero]
    | succ l ih =>
      rw [← ih, pow_succ']
      simp only [hF]
      rw [← crt_mul hm hp0 hw hpK hwK hpt, hfix]
  set A : ZMod w → ℤ := fun j => F (1, j) with hA
  set X : ZMod w → ℤ := fun j => F (0, j) - F (1, j) with hX
  have hdec : ∀ i j, F (i, j) = A j + if i = 0 then X j else 0 := by
    intro i j
    by_cases hi : i = 0
    · subst hi
      simp [hA, hX]
    · obtain ⟨l, rfl⟩ := hgenp i hi
      rw [hFt, ite_eq_right hi, add_zero]
  have h10' : ∀ g : ZMod w, ((1 : ZMod p), g) ≠ 0 := fun g h =>
    one_ne_zero (congrArg Prod.fst h)
  refine ⟨X, A, fun j => ⟨hf1 _, ?_⟩, fun j => ?_, fun g => ?_, ?_⟩
  · have e : A j + X j = f (crt p w K (0, j)) := by simp only [hA, hX, hF]; ring
    rw [e]
    exact hf1 _
  · simp only [hX, hF]
    rcases hf1 (crt p w K (0, j)) with h | h | h <;>
      rcases hf1 (crt p w K (1, j)) with h' | h' | h' <;> rw [h, h'] <;> norm_num
  · have h0 := sum_prod_autocorr F A X hdec 0 g
    have h1 := sum_prod_autocorr F A X hdec 1 g
    rw [hFac] at h0 h1
    rw [ite_eq_right (h10' g), ite_eq_right one_ne_zero] at h1
    rw [ite_eq_left rfl] at h0
    by_cases hg : g = 0
    · subst hg
      simp only [Prod.mk_zero_zero, ite_true, add_zero] at h0 h1 ⊢
      linarith
    · have h00 : ((0 : ZMod p), g) ≠ 0 := fun h => hg (congrArg Prod.snd h)
      rw [ite_eq_right h00] at h0
      rw [ite_eq_right hg]
      linarith
  · have h1 := sum_prod_autocorr F A X hdec 1 0
    rw [hFac, ite_eq_right (h10' 0), ite_eq_right one_ne_zero] at h1
    simp only [add_zero, zero_add] at h1
    have e : ∑ j, X j * A j = ∑ j, A j * X j := sum_congr rfl fun j _ => mul_comm _ _
    rw [e] at h1
    linarith

/-- The count (`p ≥ 10`): per point of `ZMod w`, `p A² + 2 A X₀ ≥ 2 X₀² − 2` over the nine
classes of `(A + X₀, A)`, so `μ ≥ 2 n − 2 w`. -/
theorem two_mul_sub_le {p w : ℕ} [NeZero w] (hp : 10 ≤ p) (A X : ZMod w → ℤ)
    (hA : ∀ j, (A j = -1 ∨ A j = 0 ∨ A j = 1) ∧
      (A j + X j = -1 ∨ A j + X j = 0 ∨ A j + X j = 1)) :
    2 * ∑ j, X j * X j - 2 * (w : ℤ) ≤ (p : ℤ) * ∑ j, A j * A j + 2 * ∑ j, A j * X j := by
  have hp' : (10 : ℤ) ≤ p := by exact_mod_cast hp
  have key : ∀ j, 2 * (X j * X j) - 2 ≤ (p : ℤ) * (A j * A j) + 2 * (A j * X j) := by
    intro j
    obtain ⟨h1, h2⟩ := hA j
    obtain ⟨a0, ha0⟩ : ∃ a0, A j + X j = a0 := ⟨_, rfl⟩
    have hx : X j = a0 - A j := by linarith
    rw [ha0] at h2
    rw [hx]
    rcases h1 with h | h | h <;> rcases h2 with h' | h' | h' <;> rw [h, h'] <;> nlinarith
  have hs := Finset.sum_le_sum fun j (_ : j ∈ (univ : Finset (ZMod w))) => key j
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul] at hs
  linarith

end Cyclic

/-! ### S5 and rows -/

/-- **S5.** C9 on `X₀` (`n = p^e`, `gcd(p, w) = 1`) fixes a translate by `x ↦ p x`; with
`Σ X₀ = ±s` (`s² = n`), the two searches leave none. -/
theorem false_of_x0 {w n p e : ℕ} [NeZero w] (hp : p.Prime) (hpw : Nat.Coprime p w)
    (hne : n = p ^ e) {s : ℕ} (hs : s * s = n) (hsearch : x0Search w n p s = true)
    (hsearch' : x0Search w n p (-(s : ℤ)) = true) {X : ZMod w → ℤ} (hb : ∀ j, |X j| ≤ 2)
    (hX : ∀ g, ∑ j, X j * X (j + g) = if g = 0 then (n : ℤ) else 0) : False := by
  have hn0 : (n : ℤ) ≠ 0 := by rw [hne]; exact_mod_cast (pow_pos hp.pos e).ne'
  have hcop : IsCoprime (Fintype.card (ZMod w) : ℤ) (n : ℤ) := by
    rw [ZMod.card, hne]
    exact Nat.isCoprime_iff_coprime.2 (hpw.pow_left e).symm
  have hX0 : ∀ g, ∑ j, X j * X (j + g) = (if g = 0 then (n : ℤ) else 0) + 0 := fun g => by
    rw [hX g, add_zero]
  obtain ⟨c, hc⟩ := exists_translate_fixed_of_autocorr' hX0 hn0 hcop
  have hfix := hc p (by rw [ZMod.card]; exact hpw) (fun q hq hqd => by
    have : q ∣ p ^ e := by rw [← hne]; exact_mod_cast hqd
    have hqp := (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow this)
    exact ⟨1, fun x => by rw [hqp, pow_one]⟩)
  set X' : ZMod w → ℤ := fun x => X (x + c) with hX'def
  have hX' : ∀ g, ∑ h, X' h * X' (h + g) = (if g = 0 then (n : ℤ) else 0) + 0 :=
    IntegerChannel.autocorr_translate hX0 c
  have hb' : ∀ x, |X' x| ≤ 2 := fun x => hb _
  have hq' : ∑ x, X' x * X' x = n := by simpa using hX' 0
  have hc' : ∀ g, g ≠ 0 → ∑ x, X' x * X' (x + g) = 0 := fun g hg => by
    simpa [hg] using hX' g
  have ht' : ∀ x, X' (p • x) = X' x := hfix
  have hsum : (∑ x, X' x) * (∑ x, X' x) = (s : ℤ) * s := by
    rw [sum_mul_sum_eq, Finset.sum_congr rfl fun g _ => hX' g]
    simp only [add_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact_mod_cast hs.symm
  rcases mul_self_eq_mul_self_iff.1 hsum with h1 | h1
  · exact false_of_x0Check (H := ZMod w) hsearch hb' hq' hc' ht' h1
  · exact false_of_x0Check (H := ZMod w) hsearch' hb' hq' hc' ht' h1

/-- The arithmetic part of a row's certificate (`ZMod m`, `k`, `λ`): `m = p w`, `p` prime to `w`,
`n = k − λ = p^e`, `n / p ≡ 3 (mod 4)`; `t` a unit with `t' t = 1`, `t' ≡ 1 (mod w)`,
`t^(p−1) = 1`, `t ≡ 1 (mod w)` (`p (t − 1) = 0`), `(t − 1) b₀ = w`; `K` with
`p K = w (1 − K) = 0`. -/
def A1Arith (m : ℕ) [NeZero m] (k : ℕ) (lam : ℤ) (n p w e t t' K b0 : ℕ) : Prop :=
  m = p * w ∧ IsPrimeTD p ∧ Nat.Coprime p w ∧ 0 < w ∧ (k : ℤ) - lam = n ∧ n = p ^ e ∧
    n % p = 0 ∧ n / p % 4 = 3 ∧ Nat.Coprime t m ∧ (t' : ZMod m) * t = 1 ∧
    t' % w = 1 % w ∧ (t : ZMod m) ^ (p - 1) = 1 ∧ (p : ZMod m) * (K : ZMod m) = 0 ∧
    (w : ZMod m) * (1 - (K : ZMod m)) = 0 ∧ (p : ZMod m) * ((t : ZMod m) - 1) = 0 ∧
    ((t : ZMod m) - 1) * (b0 : ZMod m) = w

instance (m : ℕ) [NeZero m] (k : ℕ) (lam : ℤ) (n p w e t t' K b0 : ℕ) :
    Decidable (A1Arith m k lam n p w e t t' K b0) := by
  unfold A1Arith; infer_instance

/-- `t` generates the units mod `p` on `ZMod m / V`. -/
def GenV (m : ℕ) [NeZero m] (p w t : ℕ) : Prop :=
  ∀ x : ZMod m, (w : ZMod m) * x ≠ 0 → ∃ i ∈ range (p - 1),
    (w : ZMod m) * x = (w : ZMod m) * (t : ZMod m) ^ i

instance (m : ℕ) [NeZero m] (p w t : ℕ) : Decidable (GenV m p w t) := by
  unfold GenV; infer_instance

/-- `t` generates the units mod `p` (as numbers). -/
def GenP (p t : ℕ) : Prop :=
  ∀ i ∈ range p, i ≠ 0 → ∃ l ∈ range (p - 1), t ^ l % p = i

instance (p t : ℕ) : Decidable (GenP p t) := by
  unfold GenP; infer_instance

/-- Every twist `δ ∈ V` with `(p − 1) δ = 0`, `δ ≠ 0` is `−1` on a class of `4`-torsion. -/
def TwistsSeen (m : ℕ) [NeZero m] (p w : ℕ) : Prop :=
  ∀ d : ZMod m, (w : ZMod m) * d = 0 → ((p - 1 : ℕ) : ZMod m) * d = 0 → d ≠ 0 →
    ∃ uV : ZMod m, 4 * uV = 0 ∧ (w : ZMod m) * uV = 0 ∧ 2 * (uV * d) = 0 ∧ uV * d ≠ 0

instance (m : ℕ) [NeZero m] (p w : ℕ) : Decidable (TwistsSeen m p w) := by
  unfold TwistsSeen; infer_instance

/-- The common certificate (all finite, for `decide +kernel`): `A1Arith`; `t` generates the units
mod `p` (on `ZMod m / V` and as numbers); `|U| = p`, `|V| = w`; every twist `δ ∈ V`,
`(p − 1) δ = 0`, `δ ≠ 0` is `−1` on a class of `4`-torsion. -/
def A1Base (m : ℕ) [NeZero m] (k : ℕ) (lam : ℤ) (n p w e t t' K b0 : ℕ) : Prop :=
  A1Arith m k lam n p w e t t' K b0 ∧ GenV m p w t ∧ GenP p t ∧
    (univ.filter fun z : ZMod m => (p : ZMod m) * z = 0).card = p ∧
    (univ.filter fun z : ZMod m => (w : ZMod m) * z = 0).card = w ∧ TwistsSeen m p w

instance (m : ℕ) [NeZero m] (k : ℕ) (lam : ℤ) (n p w e t t' K b0 : ℕ) :
    Decidable (A1Base m k lam n p w e t t' K b0) := by
  unfold A1Base; infer_instance

/-- A row the `X₀` search kills: `A1Base`, `n = s²` and both `x0Search`es pass. -/
def A1Row (m : ℕ) [NeZero m] (k : ℕ) (lam : ℤ) (n p w e t t' K b0 s : ℕ) : Prop :=
  A1Base m k lam n p w e t t' K b0 ∧ s * s = n ∧ x0Search w n p s = true ∧
    x0Search w n p (-(s : ℤ)) = true

instance (m : ℕ) [NeZero m] (k : ℕ) (lam : ℤ) (n p w e t t' K b0 s : ℕ) :
    Decidable (A1Row m k lam n p w e t t' K b0 s) := by
  unfold A1Row; infer_instance

/-- A row the count kills: `A1Base`, `p ≥ 10` and `λ < 2 n − 2 w`. -/
def A1CountRow (m : ℕ) [NeZero m] (k : ℕ) (lam : ℤ) (n p w e t t' K b0 : ℕ) : Prop :=
  A1Base m k lam n p w e t t' K b0 ∧ 10 ≤ p ∧ lam < 2 * (n : ℤ) - 2 * w

instance (m : ℕ) [NeZero m] (k : ℕ) (lam : ℤ) (n p w e t t' K b0 : ℕ) :
    Decidable (A1CountRow m k lam n p w e t t' K b0) := by
  unfold A1CountRow; infer_instance

/-- **Arasu–Ma (A1) on `ZMod m`.** Under `A1Base`, an SDS gives S1 (`exists_twist_rel`), S2/S3
(`exists_fixed_translate`) and S4 (`exists_flat_x0`): an `X₀` on `ZMod w` with `|X₀| ≤ 2`,
autocorrelation `n [g = 0]`, and the count `p Σ A² + 2 Σ A X₀ = λ`. -/
theorem exists_x0_of_a1Base {m : ℕ} [NeZero m] {k : ℕ} {lam : ℤ} {n p w e t t' K b0 : ℕ}
    [NeZero w] (h : A1Base m k lam n p w e t t' K b0) {D : ZMod m → SignType} (hD : IsSDS k lam D) :
    ∃ X A : ZMod w → ℤ, (∀ j, (A j = -1 ∨ A j = 0 ∨ A j = 1) ∧
      (A j + X j = -1 ∨ A j + X j = 0 ∨ A j + X j = 1)) ∧ (∀ j, |X j| ≤ 2) ∧
      (∀ g, ∑ j, X j * X (j + g) = if g = 0 then (n : ℤ) else 0) ∧
      (p : ℤ) * ∑ j, A j * A j + 2 * ∑ j, A j * X j = lam := by
  classical
  obtain ⟨⟨hm, hpT, hpw, hw, hn, hne, hnp, hn4, htm, htt, ht'w, htp, hpK, hwK, hpt, hb0⟩,
    hgen, hgenp, hP, hV, hinv⟩ := h
  have hp := hpT.prime
  have : Fact p.Prime := ⟨hp⟩
  have hp1 := hp.one_lt
  set f : ZMod m → ℤ := fun x => (D x : ℤ) with hfdef
  have hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (n : ℤ) else 0) + lam := by
    intro g
    by_cases hg : g = 0
    · subst hg
      rw [ite_eq_left rfl]
      simp only [hfdef, add_zero]
      have hk : ∑ x, (D x : ℤ) * D x = k := by
        rw [← hD.1, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        cases D x <;> simp
      rw [hk]
      linarith
    · rw [ite_eq_right hg, zero_add]
      exact hD.2 g hg
  have hf1 : ∀ h, f h = -1 ∨ f h = 0 ∨ f h = 1 := fun h => by
    simp only [hfdef]
    cases D h <;> simp
  have hn0 : n ≠ 0 := by rw [hne]; exact (pow_pos hp.pos e).ne'
  obtain ⟨k', ε, hε, hrel⟩ := exists_twist_rel hD (e := e) hm hpw (by rw [hn, hne]) htt ht'w
  set tu : (ZMod m)ˣ := ZMod.unitOfCoprime t htm with htudef
  have htu : (tu : ZMod m) = t := ZMod.coe_unitOfCoprime t htm
  have htV : ∀ z : ZMod m, (w : ZMod m) * z = 0 → (tu : ZMod m) * z = z := by
    intro z hz
    rw [htu, IntegerChannel.eq_natCast_mul hm hw hz]
    linear_combination ((z.val / p : ℕ) : ZMod m) * hpt
  obtain ⟨b, hb⟩ := exists_fixed_translate (f := f) hf hn0 hm hp1 hw hpw hnp hn4 tu htV
    (by rw [htu]; exact htp)
    (fun x hx => by
      obtain ⟨i, -, hi⟩ := hgen x hx
      exact ⟨i, by rw [htu]; exact hi⟩) hP hV hpK hwK (by rw [htu]; exact hb0) hinv hε
    (fun u hu => by rw [htu]; exact hrel u hu)
  have : NeZero p := ⟨hp.ne_zero⟩
  have hgenp' : ∀ i : ZMod p, i ≠ 0 → ∃ l : ℕ, i = (t : ZMod p) ^ l := by
    intro i hi
    obtain ⟨l, -, hl⟩ := hgenp i.val (mem_range.2 (ZMod.val_lt i))
      (by rwa [Ne, ZMod.val_eq_zero])
    refine ⟨l, ?_⟩
    rw [← ZMod.natCast_zmod_val i, ← hl, ZMod.natCast_mod, Nat.cast_pow]
  exact exists_flat_x0 (f := fun x => f (x + b))
    (IntegerChannel.autocorr_translate hf b) (fun x => hf1 _) hm hp1 hw (t := t)
    (fun x => by have := hb x; rw [htu] at this; exact this) hpt hpK hwK hgenp'

/-- **Arasu–Ma (A1), the `X₀` search.** A row meeting `A1Row` has no SDS on `ZMod m`
(`exists_x0_of_a1Base`, then S5: `false_of_x0`). -/
theorem not_hasSDS_of_a1Row {m : ℕ} [NeZero m] {k : ℕ} {lam : ℤ} {n p w e t t' K b0 s : ℕ}
    (h : A1Row m k lam n p w e t t' K b0 s) : ¬ HasSDS (ZMod m) k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨hB, hs, hx1, hx2⟩ := h
  have : NeZero w := ⟨hB.1.2.2.2.1.ne'⟩
  obtain ⟨X, -, -, hXb, hX, -⟩ := exists_x0_of_a1Base hB hD
  obtain ⟨⟨-, hpT, hpw, -, -, hne, -⟩, -⟩ := hB
  exact false_of_x0 hpT.prime hpw hne hs hx1 hx2 hXb hX

/-- **Arasu–Ma (A1), the count.** A row meeting `A1CountRow` has no SDS on `ZMod m`:
`λ = p Σ A² + 2 Σ A X₀ ≥ 2 n − 2 w` (`two_mul_sub_le`). -/
theorem not_hasSDS_of_a1CountRow {m : ℕ} [NeZero m] {k : ℕ} {lam : ℤ} {n p w e t t' K b0 : ℕ}
    (h : A1CountRow m k lam n p w e t t' K b0) : ¬ HasSDS (ZMod m) k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨hB, hp10, hlam⟩ := h
  have : NeZero w := ⟨hB.1.2.2.2.1.ne'⟩
  obtain ⟨X, A, hA, -, hX, hcount⟩ := exists_x0_of_a1Base hB hD
  have h2 := two_mul_sub_le hp10 A X hA
  have hsq : ∑ j, X j * X j = n := by simpa using hX 0
  rw [hsq, hcount] at h2
  linarith

end ArasuMa

end SignedDifferenceSets
