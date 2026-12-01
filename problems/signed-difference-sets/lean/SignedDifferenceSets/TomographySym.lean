module

public import SignedDifferenceSets.TomographyQuot
public import SignedDifferenceSets.Iso

/-!
# Line tomography on `ZMod p × ZMod p` up to diagonal automorphisms (I23, WP2.3)

For units `α, β` of `ZMod p`, `σ(a, b) = (α a, β b)` is an automorphism; `D ∘ σ` is again a centred
SDS with the same sum, its line-0 contraction is `h ↦ Y₀(β h)` and its line-1 contraction
`h ↦ Y₁(α h)` (`contract_diag_zero`, `contract_diag_one`). So if every vector of `W` has a scaling
`h ↦ w(a h)` in `Rp` (`repOK`), some `D ∘ σ` has its first two line vectors in `Rp`, and only such
choices need ruling out (`not_hasSDS_sym`). The closing search runs `tomoGoL` below every pair of
`Rp` that passes the certificate's first two levels (`closes_sym`, `frontOK`).
-/

@[expose] public section

namespace SignedDifferenceSets.Tomography

open Finset

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Scalings -/

/-- `v` scaled: entry `i` is `v[a i % p]`. -/
def scale (p a : ℕ) (v : List ℤ) : List ℤ := List.ofFn fun i : Fin p => v.getD (a * i % p) 0

/-- Every vector of `W` has a scaling by some `a ≢ 0 (mod p)` in `Rp`. -/
def repOK (p : ℕ) (W Rp : List (List ℤ)) : Bool :=
  W.all fun w => (List.range p).any fun a => a % p != 0 && Rp.contains (scale p a w)

theorem scale_vecOf (b : ZMod p → ℤ) (a : ℕ) :
    scale p a (vecOf p b) = vecOf p fun h => b ((a : ZMod p) * h) := by
  unfold scale
  conv_rhs => rw [vecOf]
  congr 1
  funext i
  rw [vecOf_getD _ (Nat.mod_lt _ hp.out.pos), ZMod.natCast_mod, Nat.cast_mul]

theorem natCast_ne_zero_of_mod {a : ℕ} (ha : a % p ≠ 0) : (a : ZMod p) ≠ 0 := fun h0 =>
  ha (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff a p).1 h0))

theorem exists_scale_mem {W Rp : List (List ℤ)} (h : repOK p W Rp = true) {w : List ℤ}
    (hw : w ∈ W) : ∃ a : ℕ, (a : ZMod p) ≠ 0 ∧ scale p a w ∈ Rp := by
  have := List.all_eq_true.1 h w hw
  obtain ⟨a, -, ha⟩ := List.any_eq_true.1 this
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at ha
  exact ⟨a, natCast_ne_zero_of_mod ha.1, ha.2⟩

/-! ### Diagonal automorphisms -/

/-- `(a, b) ↦ (α a, β b)`. -/
def diag (α β : ZMod p) (hα : α ≠ 0) (hβ : β ≠ 0) : ZMod p × ZMod p ≃+ ZMod p × ZMod p where
  toFun g := (α * g.1, β * g.2)
  invFun g := (α⁻¹ * g.1, β⁻¹ * g.2)
  left_inv g := by simp [inv_mul_cancel_left₀ hα, inv_mul_cancel_left₀ hβ]
  right_inv g := by simp [mul_inv_cancel_left₀ hα, mul_inv_cancel_left₀ hβ]
  map_add' g g' := by simp [mul_add]

theorem contract_eq_sum (ψ : ZMod p × ZMod p →+ ZMod p) (D : ZMod p × ZMod p → SignType)
    (h : ZMod p) : contract ψ D h = ∑ x, if ψ x = h then (D x : ℤ) else 0 := by
  rw [contract, Finset.sum_filter]

theorem contract_diag_zero (D : ZMod p × ZMod p → SignType) {α β : ZMod p} (hα : α ≠ 0)
    (hβ : β ≠ 0) (h : ZMod p) :
    contract (lineMap p 0) (D ∘ diag α β hα hβ) h = contract (lineMap p 0) D (β * h) := by
  rw [contract_eq_sum, contract_eq_sum]
  refine Fintype.sum_equiv (diag α β hα hβ).toEquiv _ _ fun x => ?_
  simp only [lineMap_zero, Function.comp_apply, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv]
  change _ = if β * x.2 = β * h then _ else _
  exact if_congr (mul_right_inj' hβ).symm rfl rfl

theorem contract_diag_one (D : ZMod p × ZMod p → SignType) {α β : ZMod p} (hα : α ≠ 0)
    (hβ : β ≠ 0) (h : ZMod p) :
    contract (lineMap p 1) (D ∘ diag α β hα hβ) h = contract (lineMap p 1) D (α * h) := by
  rw [contract_eq_sum, contract_eq_sum]
  refine Fintype.sum_equiv (diag α β hα hβ).toEquiv _ _ fun x => ?_
  simp only [lineMap_succ, Nat.cast_zero, zero_mul, add_zero, Function.comp_apply,
    AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv]
  change _ = if α * x.1 = α * h then _ else _
  exact if_congr (mul_right_inj' hα).symm rfl rfl

/-! ### The closing search below pairs of representatives -/

theorem rows_hold {s : ℤ} {ws : List (List (List ℤ))} {R : List (List Row)}
    (hc : certOK p ws = true) (hR : certRows p s ws = R) {ys : List (List ℤ)}
    (hlen : ys.length = p + 1) (hint : ∀ x < p * p, (lineSum p ys x - s) % (p : ℤ) = 0) :
    ∀ i < p + 1, rowsHold p (R.getD i []) (ys.take (i + 1)).reverse = true := by
  have hp0 : 0 < p := hp.out.pos
  simp only [certOK, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hwl, hwv⟩ := hc
  intro i hi
  subst hR
  have hi' : i < ws.length := by omega
  rw [certRows, List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map,
    List.getElem_range]
  unfold rowsHold
  rw [List.all_eq_true]
  intro r hr
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hr
  have hv := List.all_eq_true.1 ((allTo_iff _ _).1 hwv i hi') w hw
  simpa using rowOf_holds hp0 hint (d := i) (by omega) (by omega) hv

omit hp in
/-- `certOK` from one check per depth (lighter kernel checks). -/
theorem certOK_of_parts {ws : List (List (List ℤ))} (hl : ws.length = p + 1)
    (h : ∀ d < p + 1, (ws.getD d []).all (vanishes p d) = true) : certOK p ws = true := by
  simp only [certOK, Bool.and_eq_true, beq_iff_eq]
  exact ⟨hl, (allTo_iff _ _).2 fun d hd => h d (hl ▸ hd)⟩

omit hp in
/-- `certRows` from one equation per depth. -/
theorem certRows_of_parts {s : ℤ} {ws : List (List (List ℤ))} {R : List (List Row)}
    (hl : ws.length = R.length)
    (h : ∀ d < ws.length, (ws.getD d []).map (rowOf p s d) = R.getD d []) :
    certRows p s ws = R := by
  refine List.ext_getElem (by simp [certRows, hl]) fun d h1 h2 => ?_
  have hd : d < ws.length := by simpa [certRows] using h1
  rw [← List.getD_eq_getElem _ [] h2, ← h d hd]
  simp [certRows, hd]

/-- The pairs of `Rp` passing the first two levels are all in `front`. -/
def frontOK (p : ℕ) (R : List (List Row)) (Rp : List (List ℤ)) (front : List (List (List ℤ))) :
    Bool :=
  Rp.all fun y0 => Rp.all fun y1 =>
    !(rowsHold p (R.getD 0 []) [y0] && rowsHold p (R.getD 1 []) [y1, y0]) ||
      front.contains [y1, y0]

/-- A passing `tomoGoL` below every pair of `front` rules out every choice from `W` whose first two
vectors are in `Rp` and that passes `leafQ`. -/
theorem closes_sym {s : ℤ} {c : ℕ} {W Rp : List (List ℤ)} {ws : List (List (List ℤ))}
    {R : List (List Row)} {front : List (List (List ℤ))} (hc : certOK p ws = true)
    (hR : certRows p s ws = R) (hf : frontOK p R Rp front = true)
    (hb : ∀ q ∈ front, tomoGoL p (leafQ p s c) W (R.drop 2) q = true)
    (ys : List (List ℤ)) (hlen : ys.length = p + 1) (hW : ∀ y ∈ ys, y ∈ W)
    (h0 : ys.getD 0 [] ∈ Rp) (h1 : ys.getD 1 [] ∈ Rp) (hleaf : leafQ p s c ys = true) : False := by
  have hp1 : 1 < p := hp.out.one_lt
  have hint : ∀ x < p * p, (lineSum p ys x - s) % (p : ℤ) = 0 := fun x hx => by
    have := (allTo_iff _ _).1 hleaf x hx
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1
  have hrows := rows_hold hc hR hlen hint
  have hRl : R.length = p + 1 := by
    simp only [certOK, Bool.and_eq_true, beq_iff_eq] at hc
    rw [← hR, certRows, List.length_map, List.length_range, hc.1]
  rcases ys with _ | ⟨y0, _ | ⟨y1, rest⟩⟩
  · simp at hlen
  · simp at hlen
    omega
  · simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1
    have r0 := hrows 0 (by omega)
    have r1 := hrows 1 (by omega)
    simp only [zero_add, List.take_succ_cons, List.take_zero, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append] at r0 r1
    have hq : [y1, y0] ∈ front := by
      have := List.all_eq_true.1 (List.all_eq_true.1 hf y0 h0) y1 h1
      rw [r0, r1] at this
      simpa using this
    refine tomoGoL_sound (R.drop 2) [y1, y0] rest (hb _ hq)
      (by simp only [List.length_drop, hRl]; simp at hlen; omega)
      (fun z hz => hW z (by simp [hz])) (fun i hi => ?_) (by simpa using hleaf)
    have hi' : i + 2 < p + 1 := by simp [hRl] at hi; omega
    have := hrows (i + 2) hi'
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
    simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc, add_comm 2 i] using this

/-! ### The theorem -/

/-- Line tomography on `ZMod p × ZMod p` (`c = 1`) with the first two line vectors among the
representatives `Rp` of the scalings of `W` (`repOK`). -/
theorem not_hasSDS_sym (p : ℕ) [hp : Fact p.Prime] {k : ℕ} {lam s : ℤ}
    (hs : s * s = k + lam * (((1 : ℕ) : ℤ) * p * p - 1)) (hsp : (s : ZMod p) ≠ 0) {t : ℕ}
    (hmult : t = 1 ∨ ∃ (n : ℕ) (fs : List (ℕ × ℕ × ℕ)), (k : ℤ) - lam = n ∧ MultOK p t n fs)
    {W Rp : List (List ℤ)}
    (hW : ∀ b : ZMod p → ℤ, Demands (1 * p) k lam b → ∑ h, b h = s →
      ∑ x, ((b x : ℤ) : ZMod p) * x = 0 → (∀ h, b ((t : ZMod p) * h) = b h) → vecOf p b ∈ W)
    (hrep : repOK p W Rp = true)
    (hC : ∀ ys : List (List ℤ), ys.length = p + 1 → (∀ y ∈ ys, y ∈ W) → ys.getD 0 [] ∈ Rp →
      ys.getD 1 [] ∈ Rp → leafQ p s 1 ys = true → False) :
    ¬ HasSDS (ZMod p × ZMod p) k lam := by
  have hp0 : 0 < p := hp.out.pos
  set φ : ZMod p × ZMod p →+ ZMod p × ZMod p := AddMonoidHom.id _ with hφdef
  have hφ : Function.Surjective φ := Function.surjective_id
  have hcard : Fintype.card (ZMod p × ZMod p) = 1 * (p * p) := by
    rw [Fintype.card_prod, ZMod.card, one_mul]
  have hline (j : ℕ) : lineQ p j φ = lineMap p j := rfl
  have hfix : ∀ D : ZMod p × ZMod p → SignType, IsSDS k lam D → ∑ x, (D x : ℤ) = s →
      CenteredQ φ D → ∀ j h, contract (lineQ p j φ) D ((t : ZMod p) * h) =
        contract (lineQ p j φ) D h := by
    intro D hD hsum hcen j h
    rcases hmult with rfl | ⟨n, fs, hk, hm⟩
    · simp
    · have ht1 : (t : ZMod p) ≠ 1 := fun h1 => by
        have := (ZMod.natCast_eq_natCast_iff' t 1 p).1 (by rw [h1, Nat.cast_one])
        rw [Nat.mod_eq_of_lt hp.out.one_lt] at this
        exact hm.2.2.2.1 this
      exact fixed_lineQ hφ hcard hD hsum hsp hcen hk hm.1 (natCast_ne_zero_of_mod hm.2.1)
        (natCast_ne_zero_of_mod hm.2.2.1) ht1 (fun q hq hqn => hm.prime_dvd hq hqn) j h
  have inW : ∀ D : ZMod p × ZMod p → SignType, IsSDS k lam D → ∑ x, (D x : ℤ) = s →
      CenteredQ φ D → ∀ j, vecOf p (contract (lineMap p j) D) ∈ W := fun D hD hsum hcen j =>
    hW _ (demands_lineQ hφ hcard hD j) (by rw [← hline, sum_contractQ, hsum])
      (hcen.moment_line j) (hfix D hD hsum hcen j)
  have key : ∀ D : ZMod p × ZMod p → SignType, IsSDS k lam D → ∑ x, (D x : ℤ) = s →
      CenteredQ φ D → vecOf p (contract (lineMap p 0) D) ∈ Rp →
      vecOf p (contract (lineMap p 1) D) ∈ Rp → False := by
    intro D hD hsum hcen h0 h1
    set ys := (List.range (p + 1)).map fun j => vecOf p (contract (lineQ p j φ) D) with hys
    refine hC ys (by simp [ys]) (fun y hy => ?_)
      (by rw [hys, getD_map_range' _ _ (by omega : 0 < p + 1)]; exact h0)
      (by rw [hys, getD_map_range' _ _ (by omega : 1 < p + 1)]; exact h1) ?_
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
      exact inW D hD hsum hcen j
    · rw [leafQ, allTo_iff]
      intro x _
      have e : lineSum p ys x = p * contract φ D (gOf p x) + s := by
        rw [lineSum, sumTo_eq, ← hsum, ← sum_contract_linesQ φ D (gOf p x)]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hys, getD_map_range' _ _ (Finset.mem_range.1 hj),
          vecOf_getD _ (lineIdx_lt hp0 j x), lineIdx_cast]
      have hb : |contract φ D (gOf p x)| ≤ 1 := by
        have := abs_contract_le φ D (gOf p x)
        rwa [card_fibre_eq hφ (c := 1) (one_mul _).symm] at this
      rw [e, add_sub_cancel_right]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine ⟨Int.mul_emod_right _ _, ?_⟩
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ p), Nat.cast_one, mul_one]
      calc (p : ℤ) * |contract φ D (gOf p x)| ≤ p * 1 :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = p := mul_one _
  -- move the first two line vectors to their representatives
  have sym : ∀ D : ZMod p × ZMod p → SignType, IsSDS k lam D → ∑ x, (D x : ℤ) = s →
      CenteredQ φ D → False := by
    intro D hD hsum hcen
    obtain ⟨b, hb0, hbR⟩ := exists_scale_mem hrep (inW D hD hsum hcen 0)
    obtain ⟨a, ha0, haR⟩ := exists_scale_mem hrep (inW D hD hsum hcen 1)
    set σ := diag (a : ZMod p) (b : ZMod p) ha0 hb0
    have hsum' : ∑ x, ((D ∘ σ) x : ℤ) = s := by
      rw [← hsum]
      exact Fintype.sum_equiv σ.toEquiv _ _ fun _ => rfl
    have hcen' : CenteredQ φ (D ∘ σ) := by
      have e (f : ZMod p × ZMod p → ZMod p) : ∑ x, (((D ∘ σ) x : ℤ) : ZMod p) * f x =
          ∑ y, ((D y : ℤ) : ZMod p) * f (σ.symm y) :=
        Fintype.sum_equiv σ.toEquiv _ _ fun x => by simp
      refine ⟨?_, ?_⟩
      · change ∑ x, (((D ∘ σ) x : ℤ) : ZMod p) * Prod.fst x = 0
        rw [e Prod.fst]
        change ∑ y, ((D y : ℤ) : ZMod p) * (((a : ZMod p))⁻¹ * y.1) = 0
        simp only [mul_left_comm _ ((a : ZMod p))⁻¹, ← Finset.mul_sum]
        rw [show ∑ y, ((D y : ℤ) : ZMod p) * y.1 = 0 from hcen.1, mul_zero]
      · change ∑ x, (((D ∘ σ) x : ℤ) : ZMod p) * Prod.snd x = 0
        rw [e Prod.snd]
        change ∑ y, ((D y : ℤ) : ZMod p) * (((b : ZMod p))⁻¹ * y.2) = 0
        simp only [mul_left_comm _ ((b : ZMod p))⁻¹, ← Finset.mul_sum]
        rw [show ∑ y, ((D y : ℤ) : ZMod p) * y.2 = 0 from hcen.2, mul_zero]
    refine key _ (hD.comp_addEquiv σ) hsum' hcen' ?_ ?_
    · have e : contract (lineMap p 0) (D ∘ σ) =
          fun h => contract (lineMap p 0) D ((b : ZMod p) * h) :=
        funext (contract_diag_zero D ha0 hb0)
      rw [e, ← scale_vecOf]
      exact hbR
    · have e : contract (lineMap p 1) (D ∘ σ) =
          fun h => contract (lineMap p 1) D ((a : ZMod p) * h) :=
        funext (contract_diag_one D ha0 hb0)
      rw [e, ← scale_vecOf]
      exact haR
  have centre : ∀ D : ZMod p × ZMod p → SignType, IsSDS k lam D → ∑ x, (D x : ℤ) = s → False := by
    intro D hD hsum
    have hS : ∑ x, ((D x : ℤ) : ZMod p) ≠ 0 := by
      rw [← Int.cast_sum, hsum]
      exact hsp
    obtain ⟨t₀, ht⟩ := exists_centeredQ hφ D hS
    refine sym _ (hD.translate t₀) ?_ ht
    rw [← hsum]
    exact Fintype.sum_equiv (Equiv.addRight t₀) _ (fun x => (D x : ℤ)) fun _ => rfl
  rintro ⟨D, hD⟩
  have hdem := demands_lineQ hφ hcard hD 0
  set a := contract (lineQ p 0 φ) D
  have hsq : (∑ h, a h) * (∑ h, a h) = s * s := by
    rw [sum_mul_sum_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    simp only [add_zero]
    rw [hdem.sq, Finset.sum_congr rfl fun g hg => hdem.corr g (Finset.ne_of_mem_erase hg),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card, hs, nsmul_eq_mul, Nat.cast_sub hp0]
    push_cast
    ring
  rw [sum_contractQ] at hsq
  rcases mul_self_eq_mul_self_iff.1 hsq with h1 | h1
  · exact centre D hD h1
  · refine centre _ hD.neg ?_
    simp only [SignType.coe_neg, Finset.sum_neg_distrib, h1, neg_neg]

end SignedDifferenceSets.Tomography
