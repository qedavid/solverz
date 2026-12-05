module

public import SignedDifferenceSets.EvenContraction
public import SignedDifferenceSets.MultiplierWitt

/-!
# Halving one level below a cyclic quotient, fixed by the multiplier (G2's angle 1, R80)

C28 (`not_hasSDS_of_evenContraction`): on `ZMod (2r) × K` with `2` self-conjugate on `K` and
`4 ∣ n`, the coset sums `W` on `L = ZMod r × K` are even, and `Z = W / 2` has `|Z| ≤ c`,
`Σ Z² = Q`, autocorrelation `t` off `0`, `Σ Z = ±s/2`, `Σ |Z| ≤ K` (`exists_halved`). So `Z` has
autocorrelation `(Q − t) δ + t`; when `Q − t = p^e` with `p` prime to `|L|`, C9 for integer
vectors (`exists_translate_fixed_of_autocorr'`) fixes a translate of `Z` by `y ↦ p y`. The coset
search over the cycles of `p` (`halfCheck`: `valSearch` with no `maxMarked` demand) rules every
such `Z` out, and then there is no SDS (`not_hasSDS_of_halving`; rows `HalvingCert.not_hasSDS`).
-/

@[expose] public section

namespace SignedDifferenceSets

namespace Halving

open CosetSearch OrbitSearch

/-! ### The search -/

/-- The coset search for a halved vector on the numbers `0, …, v − 1`: `true` when no `f`
constant on the cycles of `t`, with `|f| ≤ c`, `Σ f = s`, `Σ f² = Q`, `Σ |f| ≤ K`,
`K − Σ |f|` even and correlation `T` at every shift exists (`halfCheck_sound`). `maxMarked`
is not demanded: the count starts at `K`. -/
def halfCheck (v : ℕ) (add : ℕ → ℕ → ℕ) (c : ℕ) (Q T K : ℤ) (t : ℕ) (s : ℤ) : Bool :=
  cycLabelsOK v add t &&
    valSearch (shiftWs v add t) c Q.toNat K.toNat (s + c * v).toNat T
      (sortedCls v add t) (wsumN (fun _ => 1) (sortedCls v add t)) [] 0 0 0 K.toNat

/-- `halfCheck`'s nodes `d` levels down. -/
def halfNodes (v : ℕ) (add : ℕ → ℕ → ℕ) (c : ℕ) (Q K : ℤ) (t : ℕ) (s : ℤ) (d : ℕ) :
    List Node :=
  frontier c Q.toNat (s + c * v).toNat d (sortedCls v add t)
    (wsumN (fun _ => 1) (sortedCls v add t)) [] 0 0 0 K.toNat

/-- `halfCheck`'s search from a node. -/
def halfRun (v : ℕ) (add : ℕ → ℕ → ℕ) (c : ℕ) (Q T K : ℤ) (t : ℕ) (s : ℤ) (n : Node) : Bool :=
  n.run (shiftWs v add t) c Q.toNat K.toNat (s + c * v).toNat T

theorem halfCheck_of_nodes {v : ℕ} {add : ℕ → ℕ → ℕ} {c : ℕ} {Q T K : ℤ} {t : ℕ} {s : ℤ}
    {d : ℕ} (hl : cycLabelsOK v add t = true)
    (h : ∀ n ∈ halfNodes v add c Q K t s d, halfRun v add c Q T K t s n = true) :
    halfCheck v add c Q T K t s = true := by
  rw [halfCheck, hl, Bool.true_and]
  exact valSearch_of_frontier d _ _ _ _ _ _ _ h

/-- `halfCheck` is `true` only if no `f` on `0, …, v − 1` fixed by `t` has `|f| ≤ c`,
`Σ f = s`, `Σ f² = Q`, `Σ |f| ≤ K`, `K − Σ |f|` even and correlation `T` at every shift. -/
theorem halfCheck_sound {v : ℕ} {add : ℕ → ℕ → ℕ} {c : ℕ} {Q T K : ℤ} {t : ℕ} {s : ℤ}
    (h : halfCheck v add c Q T K t s = true) (f : ℕ → ℤ) (hb : ∀ y < v, |f y| ≤ c)
    (hinv : ∀ y < v, f (mulIdx add y t t) = f y) (hs : ∑ y ∈ Finset.range v, f y = s)
    (hq : ∑ y ∈ Finset.range v, f y * f y = Q)
    (ha : ∑ y ∈ Finset.range v, |f y| ≤ K)
    (hp : (K - ∑ y ∈ Finset.range v, |f y|) % 2 = 0)
    (hadd : ∀ y g, y < v → g < v → add y g < v)
    (hcorr : ∀ g, 0 < g → g < v → ∑ y ∈ Finset.range v, f y * f (add y g) = T) :
    False := by
  have hK0 : 0 ≤ K := le_trans (Finset.sum_nonneg fun y _ => abs_nonneg (f y)) ha
  obtain ⟨K', rfl⟩ := Int.eq_ofNat_of_zero_le hK0
  have hQ0 : 0 ≤ Q := hq ▸ Finset.sum_nonneg fun y _ => mul_self_nonneg (f y)
  obtain ⟨Q', rfl⟩ := Int.eq_ofNat_of_zero_le hQ0
  simp only [halfCheck, Int.toNat_natCast, Bool.and_eq_true] at h
  obtain ⟨hl, hv⟩ := h
  have hlab := labelsOK_spec (f := f) hl hinv
  have hperm : (sortedCls v add t).Perm (classes v (cycLab v add t) (cycDist v add t)) :=
    perm_sortBySize _
  have hw (F : ℤ → ℤ) :
      wsum (fun r => F (f r)) (sortedCls v add t) = ∑ y ∈ Finset.range v, F (f y) := by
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
  have hb' : ∀ cz ∈ sortedCls v add t, |f cz.1| ≤ c := fun cz hcz => hb _ (hlt cz hcz)
  have hv1 : wsum (fun _ => 1) (sortedCls v add t) = v := by
    rw [hw fun _ => 1]
    simp
  have hsu : wsumN (fun r => shiftVal c (f r)) (sortedCls v add t) = (s + c * v).toNat := by
    have e : (wsumN (fun r => shiftVal c (f r)) (sortedCls v add t) : ℤ) = s + c * v := by
      rw [natCast_wsumN_shift f _ hb', hv1, ← hs]
      exact congrArg (· + (c : ℤ) * v) (hw fun x => x)
    rw [← e, Int.toNat_natCast]
  have hsq : wsumN (fun r => (f r).natAbs * (f r).natAbs) (sortedCls v add t) = Q' := by
    have e : (wsumN (fun r => (f r).natAbs * (f r).natAbs) (sortedCls v add t) : ℤ) = Q' := by
      rw [natCast_wsumN_sq, ← hq]
      exact hw fun x => x * x
    exact_mod_cast e
  have hab : (wsumN (fun r => (f r).natAbs) (sortedCls v add t) : ℤ) =
      ∑ y ∈ Finset.range v, |f y| := by
    rw [natCast_wsumN_abs]
    exact hw fun x => |x|
  rw [← hab] at ha hp
  have ha' : wsumN (fun r => (f r).natAbs) (sortedCls v add t) ≤ K' := by exact_mod_cast ha
  have hk := valSearch_sound f _ _ [] 0 0 0 K' hv rfl hb' (by rw [zero_add, hsu])
    (by rw [zero_add, hsq]) (by rw [zero_add]; exact ha') (by rw [zero_add]; omega)
    (Nat.le_add_right _ _)
  have hsl : unshift c ([].reverse ++ (sortedCls v add t).map fun cz => shiftVal c (f cz.1)) =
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
  rw [corrW_weights hnodup hroot (fun y hy => hroot _ (hadd y g hy hgv.1)) f,
    ← hcorr g (Nat.pos_of_ne_zero hgv.2) hgv.1]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.mem_range] at hy
  rw [← (hlab y hy).2.2, ← (hlab _ (hadd y g hy hgv.1)).2.2]

/-! ### Splitting a row's search -/

/-- The split search's top: labels checked, at most `N` nodes `d` levels down. -/
def halfTop (ds : List ℕ) (c : ℕ) (Q K : ℤ) (t : ℕ) (s : ℤ) (d N : ℕ) : Bool :=
  onGrp ds fun v add =>
    cycLabelsOK v add t && decide ((halfNodes v add c Q K t s d).length ≤ N)

/-- The nodes `a, …, b − 1` of the split search pass. -/
def halfSlice (ds : List ℕ) (c : ℕ) (Q T K : ℤ) (t : ℕ) (s : ℤ) (d a b : ℕ) : Bool :=
  onGrp ds fun v add => sliceOK (halfNodes v add c Q K t s d) (halfRun v add c Q T K t s) a b

/-- The search from its top and slices `[0, c₁), [c₁, c₂), …` of the nodes `d` levels down. -/
theorem halfSearch_of_slices {ds : List ℕ} {c : ℕ} {Q T K : ℤ} {t : ℕ} {s : ℤ} {d : ℕ}
    (cuts : List ℕ) (htop : halfTop ds c Q K t s d (lastCut 0 cuts) = true)
    (hsl : SlicesPass (halfSlice ds c Q T K t s d) (0 :: cuts)) :
    onGrp ds (fun v add => halfCheck v add c Q T K t s) = true := by
  obtain ⟨hds, htop⟩ := onGrp_spec htop
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htop
  have e : halfSlice ds c Q T K t s d = fun a b =>
      sliceOK (halfNodes (@Indexed.size (Grp ds) _ (Grp.indexed ds hds))
        (@Indexed.addIdx (Grp ds) _ (Grp.indexed ds hds)) c Q K t s d)
        (halfRun (@Indexed.size (Grp ds) _ (Grp.indexed ds hds))
          (@Indexed.addIdx (Grp ds) _ (Grp.indexed ds hds)) c Q T K t s) a b := by
    funext a b
    simp only [halfSlice, onGrp, dite_eq_left hds]
  rw [e] at hsl
  simp only [onGrp, dite_eq_left hds]
  exact halfCheck_of_nodes htop.1 fun n hn =>
    all_of_slices cuts 0 hsl htop.2 n (by rwa [List.drop_zero])

/-! ### On a group -/

section Group

variable {H : Type*} [AddCommGroup H] [Fintype H] [Indexed H]

/-- If `halfCheck` holds on `H`'s numbers, no `a : H → ℤ` fixed by `x ↦ t x` meets
`VecDemands c Q T K` with `Σ a = s`. -/
theorem false_of_halfCheck {c : ℕ} {Q T K : ℤ} {t : ℕ} {s : ℤ}
    (h : halfCheck (Indexed.size H) (Indexed.addIdx H) c Q T K t s = true) {a : H → ℤ}
    (hd : VecDemands c Q T K a) (ht : ∀ x, a (t • x) = a x) (hs : ∑ x, a x = s) : False := by
  classical
  let f : ℕ → ℤ := fun y =>
    if hy : y < Indexed.size H then a (Indexed.equiv.symm ⟨y, hy⟩) else 0
  have hfe (x : H) : f (Indexed.equiv x) = a x := by simp [f]
  have hsurj (y : ℕ) (hy : y < Indexed.size H) : ∃ x : H, (Indexed.equiv x : ℕ) = y :=
    ⟨Indexed.equiv.symm ⟨y, hy⟩, by simp⟩
  have hsum (F : ℤ → ℤ) : ∑ y ∈ Finset.range (Indexed.size H), F (f y) = ∑ x, F (a x) := by
    rw [← sum_equiv (G := H) fun y => F (f y)]
    simp only [hfe]
  refine halfCheck_sound h f (fun y hy => ?_) (fun y hy => ?_) ?_ ?_ ?_ ?_
    (fun y g hy hg => ?_) (fun g hg0 hg => ?_)
  · obtain ⟨x, rfl⟩ := hsurj y hy
    rw [hfe]
    exact hd.bound x
  · obtain ⟨x, rfl⟩ := hsurj y hy
    rw [← Indexed.equiv_nsmul x t t le_rfl, hfe, hfe, ht]
  · rw [← hs]
    exact hsum fun x => x
  · rw [hsum fun x => x * x]
    exact hd.sq
  · rw [hsum fun x => |x|]
    exact hd.abs
  · rw [hsum fun x => |x|]
    exact hd.parity
  · obtain ⟨x, rfl⟩ := hsurj y hy
    obtain ⟨x', rfl⟩ := hsurj g hg
    rw [← Indexed.equiv_add]
    exact (Indexed.equiv _).isLt
  · obtain ⟨gH, rfl⟩ := hsurj g hg
    have hne : gH ≠ 0 := by
      rintro rfl
      rw [Indexed.equiv_zero] at hg0
      omega
    rw [← hd.corr gH hne,
      ← sum_equiv (G := H) fun y => f y * f (Indexed.addIdx H y (Indexed.equiv gH))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Indexed.equiv_add, hfe, hfe]

/-- A vector with autocorrelation `(Q − T) δ + T`, `Q − T = p^e` (`p` prime to `|H|`), that meets
`VecDemands c Q T K` and has `Σ a = ±s` contradicts `halfCheck` with the multiplier `p`. -/
theorem false_of_halfCheck_mult {c : ℕ} {Q T K : ℤ} {p e : ℕ} {s : ℤ} (hp : p.Prime)
    (hpH : Nat.Coprime p (Fintype.card H)) (he : Q - T = (p : ℤ) ^ e)
    (h : halfCheck (Indexed.size H) (Indexed.addIdx H) c Q T K p s = true) {a : H → ℤ}
    (hd : VecDemands c Q T K a) (hs : ∑ x, a x = s ∨ ∑ x, a x = -s) : False := by
  classical
  have ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then Q - T else 0) + T := by
    intro g
    by_cases hg : g = 0
    · subst hg
      simp only [add_zero, ↓reduceIte, hd.sq]
      ring
    · simp only [hg, ↓reduceIte, zero_add]
      exact hd.corr g hg
  have hn0 : Q - T ≠ 0 := by
    rw [he]
    exact pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hcop : IsCoprime (Fintype.card H : ℤ) (Q - T) := by
    rw [he]
    exact (Nat.isCoprime_iff_coprime.2 hpH.symm).pow_right
  obtain ⟨b, hb⟩ := exists_translate_fixed_of_autocorr' ha hn0 hcop
  have hfix := hb p hpH (fun q hq hqd => by
    refine ⟨1, fun x => ?_⟩
    rw [he] at hqd
    have h1 : q ∣ p ^ e := by exact_mod_cast hqd
    rw [(Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h1), pow_one])
  let a' : H → ℤ := fun x => a (x + b)
  have hd' : VecDemands c Q T K a' := hd.translate b
  have hsum : ∑ x, a' x = ∑ x, a x := Fintype.sum_equiv (Equiv.addRight b) _ _ fun _ => rfl
  rcases hs with hs | hs
  · exact false_of_halfCheck h hd' hfix (by rw [hsum, hs])
  · refine false_of_halfCheck h hd'.neg (fun x => by simp only [a', hfix]) ?_
    rw [Finset.sum_neg_distrib, hsum, hs, neg_neg]

end Group

/-! ### The halved coset sums (C28) -/

open Ma

/-- C28's halved coset sums: on `ZMod r × K`, `Z = W / 2` meets `VecDemands c Q t K'` and has
`Σ Z = ±s₂`. -/
theorem exists_halved {G K : Type} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [Fintype K] {r i c k : ℕ} {lam : ℤ} [NeZero (r * 2)] [NeZero r]
    {D : G → SignType} (hD : IsSDS k lam D) {φ : G →+ ZMod (r * 2) × K}
    (hφ : Function.Surjective φ)
    (hcard : Fintype.card G = c * Fintype.card (ZMod (r * 2) × K)) (hr : 0 < r) (hi : 0 < i)
    (hc : ∀ x : K, 2 ^ i • x = -x) (hn : (2 : ℤ) ^ 2 ∣ (k : ℤ) - lam) (hcert : CycloFacts 2 r)
    {s s₂ Q t K' : ℤ} (hs : s * s = k + lam * ((Fintype.card G : ℤ) - 1)) (hs₂ : s = 2 * s₂)
    (hQ : 4 * Q = k + lam * (2 * c - 1)) (ht : 2 * t = lam * c) (hK₁ : (K' - s₂) % 2 = 0)
    (hK₂ : (k : ℤ) < 2 * K' + 4) :
    ∃ Z : ZMod r × K → ℤ, VecDemands c Q t K' Z ∧ (∑ y, Z y = s₂ ∨ ∑ y, Z y = -s₂) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set ψ : ZMod (r * 2) × K →+ ZMod r × K :=
    ((ZMod.castHom (dvd_mul_right r 2) (ZMod r)).toAddMonoidHom).prodMap (AddMonoidHom.id K)
    with hψdef
  have hψ : Function.Surjective ψ := by
    rintro ⟨a, b⟩
    obtain ⟨a', ha'⟩ := ZMod.ringHom_surjective (ZMod.castHom (dvd_mul_right r 2) (ZMod r)) a
    exact ⟨(a', b), by simp [hψdef, ha']⟩
  set u : ZMod (r * 2) × K := ((r : ZMod (r * 2)), 0) with hu
  have hrv : ((r : ℕ) : ZMod (r * 2)).val = r :=
    ZMod.val_cast_of_lt (lt_mul_of_one_lt_right hr one_lt_two)
  have hu0 : u ≠ 0 := by
    intro h
    have := congrArg (fun z => (Prod.fst z).val) h
    simp only [hu, Prod.fst_zero, ZMod.val_zero, hrv] at this
    omega
  have hψu : ψ u = 0 := by
    simp [hψdef, hu]
  set χ := ψ.comp φ with hχdef
  have hχ : Function.Surjective χ := hψ.comp hφ
  have hcardH : Fintype.card (ZMod (r * 2) × K) = 2 * Fintype.card (ZMod r × K) := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card]
    ring
  have hcard2 : Fintype.card G = (2 * c) * Fintype.card (ZMod r × K) := by
    rw [hcard, hcardH]; ring
  set Y := contract φ D with hYdef
  set W := contract χ D with hWdef
  have hfibψ : ∀ h : ZMod (r * 2) × K,
      Finset.univ.filter (fun h' => ψ h' = ψ h) = {h, h + u} := by
    intro h
    symm
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [map_add, hψu]
    · have h2 := card_fibre_eq hψ hcardH (ψ h)
      rw [fibre] at h2
      rw [h2, Finset.card_pair (fun e => hu0 (by simpa using e.symm))]
  have hW : ∀ h, W (ψ h) = Y h + Y (h + u) := by
    intro h
    rw [hWdef, hχdef, contract_comp, hfibψ h,
      Finset.sum_pair (fun e => hu0 (by simpa using e.symm))]
  have hdiv : ∀ h, (2 : ℤ) ∣ Y (h + u) - Y h := by
    rintro ⟨x, kk⟩
    have := Ma.dvd_contract_sub (b := 1) (e := 2) hφ hcard hr hi hc hn (by norm_num) hcert hD x kk
    simpa [hu] using this
  have hWeven : ∀ y, (2 : ℤ) ∣ W y := by
    intro y
    obtain ⟨h, rfl⟩ := hψ y
    obtain ⟨q, hq⟩ := hdiv h
    exact ⟨Y h + q, by rw [hW h]; linarith⟩
  set Z : ZMod r × K → ℤ := fun y => W y / 2 with hZdef
  have hZ : ∀ y, W y = 2 * Z y := fun y => (Int.mul_ediv_cancel' (hWeven y)).symm
  have hfib := card_fibre_eq hχ hcard2
  have hc1 : 1 ≤ 2 * c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · have := (Fintype.card_pos : 0 < Fintype.card G)
      rw [hcard, h0, zero_mul] at this
      omega
    · omega
  have hsqW : ∑ y, W y * W y = k + lam * (((2 * c : ℕ) : ℤ) - 1) := by
    have h1 := hD.contract_sq χ
    rw [← hWdef, hfib 0, Nat.cast_sub hc1, Nat.cast_one] at h1
    exact h1
  have hcorrW : ∀ g, g ≠ 0 → ∑ y, W y * W (y + g) = lam * ((2 * c : ℕ) : ℤ) := fun g hg => by
    have h1 := hD.contract_autocorr χ g hg
    rw [← hWdef, hfib] at h1
    exact h1
  have habsW : ∑ y, |W y| ≤ k := hD.sum_abs_contract_le χ
  have hZsq : ∑ y, Z y * Z y = Q := by
    have h4 : 4 * ∑ y, Z y * Z y = 4 * Q := by
      rw [Finset.mul_sum, hQ]
      have : ∑ y, 4 * (Z y * Z y) = ∑ y, W y * W y :=
        Finset.sum_congr rfl fun y _ => by rw [hZ y]; ring
      rw [this, hsqW]
      push_cast
      ring
    linarith
  have hZcorr : ∀ g, g ≠ 0 → ∑ y, Z y * Z (y + g) = t := by
    intro g hg
    have h4 : 4 * ∑ y, Z y * Z (y + g) = 4 * t := by
      rw [Finset.mul_sum]
      have : ∑ y, 4 * (Z y * Z (y + g)) = ∑ y, W y * W (y + g) :=
        Finset.sum_congr rfl fun y _ => by rw [hZ y, hZ (y + g)]; ring
      rw [this, hcorrW g hg]
      push_cast
      linear_combination (-2 : ℤ) * ht
    linarith
  have hZabs2 : 2 * ∑ y, |Z y| ≤ k := by
    rw [Finset.mul_sum]
    calc ∑ y, 2 * |Z y| = ∑ y, |W y| :=
          Finset.sum_congr rfl fun y _ => by rw [hZ y, abs_mul]; norm_num
      _ ≤ k := habsW
  have hH1 : 1 ≤ Fintype.card (ZMod r × K) := Fintype.card_pos
  have hsumsq : (∑ y, Z y) * (∑ y, Z y) = s₂ * s₂ := by
    have h4 : 4 * ((∑ y, Z y) * (∑ y, Z y)) = 4 * (s₂ * s₂) := by
      rw [sum_mul_sum_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
      simp only [add_zero]
      rw [hZsq, Finset.sum_congr rfl fun g hg => hZcorr g (Finset.ne_of_mem_erase hg),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        nsmul_eq_mul, Nat.cast_sub hH1]
      have hs' : 4 * (s₂ * s₂) = k + lam * ((Fintype.card G : ℤ) - 1) := by
        rw [← hs, hs₂]; ring
      rw [hs', hcard2]
      push_cast
      linear_combination hQ + 2 * (((Fintype.card (ZMod r × K) : ℤ)) - 1) * ht
    linarith
  have hsum : ∑ y, Z y = s₂ ∨ ∑ y, Z y = -s₂ := mul_self_eq_mul_self_iff.1 hsumsq
  have hpar : (∑ y, |Z y| - ∑ y, Z y) % 2 = 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Int.emod_eq_zero_of_dvd (Finset.dvd_sum fun y _ => ?_)
    rcases abs_choice (Z y) with h | h <;> rw [h]
    · simp
    · exact ⟨-Z y, by ring⟩
  have hparS : (∑ y, |Z y| - s₂) % 2 = 0 := by
    rcases hsum with h | h
    · rw [← h]; exact hpar
    · have : ∑ y, |Z y| - s₂ = (∑ y, |Z y| - ∑ y, Z y) - 2 * s₂ := by rw [h]; ring
      rw [this]; omega
  have habsK : ∑ y, |Z y| ≤ K' := by omega
  have hbound : ∀ y, |Z y| ≤ c := fun y => by
    have h1 := abs_contract_le χ D y
    rw [hfib] at h1
    have h2 : |W y| = 2 * |Z y| := by rw [hZ y, abs_mul]; norm_num
    have h3 : |W y| ≤ 2 * (c : ℤ) := by exact_mod_cast h1
    linarith
  have hdem : VecDemands c Q t K' Z :=
    { bound := hbound, sq := hZsq, corr := hZcorr, abs := habsK, parity := by omega }
  exact ⟨Z, hdem, hsum⟩

/-- Halving: no SDS on `G` when `halfCheck` with the multiplier `p` rules out the halved coset
sums on `ZMod r × K` (C28's hypotheses, `Q − t = p^e`, `p` prime to `r |K|`). -/
theorem not_hasSDS_of_halving {G K : Type} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [Fintype K] {r i c k : ℕ} {lam : ℤ} [NeZero (r * 2)] [NeZero r]
    [Indexed (ZMod r × K)] {φ : G →+ ZMod (r * 2) × K} (hφ : Function.Surjective φ)
    (hcard : Fintype.card G = c * Fintype.card (ZMod (r * 2) × K)) (hr : 0 < r) (hi : 0 < i)
    (hc : ∀ x : K, 2 ^ i • x = -x) (hn : (2 : ℤ) ^ 2 ∣ (k : ℤ) - lam) (hcert : CycloFacts 2 r)
    {s s₂ Q t K' : ℤ} (hs : s * s = k + lam * ((Fintype.card G : ℤ) - 1)) (hs₂ : s = 2 * s₂)
    (hQ : 4 * Q = k + lam * (2 * c - 1)) (ht : 2 * t = lam * c) (hK₁ : (K' - s₂) % 2 = 0)
    (hK₂ : (k : ℤ) < 2 * K' + 4) {p e : ℕ} (hp : p.Prime)
    (hpH : Nat.Coprime p (Fintype.card (ZMod r × K))) (he : Q - t = (p : ℤ) ^ e)
    (hnv : halfCheck (Indexed.size (ZMod r × K)) (Indexed.addIdx (ZMod r × K)) c Q t K' p s₂
      = true) :
    ¬ HasSDS G k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨Z, hd, hsum⟩ := exists_halved hD hφ hcard hr hi hc hn hcert hs hs₂ hQ ht hK₁ hK₂
  exact false_of_halfCheck_mult hp hpH he hnv hd hsum

end Halving

open Halving

/-! ### Rows -/

/-- A halving certificate: C28's `EvenCert` and the prime `p` with `Q − t = p^e`. -/
structure HalvingCert where
  ev : EvenCert
  p : ℕ
  e : ℕ
  deriving DecidableEq

/-- `Q = (k + λ (2c − 1)) / 4`. -/
def HalvingCert.Q (w : Row) (h : HalvingCert) : ℤ :=
  (w.k + w.lam * (2 * (h.ev.c w : ℤ) - 1)) / 4

/-- `t = λ c / 2`. -/
def HalvingCert.T (w : Row) (h : HalvingCert) : ℤ := w.lam * h.ev.c w / 2

/-- The hypotheses on the row (all but the search). -/
def HalvingCert.Ok (w : Row) (h : HalvingCert) : Prop :=
  h.ev.Ok w ∧ h.p.Prime ∧ Nat.Coprime h.p (h.ev.r * h.ev.ks.prod) ∧
    h.Q w - h.T w = (h.p : ℤ) ^ h.e

instance HalvingCert.instDecidableOk (w : Row) (h : HalvingCert) : Decidable (h.Ok w) := by
  unfold HalvingCert.Ok; infer_instance

/-- The search for the `p`-fixed halved coset sums on `Grp (r :: ks)`. -/
def HalvingCert.search (w : Row) (h : HalvingCert) : Bool :=
  onGrp (h.ev.r :: h.ev.ks) fun n add =>
    halfCheck n add (h.ev.c w) (h.Q w) (h.T w) h.ev.K h.p (h.ev.s / 2)

/-- A row the halving rule kills has no SDS, whatever `Fintype` instance its group carries. -/
theorem HalvingCert.not_hasSDS {w : Row} {h : HalvingCert} (hok : h.Ok w)
    (hnv : h.search w = true) (inst : Fintype (Grp w.ms)) :
    ¬ @HasSDS (Grp w.ms) _ inst w.k w.lam := by
  obtain ⟨⟨hr, hi, -, hne, hks, hmap, hsurj, hprod, hn, hs, hs2, hQ, ht, hK1, hK2, hpair⟩,
    hp, hpH, he⟩ := hok
  unfold HalvingCert.search HalvingCert.Q HalvingCert.T at hnv
  unfold HalvingCert.Q HalvingCert.T at he
  obtain ⟨hpos, hnv⟩ := onGrp_spec hnv
  unfold EvenCert.c at hQ ht hnv he
  generalize hL : h.ev.ks = L at hne hks hmap hsurj hprod hpos hnv hQ ht hpH he
  obtain ⟨k₀, ks, rfl⟩ := List.exists_cons_of_ne_nil hne
  have : NeZero (h.ev.r * 2) := ⟨(Nat.mul_pos hr two_pos).ne'⟩
  have : NeZero h.ev.r := ⟨hr.ne'⟩
  let _ : Fintype (Grp (k₀ :: ks)) :=
    Grp.fintype _ fun d hd => Nat.pos_of_dvd_of_pos (hks d hd) (by positivity)
  let _ : Indexed (ZMod h.ev.r × Grp (k₀ :: ks)) := Grp.indexed (h.ev.r :: k₀ :: ks) hpos
  let φ : Grp w.ms →+ ZMod (h.ev.r * 2) × Grp (k₀ :: ks) :=
    linMap w.ms (h.ev.r * 2 :: k₀ :: ks) h.ev.A hmap
  have hφ : Function.Surjective φ := linMap_surjective hmap hsurj
  have hcard : Fintype.card (Grp w.ms) = w.ms.prod / (h.ev.r * 2 * (k₀ :: ks).prod) *
      Fintype.card (ZMod (h.ev.r * 2) × Grp (k₀ :: ks)) := by
    rw [Fintype.card_prod, ZMod.card, Grp.card_eq, Grp.card_eq, Nat.div_mul_cancel hprod]
  have hconj (x : Grp (k₀ :: ks)) : 2 ^ h.ev.i • x = -x := by
    have := Grp.nsmul_eq_zero (N := 2 ^ h.ev.i + 1) (k₀ :: ks) hks x
    rw [add_smul, one_smul] at this
    exact eq_neg_of_add_eq_zero_left this
  have hpH' : Nat.Coprime h.p (Fintype.card (ZMod h.ev.r × Grp (k₀ :: ks))) := by
    rw [Fintype.card_prod, ZMod.card, Grp.card_eq]
    exact hpH
  exact not_hasSDS_of_halving hφ hcard hr hi hconj hn
    (MaRows.cycloFacts_of_mem_maPairs hpair) (s := h.ev.s) (s₂ := h.ev.s / 2) (K' := h.ev.K)
    (by rw [hs, Grp.card_eq]) (by omega) (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hQ))
    (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero ht)) hK1 hK2 hp hpH' he hnv

end SignedDifferenceSets
