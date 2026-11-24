module

public import SignedDifferenceSets.Halving
public import SignedDifferenceSets.KleinJoin

/-!
# The halved join for `U = Z2 × Z(2^a)` (G2 angle 4, R91)

`ψ : G →+ ZMod (2r) × K` with fibres `c` (`2` self-conjugate on `K`, `4 ∣ n = k − λ`, `n = 4m²`)
and a form `ε : G →+ ZMod 2` with `ε u = 1` for some `u ∈ ker ψ`. Along `G → ZMod r × K` the
contraction `P` and the twist `M = twist ε` are even (Ma's step on `ψ`'s coset sums and twisted
coset sums, `Ma.dvd_sub_of_autocorr`), and `Z¹ = P / 2`, `Zᵏ = M / 2` meet `VecDemands` with
autocorrelations `m² δ + t` and `m² δ`; since `Z¹ ± Zᵏ` are `D`'s sums over `ε = 0` and `ε = 1`
in a fibre, `|Z¹| + |Zᵏ| ≤ c` pointwise (`exists_halfPair`). With `m² = p^e` (`p` prime to
`r |K|`), C9 for integer vectors fixes a translate of each by `x ↦ p x`, so up to sign each lies
in the complete list of `halfListCheck`. No SDS when no entries of the two lists and relative
shift meet the box (`halfJoinV`, `false_of_halfPair`); rows `HalfPairCert.not_hasSDS`.
-/

@[expose] public section

namespace SignedDifferenceSets

section MaStep

open Polynomial Ma SylowTrace

/-- C21's divisibility step for any integer vector `Y` on `ZMod (r p) × K` with autocorrelation
`N δ + μ`, `p^e ∣ N`: `p^b ∣ Y(x + r, k) − Y(x, k)` for `2b ≤ e`. -/
theorem Ma.dvd_sub_of_autocorr {K : Type} [AddCommGroup K] [Fintype K] [DecidableEq K]
    {p r i e b : ℕ} [hp : Fact p.Prime] [NeZero (r * p)] (hr : 0 < r) (hi : 0 < i)
    (hc : ∀ x : K, p ^ i • x = -x) {N μ : ℤ} (hn : (p : ℤ) ^ e ∣ N) (hb : 2 * b ≤ e)
    (hcert : CycloFacts p r) {Y : ZMod (r * p) × K → ℤ}
    (hY : ∀ g, ∑ h, Y h * Y (h + g) = (if g = 0 then N else 0) + μ) (x : ZMod (r * p))
    (kk : K) : (p : ℤ) ^ b ∣ Y (x + (r : ZMod (r * p)), kk) - Y (x, kk) := by
  have hp1 : 1 < p := hp.out.one_lt
  have hp0 : p ≠ 0 := by omega
  have hrp : 1 < r * p := lt_of_lt_of_le hp1 (Nat.le_mul_of_pos_left p hr)
  set y := psiHom (K := K) p r (ofFun Y) with hydef
  have hnorm : y * conj p r y = ((N : ℤ) : A K p r) := psiHom_mul_conj hp0 hrp hY
  obtain ⟨yc, zc, hpc, hzc⟩ := hcert (A K p r) (AdjoinRoot.root _) sum_root_pow
  obtain ⟨n', hn'⟩ := hn
  have hN : y * conj p r y =
      (AdjoinRoot.root (psi (Rg K) p r) - 1) ^ ((p - 1) * r * e) * (yc ^ e * n') := by
    rw [hnorm, hn', Int.cast_mul, Int.cast_pow, Int.cast_natCast, hpc, mul_pow, ← pow_mul]
    ring
  have hM : 2 * ((p - 1) * r * b) ≤ (p - 1) * r * e := by
    have := Nat.mul_le_mul_left ((p - 1) * r) hb
    nlinarith [this]
  obtain ⟨z, hz⟩ := exists_pow_mul hp0 hi hc hN _ hM
  have hy : y = (p : A K p r) ^ b * (zc ^ b * z) := by
    rw [hz, pow_mul, hzc, mul_pow]
    ring
  obtain ⟨W, hW⟩ := psiHom_surjective (K := K) hrp (zc ^ b * z)
  set E := ofFun Y - ((p : ℤ) ^ b) • W with hEdef
  have hker : psiHom p r E = 0 := by
    rw [hEdef, map_sub, map_zsmul, hW, ← hydef, hy, zsmul_eq_mul, Int.cast_pow, Int.cast_natCast,
      sub_self]
  have e1 := coeff_add_of_psiHom_eq_zero hp1 hr hker x kk
  simp only [hEdef, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_smul, Finsupp.coe_sub,
    Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coeff_ofFun] at e1
  exact ⟨W.coeff (x + (r : ZMod (r * p)), kk) - W.coeff (x, kk), by linear_combination e1⟩

end MaStep

namespace HalvedJoin

open CosetSearch OrbitSearch KleinTomography KleinJoin Halving

/-! ### The list of halved vectors -/

/-- `halfCheck` whose survivors must lie in `L` (shifted class values in class order). -/
def halfListCheck (v : ℕ) (add : ℕ → ℕ → ℕ) (c : ℕ) (Q T K : ℤ) (t : ℕ) (s : ℤ)
    (L : List (List ℕ)) : Bool :=
  cycLabelsOK v add t &&
    valSearchL (shiftWs v add t) c Q.toNat K.toNat (s + c * v).toNat T L
      (sortedCls v add t) (wsumN (fun _ => 1) (sortedCls v add t)) [] 0 0 0 K.toNat

/-- `halfListCheck` lists every `f` fixed by `t` with `|f| ≤ c`, `Σ f = s`, `Σ f² = Q`,
`Σ |f| ≤ K`, `K − Σ |f|` even and correlation `T` at every shift. -/
theorem halfListCheck_sound {v : ℕ} {add : ℕ → ℕ → ℕ} {c : ℕ} {Q T K : ℤ} {t : ℕ} {s : ℤ}
    {L : List (List ℕ)} (h : halfListCheck v add c Q T K t s L = true) (f : ℕ → ℤ)
    (hb : ∀ y < v, |f y| ≤ c) (hinv : ∀ y < v, f (mulIdx add y t t) = f y)
    (hs : ∑ y ∈ Finset.range v, f y = s) (hq : ∑ y ∈ Finset.range v, f y * f y = Q)
    (ha : ∑ y ∈ Finset.range v, |f y| ≤ K)
    (hp : (K - ∑ y ∈ Finset.range v, |f y|) % 2 = 0)
    (hadd : ∀ y g, y < v → g < v → add y g < v)
    (hcorr : ∀ g, 0 < g → g < v → ∑ y ∈ Finset.range v, f y * f (add y g) = T) :
    (sortedCls v add t).map (fun cz => shiftVal c (f cz.1)) ∈ L := by
  have hK0 : 0 ≤ K := le_trans (Finset.sum_nonneg fun y _ => abs_nonneg (f y)) ha
  obtain ⟨K', rfl⟩ := Int.eq_ofNat_of_zero_le hK0
  have hQ0 : 0 ≤ Q := hq ▸ Finset.sum_nonneg fun y _ => mul_self_nonneg (f y)
  obtain ⟨Q', rfl⟩ := Int.eq_ofNat_of_zero_le hQ0
  simp only [halfListCheck, Int.toNat_natCast, Bool.and_eq_true] at h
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
  have hk := valSearchL_sound f _ _ [] 0 0 0 K' hv rfl hb' (by rw [zero_add, hsu])
    (by rw [zero_add, hsq]) (by rw [zero_add]; exact ha') (by rw [zero_add]; omega)
    (Nat.le_add_right _ _)
  simp only [List.reverse_nil, List.nil_append] at hk
  refine hk.resolve_left fun hk => ?_
  have hsl : unshift c ((sortedCls v add t).map fun cz => shiftVal c (f cz.1)) =
      ((sortedCls v add t).map Prod.fst).map f := by
    simp only [unshift, List.map_map]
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

/-- `halfListCheck`'s search from a node. -/
def halfListRun (v : ℕ) (add : ℕ → ℕ → ℕ) (c : ℕ) (Q T K : ℤ) (t : ℕ) (s : ℤ)
    (L : List (List ℕ)) (n : Node) : Bool :=
  n.runL (shiftWs v add t) c Q.toNat K.toNat (s + c * v).toNat T L

theorem halfListCheck_of_nodes {v : ℕ} {add : ℕ → ℕ → ℕ} {c : ℕ} {Q T K : ℤ} {t : ℕ} {s : ℤ}
    {L : List (List ℕ)} {d : ℕ} (hl : cycLabelsOK v add t = true)
    (h : ∀ n ∈ halfNodes v add c Q K t s d, halfListRun v add c Q T K t s L n = true) :
    halfListCheck v add c Q T K t s L = true := by
  rw [halfListCheck, hl, Bool.true_and]
  exact valSearchL_of_frontier d _ _ _ _ _ _ _ h

/-- The nodes `a, …, b − 1` of the split list search pass. -/
def halfListSlice (ds : List ℕ) (c : ℕ) (Q T K : ℤ) (t : ℕ) (s : ℤ) (L : List (List ℕ))
    (d a b : ℕ) : Bool :=
  onGrp ds fun v add =>
    sliceOK (halfNodes v add c Q K t s d) (halfListRun v add c Q T K t s L) a b

/-- The list search from `halfTop` and slices `[0, c₁), [c₁, c₂), …` of the nodes `d` levels
down. -/
theorem halfList_of_slices {ds : List ℕ} {c : ℕ} {Q T K : ℤ} {t : ℕ} {s : ℤ}
    {L : List (List ℕ)} {d : ℕ} (cuts : List ℕ)
    (htop : halfTop ds c Q K t s d (lastCut 0 cuts) = true)
    (hsl : SlicesPass (halfListSlice ds c Q T K t s L d) (0 :: cuts)) :
    onGrp ds (fun v add => halfListCheck v add c Q T K t s L) = true := by
  obtain ⟨hds, htop⟩ := onGrp_spec htop
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htop
  have e : halfListSlice ds c Q T K t s L d = fun a b =>
      sliceOK (halfNodes (@Indexed.size (Grp ds) _ (Grp.indexed ds hds))
        (@Indexed.addIdx (Grp ds) _ (Grp.indexed ds hds)) c Q K t s d)
        (halfListRun (@Indexed.size (Grp ds) _ (Grp.indexed ds hds))
          (@Indexed.addIdx (Grp ds) _ (Grp.indexed ds hds)) c Q T K t s L) a b := by
    funext a b
    simp only [halfListSlice, onGrp, dite_eq_left hds]
  rw [e] at hsl
  simp only [onGrp, dite_eq_left hds]
  exact halfListCheck_of_nodes htop.1 fun n hn =>
    all_of_slices cuts 0 hsl htop.2 n (by rwa [List.drop_zero])

/-! ### The join -/

/-- Every translate (by `γ`) of every vector of `VL`. -/
def shifts (v : ℕ) (add : ℕ → ℕ → ℕ) (VL : List (List ℤ)) : List (List ℤ) :=
  VL.flatMap fun E => (List.range v).map fun γ => transl v add E γ 1

/-- `|a| + |b| ≤ C`. -/
def boxOK (C a b : ℤ) : Bool := decide (|a| + |b| ≤ C)

/-- No vector of `VL₁` and translate of a vector of `VL₂` meet `|a| + |b| ≤ C` at every point. -/
def halfJoinV (v : ℕ) (add : ℕ → ℕ → ℕ) (C : ℤ) (VL₁ VL₂ : List (List ℤ)) : Bool :=
  VL₁.all fun E₁ => (shifts v add VL₂).all fun E₂ => !all2 (boxOK C) E₁ E₂

theorem length_vecOf (v : ℕ) (add : ℕ → ℕ → ℕ) (t c : ℕ) (us : List ℕ) :
    (vecOf v add t c us).length = v := by
  simp [vecOf]

/-! ### On a group -/

section Group

variable {H : Type*} [AddCommGroup H] [Fintype H] [Indexed H]

/-- Every `a : H → ℤ` fixed by `x ↦ t x` with `VecDemands c Q T K` and `Σ a = s` is in the list
`halfListCheck` was given. -/
theorem mem_of_halfListCheck {c : ℕ} {Q T K : ℤ} {t : ℕ} {s : ℤ} {L : List (List ℕ)}
    (h : halfListCheck (Indexed.size H) (Indexed.addIdx H) c Q T K t s L = true) {a : H → ℤ}
    (hd : VecDemands c Q T K a) (ht : ∀ x, a (t • x) = a x) (hs : ∑ x, a x = s) :
    (sortedCls (Indexed.size H) (Indexed.addIdx H) t).map
      (fun cz => shiftVal c (natFun a cz.1)) ∈ L := by
  classical
  have hsum (F : ℤ → ℤ) : ∑ y ∈ Finset.range (Indexed.size H), F (natFun a y) = ∑ x, F (a x) := by
    rw [← sum_equiv (G := H) fun y => F (natFun a y)]
    simp only [natFun_equiv]
  obtain ⟨hinv, hb⟩ := natFun_facts ht hd.bound
  refine halfListCheck_sound h (natFun a) hb hinv ?_ ?_ ?_ ?_ (fun y g hy hg => ?_)
    (fun g hg0 hg => ?_)
  · rw [← hs]
    exact hsum fun x => x
  · rw [hsum fun x => x * x]
    exact hd.sq
  · rw [hsum fun x => |x|]
    exact hd.abs
  · rw [hsum fun x => |x|]
    exact hd.parity
  · exact addIdx_lt hy hg
  · obtain ⟨gH, rfl⟩ := exists_equiv_eq hg
    have hne : gH ≠ 0 := by
      rintro rfl
      rw [Indexed.equiv_zero] at hg0
      omega
    rw [← hd.corr gH hne,
      ← sum_equiv (G := H) fun y => natFun a y * natFun a (Indexed.addIdx H y (Indexed.equiv gH))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Indexed.equiv_add, natFun_equiv, natFun_equiv]

omit [Indexed H] in
theorem VecDemands.sign {c : ℕ} {Q T K : ℤ} {b : H → ℤ} (hb : VecDemands c Q T K b) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) : VecDemands c Q T K (fun h => σ * b h) := by
  rcases hσ with rfl | rfl
  · simpa only [one_mul] using hb
  · simpa only [neg_one_mul] using hb.neg

/-- A translate of `b` fixed by `t`, signed so that its sum is `s`, lies in the list of a passing
`halfListCheck` and is read back by `entryVal`. -/
theorem exists_halfEntry {c : ℕ} {Q T K : ℤ} {t : ℕ} {s : ℤ} {L : List (List ℕ)}
    (hL : halfListCheck (Indexed.size H) (Indexed.addIdx H) c Q T K t s L = true)
    {b : H → ℤ} {b₀ : H} (hd : VecDemands c Q T K b) (hfix : ∀ x, b (t • x + b₀) = b (x + b₀))
    (hs : (∑ x, b x) * (∑ x, b x) = s * s) :
    ∃ us ∈ L, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ x : H,
      entryVal (Indexed.size H) (Indexed.addIdx H) t c us (Indexed.equiv x) = σ * b (x + b₀) := by
  obtain ⟨σ, hσ, hσs⟩ := sign_of_mul_self hs
  let b' : H → ℤ := fun x => σ * b (x + b₀)
  have hd' : VecDemands c Q T K b' := VecDemands.sign (hd.translate b₀) hσ
  have ht' : ∀ x, b' (t • x) = b' x := fun x => by simp only [b', hfix]
  have hs' : ∑ x, b' x = s := by
    simp only [b']
    rw [← Finset.mul_sum, Fintype.sum_equiv (Equiv.addRight b₀) (fun x => b (x + b₀)) b
      fun _ => rfl, hσs]
  refine ⟨_, mem_of_halfListCheck hL hd' ht' hs', σ, hσ, fun x => ?_⟩
  simp only [halfListCheck, Bool.and_eq_true] at hL
  obtain ⟨hinv, hb⟩ := natFun_facts ht' hd'.bound
  rw [entryVal_eq hL.1 hinv hb (Indexed.equiv x).isLt, natFun_equiv]

omit [Indexed H] in
/-- C9 for a halved vector: `Q − T = p^e`, `p` prime to `|H|`, fixes a translate by `x ↦ p x`. -/
theorem exists_fixed_translate {c : ℕ} {Q T K : ℤ} {a : H → ℤ} (hd : VecDemands c Q T K a)
    {p e : ℕ} (hp : p.Prime) (hpH : Nat.Coprime p (Fintype.card H))
    (he : Q - T = (p : ℤ) ^ e) : ∃ b : H, ∀ x, a (p • x + b) = a (x + b) := by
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
  refine ⟨b, hb p hpH fun q hq hqd => ⟨1, fun x => ?_⟩⟩
  rw [he] at hqd
  have h1 : q ∣ p ^ e := by exact_mod_cast hqd
  rw [(Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h1), pow_one]

/-- No `Z₁`, `Z₂` on `H` with `|Z₁| + |Z₂| ≤ C` pointwise, each `p`-fixed up to translation and
sign in the lists of `halfListCheck`, when `halfJoinV` passes. -/
theorem false_of_halfJoin {c : ℕ} {Q₁ T₁ K₁ Q₂ T₂ K₂ s₁ s₂ : ℤ} {p e₁ e₂ : ℕ} (hp : p.Prime)
    (hpH : Nat.Coprime p (Fintype.card H)) (he₁ : Q₁ - T₁ = (p : ℤ) ^ e₁)
    (he₂ : Q₂ - T₂ = (p : ℤ) ^ e₂) {L₁ L₂ : List (List ℕ)} {VL₁ VL₂ : List (List ℤ)}
    (h₁ : halfListCheck (Indexed.size H) (Indexed.addIdx H) c Q₁ T₁ K₁ p s₁ L₁ = true)
    (h₂ : halfListCheck (Indexed.size H) (Indexed.addIdx H) c Q₂ T₂ K₂ p s₂ L₂ = true)
    (hv₁ : L₁.map (vecOf (Indexed.size H) (Indexed.addIdx H) p c) = VL₁)
    (hv₂ : L₂.map (vecOf (Indexed.size H) (Indexed.addIdx H) p c) = VL₂)
    (hj : halfJoinV (Indexed.size H) (Indexed.addIdx H) c VL₁ VL₂ = true)
    {Z₁ Z₂ : H → ℤ} (hd₁ : VecDemands c Q₁ T₁ K₁ Z₁) (hd₂ : VecDemands c Q₂ T₂ K₂ Z₂)
    (hs₁ : ∑ x, Z₁ x = s₁ ∨ ∑ x, Z₁ x = -s₁) (hs₂ : ∑ x, Z₂ x = s₂ ∨ ∑ x, Z₂ x = -s₂)
    (hbox : ∀ x, |Z₁ x| + |Z₂ x| ≤ c) : False := by
  have hsq (Z : H → ℤ) (s : ℤ) (h : ∑ x, Z x = s ∨ ∑ x, Z x = -s) :
      (∑ x, Z x) * (∑ x, Z x) = s * s := by
    rcases h with h | h <;> rw [h]
    ring
  obtain ⟨b₁, hb₁⟩ := exists_fixed_translate hd₁ hp hpH he₁
  obtain ⟨b₂, hb₂⟩ := exists_fixed_translate hd₂ hp hpH he₂
  obtain ⟨u₁, hu₁, σ, hσ, hv₁'⟩ := exists_halfEntry h₁ hd₁ hb₁ (hsq Z₁ s₁ hs₁)
  obtain ⟨u₂, hu₂, τ, hτ, hv₂'⟩ := exists_halfEntry h₂ hd₂ hb₂ (hsq Z₂ s₂ hs₂)
  set v := Indexed.size H
  set add := Indexed.addIdx H
  have hE₁ : vecOf v add p c u₁ ∈ VL₁ := hv₁ ▸ List.mem_map_of_mem hu₁
  have hE₂ : transl v add (vecOf v add p c u₂) (Indexed.equiv (b₁ - b₂)) 1 ∈
      shifts v add VL₂ := by
    simp only [shifts, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨_, hv₂ ▸ List.mem_map_of_mem hu₂, _, (Indexed.equiv (b₁ - b₂)).isLt, rfl⟩
  simp only [halfJoinV, List.all_eq_true, Bool.not_eq_true'] at hj
  have h := hj _ hE₁ _ hE₂
  rw [all2_of _ _ (by rw [length_vecOf, length_transl]) fun y hy => ?_] at h
  · exact absurd h (by decide)
  rw [length_vecOf] at hy
  obtain ⟨x, rfl⟩ := exists_equiv_eq hy
  rw [getD_vecOf hy, getD_transl hy, getD_vecOf (addIdx_lt hy (Indexed.equiv _).isLt),
    ← Indexed.equiv_add, hv₁', hv₂', one_mul, show x + (b₁ - b₂) + b₂ = x + b₁ by abel,
    boxOK, decide_eq_true_eq, abs_mul, abs_mul]
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> simpa using hbox (x + b₁)

end Group

/-! ### The halved contraction and twist -/

/-- Halving an even vector `W` with `|W| ≤ 2c`, `Σ W² = 4Q`, correlation `4t` and
`(Σ W)² = 4 s₂²`: `W / 2` meets `VecDemands c Q t K₀` and has sum `±s₂`. -/
theorem halve_demands {L : Type*} [AddCommGroup L] [Fintype L] {W : L → ℤ}
    (hW : ∀ y, (2 : ℤ) ∣ W y) {c k : ℕ} {Q t K₀ s₂ : ℤ} (hb : ∀ y, |W y| ≤ 2 * c)
    (hsq : ∑ y, W y * W y = 4 * Q) (hcorr : ∀ g, g ≠ 0 → ∑ y, W y * W (y + g) = 4 * t)
    (habs : ∑ y, |W y| ≤ k) (hsum : (∑ y, W y) * (∑ y, W y) = 4 * (s₂ * s₂))
    (hK₁ : (K₀ - s₂) % 2 = 0) (hK₂ : (k : ℤ) < 2 * K₀ + 4) :
    VecDemands c Q t K₀ (fun y => W y / 2) ∧ (∑ y, W y / 2 = s₂ ∨ ∑ y, W y / 2 = -s₂) := by
  set Z : L → ℤ := fun y => W y / 2 with hZdef
  have hZ : ∀ y, W y = 2 * Z y := fun y => (Int.mul_ediv_cancel' (hW y)).symm
  have hZsq : ∑ y, Z y * Z y = Q := by
    have e : ∑ y, W y * W y = 4 * ∑ y, Z y * Z y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [hZ y]; ring
    linarith
  have hZcorr : ∀ g, g ≠ 0 → ∑ y, Z y * Z (y + g) = t := by
    intro g hg
    have e : ∑ y, W y * W (y + g) = 4 * ∑ y, Z y * Z (y + g) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [hZ y, hZ (y + g)]; ring
    linarith [hcorr g hg]
  have hZabs : 2 * ∑ y, |Z y| ≤ k := by
    have e : ∑ y, |W y| = 2 * ∑ y, |Z y| := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [hZ y, abs_mul]; norm_num
    linarith
  have hsumZ : (∑ y, Z y) * (∑ y, Z y) = s₂ * s₂ := by
    have e : ∑ y, W y = 2 * ∑ y, Z y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => hZ y
    rw [e] at hsum
    linarith
  have hsum' : ∑ y, Z y = s₂ ∨ ∑ y, Z y = -s₂ := mul_self_eq_mul_self_iff.1 hsumZ
  have hpar : (∑ y, |Z y| - ∑ y, Z y) % 2 = 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Int.emod_eq_zero_of_dvd (Finset.dvd_sum fun y _ => ?_)
    rcases abs_choice (Z y) with h | h <;> rw [h]
    · simp
    · exact ⟨-Z y, by ring⟩
  have hparS : (∑ y, |Z y| - s₂) % 2 = 0 := by
    rcases hsum' with h | h
    · rw [← h]; exact hpar
    · have e : ∑ y, |Z y| - s₂ = (∑ y, |Z y| - ∑ y, Z y) - 2 * s₂ := by rw [h]; ring
      rw [e]; omega
  refine ⟨⟨fun y => ?_, hZsq, hZcorr, by omega, by omega⟩, hsum'⟩
  have h2 := hb y
  rw [hZ y, abs_mul, abs_two] at h2
  linarith

/-- `twist` along a composite map sums the twists over the fibre. -/
theorem twist_comp {G H L : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
    [DecidableEq H] [AddCommGroup L] [DecidableEq L] (ε : G →+ ZMod 2) (φ : G →+ H)
    (ψ : H →+ L) (D : G → SignType) (l : L) :
    twist ε (ψ.comp φ) D l = ∑ h ∈ Finset.univ.filter (fun h => ψ h = l), twist ε φ D h := by
  simp only [twist, fibre, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun x => ψ (φ x) = l))
    (t := Finset.univ.filter (fun h => ψ h = l)) (g := φ) (fun x hx => by simpa using hx)]
  refine Finset.sum_congr rfl fun h hh => Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
  constructor
  · exact fun hx => hx.2
  · intro hx
    exact ⟨by rw [hx, hh], hx⟩

theorem one_add_bitSign_mul (a b : ZMod 2) :
    1 + bitSign a * bitSign b = if b = a then 2 else 0 := by
  revert a b; decide

theorem zmod_two_ne_zero_iff (e : ZMod 2) : ¬ e = 0 ↔ e = 1 := by
  revert e; decide

theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem abs_add_abs_le {a b C : ℤ} (h₁ : |a + b| ≤ C) (h₂ : |a - b| ≤ C) : |a| + |b| ≤ C := by
  rw [abs_le] at h₁ h₂
  rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases abs_cases b with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
    rw [ha, hb] <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

theorem abs_sum_sign_le {G : Type*} (S : Finset G) (D : G → SignType) :
    |∑ x ∈ S, (D x : ℤ)| ≤ S.card := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rcases D x with _ | _ | _ <;> simp

section Pair

variable {G K : Type} [AddCommGroup G] [Fintype G] [AddCommGroup K] [Fintype K]

/-- G1 and G3 for `|K| = 2` (R91): the halved contraction `Z₁` and the halved twist `Z₂` along
`G → ZMod r × K` meet `VecDemands` (autocorrelations `m² δ + t` and `m² δ`), have sums `±s₂` and
`±m`, and `|Z₁| + |Z₂| ≤ c` pointwise. -/
theorem exists_halfPair {r i c k : ℕ} {lam : ℤ} [NeZero (r * 2)] [NeZero r] {D : G → SignType}
    (hD : IsSDS k lam D) {ψ : G →+ ZMod (r * 2) × K} (hψ : Function.Surjective ψ)
    (hcard : Fintype.card G = c * Fintype.card (ZMod (r * 2) × K)) (hr : 0 < r) (hi : 0 < i)
    (hc : ∀ x : K, 2 ^ i • x = -x) (hn : (2 : ℤ) ^ 2 ∣ (k : ℤ) - lam) (hcert : CycloFacts 2 r)
    (ε : G →+ ZMod 2) {u : G} (hu : ψ u = 0) (hεu : ε u = 1) {s s₂ m Q t K₁ K₂ : ℤ}
    (hs : s * s = k + lam * ((Fintype.card G : ℤ) - 1)) (hs₂ : s = 2 * s₂)
    (hQ : 4 * Q = k + lam * (2 * c - 1)) (ht : 2 * t = lam * c) (hm : 4 * (m * m) = k - lam)
    (hK₁ : (K₁ - s₂) % 2 = 0) (hK₁' : (k : ℤ) < 2 * K₁ + 4) (hK₂ : (K₂ - m) % 2 = 0)
    (hK₂' : (k : ℤ) < 2 * K₂ + 4) :
    ∃ Z₁ Z₂ : ZMod r × K → ℤ, VecDemands c Q t K₁ Z₁ ∧ (∑ y, Z₁ y = s₂ ∨ ∑ y, Z₁ y = -s₂) ∧
      VecDemands c (m * m) 0 K₂ Z₂ ∧ (∑ y, Z₂ y = m ∨ ∑ y, Z₂ y = -m) ∧
      ∀ y, |Z₁ y| + |Z₂ y| ≤ c := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set ρ : ZMod (r * 2) × K →+ ZMod r × K :=
    ((ZMod.castHom (dvd_mul_right r 2) (ZMod r)).toAddMonoidHom).prodMap (AddMonoidHom.id K)
    with hρdef
  have hρ : Function.Surjective ρ := by
    rintro ⟨a, b⟩
    obtain ⟨a', ha'⟩ := ZMod.ringHom_surjective (ZMod.castHom (dvd_mul_right r 2) (ZMod r)) a
    exact ⟨(a', b), by simp [hρdef, ha']⟩
  set w : ZMod (r * 2) × K := ((r : ZMod (r * 2)), 0) with hw
  have hrv : ((r : ℕ) : ZMod (r * 2)).val = r :=
    ZMod.val_cast_of_lt (lt_mul_of_one_lt_right hr one_lt_two)
  have hw0 : w ≠ 0 := by
    intro h
    have := congrArg (fun z => (Prod.fst z).val) h
    simp only [hw, Prod.fst_zero, ZMod.val_zero, hrv] at this
    omega
  have hρw : ρ w = 0 := by
    simp [hρdef, hw]
  set χ := ρ.comp ψ with hχdef
  have hχ : Function.Surjective χ := hρ.comp hψ
  have hχu : χ u = 0 := by rw [hχdef, AddMonoidHom.comp_apply, hu, map_zero]
  have hcardH : Fintype.card (ZMod (r * 2) × K) = 2 * Fintype.card (ZMod r × K) := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card]
    ring
  have hcard2 : Fintype.card G = (2 * c) * Fintype.card (ZMod r × K) := by
    rw [hcard, hcardH]; ring
  have hfibρ : ∀ h : ZMod (r * 2) × K,
      Finset.univ.filter (fun h' => ρ h' = ρ h) = {h, h + w} := by
    intro h
    symm
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [map_add, hρw]
    · have h2 := card_fibre_eq hρ hcardH (ρ h)
      rw [fibre] at h2
      rw [h2, Finset.card_pair (fun e => hw0 (by simpa using e.symm))]
  set P := contract χ D with hPdef
  set M := twist ε χ D with hMdef
  have hP : ∀ h, P (ρ h) = contract ψ D h + contract ψ D (h + w) := by
    intro h
    rw [hPdef, hχdef, contract_comp, hfibρ h,
      Finset.sum_pair (fun e => hw0 (by simpa using e.symm))]
  have hM : ∀ h, M (ρ h) = twist ε ψ D h + twist ε ψ D (h + w) := by
    intro h
    rw [hMdef, hχdef, twist_comp, hfibρ h,
      Finset.sum_pair (fun e => hw0 (by simpa using e.symm))]
  -- Ma's step on `ψ`'s coset sums and twisted coset sums
  have hdivP : ∀ h, (2 : ℤ) ∣ contract ψ D (h + w) - contract ψ D h := by
    rintro ⟨x, kk⟩
    have := Ma.dvd_contract_sub (b := 1) (e := 2) hψ hcard hr hi hc hn (by norm_num) hcert hD x kk
    simpa [hw] using this
  have hdivM : ∀ h, (2 : ℤ) ∣ twist ε ψ D (h + w) - twist ε ψ D h := by
    rintro ⟨x, kk⟩
    have := Ma.dvd_sub_of_autocorr (p := 2) (b := 1) (e := 2) (μ := 0) hr hi hc hn
      (by norm_num) hcert (Y := twist ε ψ D)
      (fun g => by rw [add_zero]; exact twist_autocorr_of_isSDS hD ε ψ hu hεu g) x kk
    simpa [hw] using this
  have hPeven : ∀ y, (2 : ℤ) ∣ P y := by
    intro y
    obtain ⟨h, rfl⟩ := hρ y
    obtain ⟨q, hq⟩ := hdivP h
    exact ⟨contract ψ D h + q, by rw [hP h]; linarith⟩
  have hMeven : ∀ y, (2 : ℤ) ∣ M y := by
    intro y
    obtain ⟨h, rfl⟩ := hρ y
    obtain ⟨q, hq⟩ := hdivM h
    exact ⟨twist ε ψ D h + q, by rw [hM h]; linarith⟩
  have hfib := card_fibre_eq hχ hcard2
  have hc1 : 1 ≤ 2 * c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · have := (Fintype.card_pos : 0 < Fintype.card G)
      rw [hcard, h0, zero_mul] at this
      omega
    · omega
  -- the halved contraction
  obtain ⟨hd₁, hs₁⟩ := halve_demands (k := k) (t := t) (K₀ := K₁) (s₂ := s₂) hPeven
    (fun y => by have := abs_contract_le χ D y; rw [hfib] at this; exact_mod_cast this)
    (by
      rw [hD.contract_sq χ, hfib 0, Nat.cast_sub hc1, hQ]
      push_cast
      ring)
    (fun g hg => by
      rw [hD.contract_autocorr χ g hg, hfib]
      push_cast
      linear_combination (-2 : ℤ) * ht)
    (hD.sum_abs_contract_le χ)
    (by
      have e : ((2 * c : ℕ) : ℤ) * Fintype.card (ZMod r × K) = Fintype.card G := by
        rw [hcard2]; push_cast; ring
      rw [← sq, hD.sum_contract_sq χ hχ hcard2, e, ← hs, hs₂]
      ring)
    hK₁ hK₁'
  -- the halved twist
  have habsM : ∑ y, |M y| ≤ k := by
    calc ∑ y, |M y|
        ≤ ∑ y, ∑ x ∈ fibre χ y, |bitSign (ε x) * (D x : ℤ)| :=
          Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
      _ = k := by
          simp only [abs_mul, abs_bitSign, one_mul]
          rw [sum_fibre, hD.sum_abs]
  obtain ⟨hd₂, hs₂'⟩ := halve_demands (k := k) (t := 0) (K₀ := K₂) (s₂ := m) hMeven
    (fun y => by have := abs_twist_le ε χ D y; rw [hfib] at this; exact_mod_cast this)
    (by rw [hMdef, twist_sq_of_isSDS hD ε χ hχu hεu, ← hm])
    (fun g hg => by
      rw [hMdef, twist_autocorr_of_isSDS hD ε χ hχu hεu g, ite_eq_right hg]
      ring)
    habsM
    (by rw [hMdef, twist_sum_sq_of_isSDS hD ε χ hχu hεu, ← hm])
    hK₂ hK₂'
  refine ⟨_, _, hd₁, hs₁, hd₂, hs₂', fun y => ?_⟩
  -- the box: `P ± M` are twice `D`'s sums over `ε = 0` and `ε = 1` in the fibre
  set F := fibre χ y with hF
  have hsplit : ∀ a : ZMod 2,
      P y + bitSign a * M y = 2 * ∑ x ∈ F.filter (fun x => ε x = a), (D x : ℤ) := by
    intro a
    have hPy : P y = ∑ x ∈ F, (D x : ℤ) := rfl
    have hMy : M y = ∑ x ∈ F, bitSign (ε x) * (D x : ℤ) := rfl
    rw [hPy, hMy, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have := one_add_bitSign_mul a (ε x)
    split_ifs at this ⊢ <;> linear_combination (D x : ℤ) * this
  have hcnt : ∀ a : ZMod 2, (F.filter (fun x => ε x = a)).card = c := by
    have hbij : ∀ a : ZMod 2,
        (F.filter (fun x => ε x = a)).card = (F.filter (fun x => ε x = a + 1)).card := by
      intro a
      refine Finset.card_bij' (fun x _ => x + u) (fun x _ => x - u) (fun x hx => ?_)
        (fun x hx => ?_) (fun x _ => add_sub_cancel_right x u) (fun x _ => sub_add_cancel x u)
      · simp only [hF, fibre, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨by rw [map_add, hχu, add_zero, hx.1], by rw [map_add, hx.2, hεu]⟩
      · simp only [hF, fibre, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        refine ⟨by rw [map_sub, hχu, sub_zero, hx.1], ?_⟩
        rw [map_sub, hx.2, hεu]
        ring
    have htot := Finset.card_filter_add_card_filter_not (s := F) (fun x => ε x = 0)
    rw [hF, hfib] at htot
    have hneg : F.filter (fun x => ¬ ε x = 0) = F.filter (fun x => ε x = 1) := by
      refine Finset.filter_congr fun x _ => ?_
      exact zmod_two_ne_zero_iff (ε x)
    rw [← hF, hneg] at htot
    have h01 := hbij 0
    rw [zero_add] at h01
    intro a
    rcases zmod_two_cases a with rfl | rfl <;> omega
  have hbd : ∀ a : ZMod 2, |P y + bitSign a * M y| ≤ 2 * c := by
    intro a
    rw [hsplit a, abs_mul, abs_two]
    have := abs_sum_sign_le (F.filter (fun x => ε x = a)) D
    rw [hcnt a] at this
    linarith
  have h0 := hbd 0
  have h1 := hbd 1
  simp only [bitSign, ↓reduceIte, one_mul, neg_one_mul, one_ne_zero] at h0 h1
  have eP := Int.mul_ediv_cancel' (hPeven y)
  have eM := Int.mul_ediv_cancel' (hMeven y)
  refine abs_add_abs_le ?_ ?_
  · have e : P y + M y = 2 * (P y / 2 + M y / 2) := by omega
    rw [e, abs_mul, abs_two] at h0
    linarith
  · have e : P y + -M y = 2 * (P y / 2 - M y / 2) := by omega
    rw [e, abs_mul, abs_two] at h1
    linarith

end Pair

/-- The halved join kills: no SDS when the lists of `halfListCheck` hold every `p`-fixed halved
contraction and halved twist (up to translation and sign) and `halfJoinV` pairs none of them. -/
theorem false_of_halfPair {G K : Type} [AddCommGroup G] [Fintype G] [AddCommGroup K] [Fintype K]
    {r i c k : ℕ} {lam : ℤ} [NeZero (r * 2)] [NeZero r] [Indexed (ZMod r × K)]
    {D : G → SignType} (hD : IsSDS k lam D) {ψ : G →+ ZMod (r * 2) × K}
    (hψ : Function.Surjective ψ) (hcard : Fintype.card G = c * Fintype.card (ZMod (r * 2) × K))
    (hr : 0 < r) (hi : 0 < i) (hc : ∀ x : K, 2 ^ i • x = -x) (hn : (2 : ℤ) ^ 2 ∣ (k : ℤ) - lam)
    (hcert : CycloFacts 2 r) (ε : G →+ ZMod 2) {u : G} (hu : ψ u = 0) (hεu : ε u = 1)
    {s s₂ m Q t K₁ K₂ : ℤ} (hs : s * s = k + lam * ((Fintype.card G : ℤ) - 1))
    (hs₂ : s = 2 * s₂) (hQ : 4 * Q = k + lam * (2 * c - 1)) (ht : 2 * t = lam * c)
    (hm : 4 * (m * m) = k - lam) (hK₁ : (K₁ - s₂) % 2 = 0) (hK₁' : (k : ℤ) < 2 * K₁ + 4)
    (hK₂ : (K₂ - m) % 2 = 0) (hK₂' : (k : ℤ) < 2 * K₂ + 4) {p e : ℕ} (hp : p.Prime)
    (hpH : Nat.Coprime p (Fintype.card (ZMod r × K))) (he : m * m = (p : ℤ) ^ e)
    {L₁ L₂ : List (List ℕ)} {VL₁ VL₂ : List (List ℤ)}
    (h₁ : halfListCheck (Indexed.size (ZMod r × K)) (Indexed.addIdx (ZMod r × K)) c Q t K₁ p s₂
      L₁ = true)
    (h₂ : halfListCheck (Indexed.size (ZMod r × K)) (Indexed.addIdx (ZMod r × K)) c (m * m) 0
      K₂ p m L₂ = true)
    (hv₁ : L₁.map (vecOf (Indexed.size (ZMod r × K)) (Indexed.addIdx (ZMod r × K)) p c) = VL₁)
    (hv₂ : L₂.map (vecOf (Indexed.size (ZMod r × K)) (Indexed.addIdx (ZMod r × K)) p c) = VL₂)
    (hj : halfJoinV (Indexed.size (ZMod r × K)) (Indexed.addIdx (ZMod r × K)) c VL₁ VL₂ = true) :
    False := by
  obtain ⟨Z₁, Z₂, hd₁, hs₁, hd₂, hs₂', hbox⟩ := exists_halfPair hD hψ hcard hr hi hc hn hcert ε hu
    hεu hs hs₂ hQ ht hm hK₁ hK₁' hK₂ hK₂'
  have he₁ : Q - t = (p : ℤ) ^ e := by rw [← he]; linarith
  exact false_of_halfJoin hp hpH he₁ (by rw [sub_zero, he]) h₁ h₂ hv₁ hv₂ hj hd₁ hd₂ hs₁ hs₂'
    hbox

end HalvedJoin

open HalvedJoin

/-! ### Rows -/

/-- A halved-join certificate: the halving certificate (`ψ`, `p`), the form `ε = as`, an element
`us` of `ker ψ` with `ε = 1`, `m` with `4m² = n`, and the bound `K₂` for the halved twist. -/
structure HalfPairCert where
  hv : HalvingCert
  as : List ℕ
  us : List ℕ
  m : ℤ
  K₂ : ℤ
  deriving DecidableEq

/-- The hypotheses on the row (all but the lists and the join). -/
def HalfPairCert.Ok (w : Row) (h : HalfPairCert) : Prop :=
  h.hv.Ok w ∧ FormOk 2 h.as w.ms ∧
    Grp.ofList (h.hv.ev.r * 2 :: h.hv.ev.ks)
      (evalMap w.ms h.us (h.hv.ev.r * 2 :: h.hv.ev.ks) h.hv.ev.A) = 0 ∧
    ((dotL w.ms h.as h.us : ℕ) : ZMod 2) = 1 ∧ 4 * (h.m * h.m) = w.k - w.lam ∧
    h.m * h.m = (h.hv.p : ℤ) ^ h.hv.e ∧ (h.K₂ - h.m) % 2 = 0 ∧ (w.k : ℤ) < 2 * h.K₂ + 4

instance HalfPairCert.instDecidableOk (w : Row) (h : HalfPairCert) : Decidable (h.Ok w) := by
  unfold HalfPairCert.Ok; infer_instance

/-- The list of `p`-fixed halved contractions on `Grp (r :: ks)`. -/
def HalfPairCert.list₁ (w : Row) (h : HalfPairCert) (L : List (List ℕ)) : Bool :=
  onGrp (h.hv.ev.r :: h.hv.ev.ks) fun n add =>
    halfListCheck n add (h.hv.ev.c w) (h.hv.Q w) (h.hv.T w) h.hv.ev.K h.hv.p (h.hv.ev.s / 2) L

/-- The list of `p`-fixed halved twists on `Grp (r :: ks)`. -/
def HalfPairCert.list₂ (h : HalfPairCert) (c : ℕ) (L : List (List ℕ)) : Bool :=
  onGrp (h.hv.ev.r :: h.hv.ev.ks) fun n add =>
    halfListCheck n add c (h.m * h.m) 0 h.K₂ h.hv.p h.m L

/-- The vectors of a list's entries. -/
def HalfPairCert.vecs (h : HalfPairCert) (c : ℕ) (L : List (List ℕ)) (VL : List (List ℤ)) : Bool :=
  onGrp (h.hv.ev.r :: h.hv.ev.ks) fun n add => decide (L.map (vecOf n add h.hv.p c) = VL)

/-- The join on the vectors of both lists. -/
def HalfPairCert.join (h : HalfPairCert) (c : ℕ) (VL₁ VL₂ : List (List ℤ)) : Bool :=
  onGrp (h.hv.ev.r :: h.hv.ev.ks) fun n add => halfJoinV n add c VL₁ VL₂

/-- The join, one halved twist at a time (one declaration each). -/
theorem HalfPairCert.join_cons {h : HalfPairCert} {c : ℕ} {VL₁ : List (List ℤ)} {a : List ℤ}
    {l : List (List ℤ)} (h₁ : h.join c VL₁ [a] = true) (h₂ : h.join c VL₁ l = true) :
    h.join c VL₁ (a :: l) = true := by
  unfold HalfPairCert.join at h₁ h₂ ⊢
  obtain ⟨hds, h₁⟩ := onGrp_spec h₁
  obtain ⟨hds₂, h₂⟩ := onGrp_spec h₂
  simp only [onGrp, dite_eq_left hds]
  simp only [halfJoinV, shifts, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.all_append, List.all_eq_true, Bool.and_eq_true] at h₁ h₂ ⊢
  intro E hE
  exact ⟨h₁ E hE, h₂ E hE⟩

/-- A row the halved join kills has no SDS, whatever `Fintype` instance its group carries. -/
theorem HalfPairCert.not_hasSDS {w : Row} {h : HalfPairCert} (hok : h.Ok w)
    {L₁ L₂ : List (List ℕ)} {VL₁ VL₂ : List (List ℤ)} (h₁ : h.list₁ w L₁ = true)
    (h₂ : h.list₂ (h.hv.ev.c w) L₂ = true) (hv₁ : h.vecs (h.hv.ev.c w) L₁ VL₁ = true)
    (hv₂ : h.vecs (h.hv.ev.c w) L₂ VL₂ = true) (hj : h.join (h.hv.ev.c w) VL₁ VL₂ = true)
    (inst : Fintype (Grp w.ms)) : ¬ @HasSDS (Grp w.ms) _ inst w.k w.lam := by
  rintro ⟨D, hD⟩
  obtain ⟨⟨⟨hr, hi, -, hne, hks, hmap, hsurj, hprod, hn, hs, hs2, hQ, ht, hK1, hK2, hpair⟩,
    hp, hpH, -⟩, hF, hu, hεu, hm, he, hK₂, hK₂'⟩ := hok
  unfold HalfPairCert.list₁ HalvingCert.Q HalvingCert.T at h₁
  unfold HalfPairCert.list₂ at h₂
  unfold HalfPairCert.vecs at hv₁ hv₂
  unfold HalfPairCert.join at hj
  obtain ⟨hpos, h₁⟩ := onGrp_spec h₁
  unfold onGrp at h₂ hv₁ hv₂ hj
  rw [dite_eq_left hpos] at h₂ hv₁ hv₂ hj
  unfold EvenCert.c at hQ ht h₁ h₂ hv₁ hv₂ hj
  generalize hL : h.hv.ev.ks = L at hne hks hmap hsurj hprod hpos hQ ht hpH hu h₁ h₂ hv₁ hv₂ hj
  obtain ⟨k₀, ks, rfl⟩ := List.exists_cons_of_ne_nil hne
  have : NeZero (h.hv.ev.r * 2) := ⟨(Nat.mul_pos hr two_pos).ne'⟩
  have : NeZero h.hv.ev.r := ⟨hr.ne'⟩
  let _ : Fintype (Grp (k₀ :: ks)) :=
    Grp.fintype _ fun d hd => Nat.pos_of_dvd_of_pos (hks d hd) (by positivity)
  let _ : Indexed (ZMod h.hv.ev.r × Grp (k₀ :: ks)) := Grp.indexed (h.hv.ev.r :: k₀ :: ks) hpos
  let φ : Grp w.ms →+ ZMod (h.hv.ev.r * 2) × Grp (k₀ :: ks) :=
    linMap w.ms (h.hv.ev.r * 2 :: k₀ :: ks) h.hv.ev.A hmap
  have hφ : Function.Surjective φ := linMap_surjective hmap hsurj
  have hcard : Fintype.card (Grp w.ms) = w.ms.prod / (h.hv.ev.r * 2 * (k₀ :: ks).prod) *
      Fintype.card (ZMod (h.hv.ev.r * 2) × Grp (k₀ :: ks)) := by
    rw [Fintype.card_prod, ZMod.card, Grp.card_eq, Grp.card_eq, Nat.div_mul_cancel hprod]
  have hconj (x : Grp (k₀ :: ks)) : 2 ^ h.hv.ev.i • x = -x := by
    have := Grp.nsmul_eq_zero (N := 2 ^ h.hv.ev.i + 1) (k₀ :: ks) hks x
    rw [add_smul, one_smul] at this
    exact eq_neg_of_add_eq_zero_left this
  have hpH' : Nat.Coprime h.hv.p (Fintype.card (ZMod h.hv.ev.r × Grp (k₀ :: ks))) := by
    rw [Fintype.card_prod, ZMod.card, Grp.card_eq]
    exact hpH
  have hu' : φ (Grp.ofList w.ms h.us) = 0 := by
    rw [linMap_ofList]
    exact hu
  have hεu' : form 2 h.as w.ms hF (Grp.ofList w.ms h.us) = 1 := by
    rw [form_ofList]
    exact hεu
  exact false_of_halfPair hD hφ hcard hr hi hconj hn (MaRows.cycloFacts_of_mem_maPairs hpair)
    (form 2 h.as w.ms hF) hu' hεu' (s := h.hv.ev.s) (s₂ := h.hv.ev.s / 2) (K₁ := h.hv.ev.K)
    (by rw [hs, Grp.card_eq]) (by omega) (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hQ))
    (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero ht)) hm hK1 hK2 hK₂ hK₂' hp hpH' he h₁ h₂
    (of_decide_eq_true hv₁) (of_decide_eq_true hv₂) hj

end SignedDifferenceSets
