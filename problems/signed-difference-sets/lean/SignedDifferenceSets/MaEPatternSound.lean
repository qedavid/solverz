module

public import SignedDifferenceSets.MaEPatternSearch

/-!
# Soundness of C113's full search (`fullDead`)

Columns `col : K → List ℕ` (increasing, below `p`, shorter than `p`) and a root `ζ : K → ℤ` with
(F2), (S2), (E1) in column form, the root relations, the box and C7's bounds contradict a passing
`fullDead` (`false_of_fullDead`). The proof reads `col` and `ζ` on the numbers of `Indexed K`,
translates a column of the support to `0`, finds the root in the list (`rootGo_sound`) and the
columns as a leaf of the search (`searchGo_false`).
-/

@[expose] public section

namespace SignedDifferenceSets

namespace MaEPattern

section Abstract

variable {K : Type*} [AddCommGroup K] [Fintype K] [Indexed K]

/-- `f` read on the numbers of `Indexed K` (`d` from `|K|` on). -/
def fK {α : Type*} (f : K → α) (d : α) (i : ℕ) : α :=
  if h : i < Indexed.size K then f (Indexed.equiv.symm ⟨i, h⟩) else d

omit [Fintype K] in
theorem fK_idx {α : Type*} (f : K → α) (d : α) (κ : K) :
    fK f d (Indexed.equiv κ : ℕ) = f κ := by
  simp [fK]

theorem sum_range_size (g : ℕ → ℤ) :
    ((List.range (Indexed.size K)).map g).sum = ∑ κ : K, g (Indexed.equiv κ) := by
  rw [list_sum_range, sum_equiv]

omit [Fintype K] in
theorem exists_idx {i : ℕ} (h : i < Indexed.size K) : ∃ κ : K, (Indexed.equiv κ : ℕ) = i :=
  ⟨Indexed.equiv.symm ⟨i, h⟩, by simp⟩

omit [Fintype K] in
theorem idx_add (x y : K) :
    Indexed.addIdx K (Indexed.equiv x) (Indexed.equiv y) = Indexed.equiv (x + y) :=
  (Indexed.equiv_add x y).symm

omit [Fintype K] in
theorem sum_list_eq {S : Finset K} {l : List ℕ} (hl : l.Nodup)
    (hmem : ∀ m, m ∈ l ↔ ∃ κ ∈ S, (Indexed.equiv κ : ℕ) = m) (g : ℕ → ℤ) :
    (l.map g).sum = ∑ κ ∈ S, g (Indexed.equiv κ) := by
  classical
  rw [← List.sum_toFinset g hl]
  have : l.toFinset = S.image fun κ => (Indexed.equiv κ : ℕ) := by
    ext m
    simp [hmem]
  rw [this, Finset.sum_image fun x _ y _ h => Indexed.equiv.injective (Fin.ext h)]

omit [Indexed K] in
theorem sum_shift (κ₀ : K) (F : K → K → ℤ) (γ : K) :
    ∑ κ, F (κ + κ₀) (κ + γ + κ₀) = ∑ κ, F κ (κ + γ) := by
  rw [← Equiv.sum_comp (Equiv.addRight κ₀) fun κ => F κ (κ + γ)]
  exact Finset.sum_congr rfl fun κ _ => by simp only [Equiv.coe_addRight]; rw [add_right_comm]

/-- `fullDead` with a column of the support at `0`. -/
theorem false_of_fullDead_zero [DecidableEq K] {p b c k n' : ℕ} {lam s t : ℤ}
    {roots : List (List ℤ)}
    (col : K → List ℕ) (ζ : K → ℤ) (hp : 2 ≤ p)
    (hcol : ∀ κ, (col κ).Pairwise (· < ·)) (hcolp : ∀ κ, ∀ x ∈ col κ, x < p)
    (hlen : ∀ κ, (col κ).length ≤ p - 1)
    (hF2 : ∑ κ, ((col κ).length : ℤ) * (p - (col κ).length) = (p - 1) * n')
    (hS2 : ∀ x y : K, col x ≠ [] → col y ≠ [] → x ≠ y →
      ∃ x', x' ≠ x ∧ col x' ≠ [] ∧ col (x' + (y - x)) ≠ [])
    (hE1 : ∀ γ : K, ∀ d, 1 ≤ d → d < p → ∑ κ, (corr p (col κ) (col (κ + γ)) d : ℤ) -
      ∑ κ, (corr p (col κ) (col (κ + γ)) 0 : ℤ) = if γ = 0 then -(n' : ℤ) else 0)
    (hζc : ∀ κ, |ζ κ| ≤ c) (hsum : (p : ℤ) * ∑ κ, ζ κ = s)
    (hsq : (p : ℤ) * p * ∑ κ, ζ κ * ζ κ = k + lam * (p * c - 1))
    (hac : ∀ γ : K, γ ≠ 0 → (p : ℤ) * p * ∑ κ, ζ κ * ζ (κ + γ) = lam * (p * c))
    (hbox : ∀ κ, |ζ κ - (p : ℤ) ^ (b - 1) * ((col κ).length : ℕ)| ≤ c ∧
      ((col κ).length = 0 ∨ |ζ κ - (p : ℤ) ^ (b - 1) * ((col κ).length : ℕ) + (p : ℤ) ^ b| ≤ c))
    (hMa : ∑ κ, mterm p b (fun y => |y|) (ζ κ) (col κ).length ≤ k)
    (hMm : (k : ℤ) ≤ ∑ κ, mterm p b (maxMarked c) (ζ κ) (col κ).length)
    (h0 : col 0 ≠ [])
    (hchk : fullDead p b c k lam s n' (Indexed.size K) (Indexed.addIdx K) t roots = true) :
    False := by
  classical
  have hidx_lt : ∀ κ : K, (Indexed.equiv κ : ℕ) < Indexed.size K := fun κ => (Indexed.equiv κ).isLt
  have hidx_inj : Function.Injective fun κ : K => (Indexed.equiv κ : ℕ) :=
    fun x y h => Indexed.equiv.injective (Fin.ext h)
  have hcardK : Fintype.card K = Indexed.size K := by
    rw [Fintype.card_congr Indexed.equiv, Fintype.card_fin]
  -- the root, as a list
  set zl : List ℤ := (List.range (Indexed.size K)).map (fK ζ 0) with hzl
  have hzAt : ∀ κ, zAt zl (Indexed.equiv κ) = ζ κ := fun κ => by
    rw [hzl, zAt_map_range _ (hidx_lt κ), fK_idx]
  have hrel : rootRel p s (k + lam * (p * c - 1)) (lam * (p * c)) (Indexed.size K)
      (Indexed.addIdx K) zl = true := by
    simp only [rootRel, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1]
    refine ⟨⟨?_, ?_⟩, fun g hg => ?_⟩
    · rw [hzl, sum_range_size]
      simpa only [fK_idx] using hsum
    · rw [hzl, List.map_map, sum_range_size]
      simpa only [Function.comp_apply, fK_idx] using hsq
    · obtain ⟨γ, hγ⟩ := exists_idx (K := K) (i := g) (by omega)
      rw [← hγ, sum_range_size]
      simp only [idx_add, hzAt]
      refine hac γ fun h => ?_
      subst h
      rw [Indexed.equiv_zero] at hγ
      omega
  have hzlvals : ∀ v ∈ zl, v ∈ classVals 1 0 c := by
    intro v hv
    rw [hzl, List.mem_map] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    obtain ⟨κ, rfl⟩ := exists_idx (K := K) (List.mem_range.1 hi)
    rw [fK_idx]
    exact mem_classVals (hζc κ) (one_dvd _)
  simp only [fullDead, Bool.and_eq_true] at hchk
  obtain ⟨hroot, hsupp⟩ := hchk
  have hzlmem : zl ∈ roots := by
    have hbud : (p : ℤ) * p * (zl.map fun v => (v - t) * (v - t)).sum =
        k + lam * (p * c - 1) - 2 * t * p * s + p * p * t * t * Indexed.size K := by
      rw [hzl, List.map_map, sum_range_size]
      simp only [Function.comp_apply, fK_idx]
      have e : ∑ κ, (ζ κ - t) * (ζ κ - t) =
          ∑ κ, ζ κ * ζ κ - 2 * t * ∑ κ, ζ κ + t * t * Indexed.size K := by
        rw [← hcardK]
        simp only [show ∀ κ, (ζ κ - t) * (ζ κ - t) = ζ κ * ζ κ - 2 * t * ζ κ + t * t from
          fun κ => by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      rw [e]
      linear_combination hsq - 2 * t * p * hsum
    have hl : zl.length = Indexed.size K := by simp [hzl]
    have := rootGo_sound (by positivity) zl [] _ (by rw [hl]; exact hroot) hzlvals hbud.le
    simpa [hrel] using this
  -- the support
  set S := Finset.univ.filter fun κ => col κ ≠ [] with hSdef
  have hmemS : ∀ κ, κ ∈ S ↔ col κ ≠ [] := fun κ => by simp [hSdef]
  have hpos : ∀ κ ∈ S, 1 ≤ (col κ).length := fun κ hκ =>
    List.length_pos_iff.2 ((hmemS κ).1 hκ)
  have hFS : ∑ κ ∈ S, ((col κ).length : ℤ) * (p - (col κ).length) = (p - 1) * n' := by
    rw [← hF2, hSdef, Finset.sum_filter_of_ne]
    intro κ _ hκ h
    exact hκ (by rw [h]; simp)
  have hcard : S.card ≤ n' := by
    have hle : ∑ κ ∈ S, ((p : ℤ) - 1) ≤ ∑ κ ∈ S, ((col κ).length : ℤ) * (p - (col κ).length) :=
      Finset.sum_le_sum fun κ hκ => by
        have h1 : (1 : ℤ) ≤ (col κ).length := by exact_mod_cast hpos κ hκ
        have h2 : ((col κ).length : ℤ) ≤ p - 1 := by
          have := hlen κ
          omega
        nlinarith
    rw [hFS, Finset.sum_const, nsmul_eq_mul] at hle
    have hp1 : (0 : ℤ) < p - 1 := by
      have : (2 : ℤ) ≤ p := by exact_mod_cast hp
      linarith
    have h2 : (S.card : ℤ) * (p - 1) ≤ n' * (p - 1) := by linarith
    exact_mod_cast le_of_mul_le_mul_right h2 hp1
  have h0S : (0 : K) ∈ S := (hmemS 0).2 h0
  set L := ((S.erase 0).image fun κ => (Indexed.equiv κ : ℕ)).sort (· ≤ ·) with hLdef
  have hmemL : ∀ m, m ∈ L ↔ ∃ κ ∈ S.erase 0, (Indexed.equiv κ : ℕ) = m := fun m => by
    simp [hLdef]
  have hlenL : L.length + 1 = S.card := by
    rw [hLdef, Finset.length_sort, Finset.card_image_of_injective _ hidx_inj,
      Finset.card_erase_of_mem h0S]
    have := Finset.card_pos.2 ⟨0, h0S⟩
    omega
  have hLpw : L.Pairwise (· < ·) :=
    ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp fun h => lt_of_le_of_ne h.1 h.2
  have hsub : List.Sublist L (List.range' 1 (Indexed.size K - 1)) := by
    refine sublist_range' _ _ _ hLpw fun m hm => ?_
    obtain ⟨κ, hκ, rfl⟩ := (hmemL m).1 hm
    have h1 := equiv_ne_zero (Finset.ne_of_mem_erase hκ)
    have h2 := hidx_lt κ
    omega
  set SL := 0 :: L with hSL
  have hmemSL : ∀ m, m ∈ SL ↔ ∃ κ ∈ S, (Indexed.equiv κ : ℕ) = m := by
    intro m
    rw [hSL, List.mem_cons, hmemL]
    constructor
    · rintro (rfl | ⟨κ, hκ, rfl⟩)
      · exact ⟨0, h0S, Indexed.equiv_zero⟩
      · exact ⟨κ, Finset.mem_of_mem_erase hκ, rfl⟩
    · rintro ⟨κ, hκ, rfl⟩
      by_cases hκ0 : κ = 0
      · subst hκ0
        exact Or.inl Indexed.equiv_zero
      · exact Or.inr ⟨κ, Finset.mem_erase.2 ⟨hκ0, hκ⟩, rfl⟩
  have hSLnd : SL.Nodup := by
    rw [hSL, List.nodup_cons]
    refine ⟨fun h => ?_, hLpw.imp ne_of_lt⟩
    obtain ⟨κ, hκ, h⟩ := (hmemL 0).1 h
    exact equiv_ne_zero (Finset.ne_of_mem_erase hκ) h
  have hs2 : s2Ok (Indexed.addIdx K) SL = true := by
    refine s2Ok_of_pairs (S := S) (fun x hx y hy hxy => ?_) hmemSL
    obtain ⟨x', hne, h1, h2⟩ := hS2 x y ((hmemS x).1 hx) ((hmemS y).1 hy) hxy
    exact ⟨x', (hmemS x').2 h1, hne, (hmemS _).2 h2⟩
  -- columns on numbers
  set cAt : ℕ → List ℕ := fK col [] with hcAt
  have hcAtidx : ∀ κ, cAt (Indexed.equiv κ) = col κ := fK_idx col []
  have hcAt_off : ∀ j, j ∉ SL → cAt j = [] := by
    intro j hj
    by_cases hjN : j < Indexed.size K
    · obtain ⟨κ, rfl⟩ := exists_idx (K := K) hjN
      rw [hcAtidx]
      by_contra hne
      exact hj ((hmemSL _).2 ⟨κ, (hmemS κ).2 hne, rfl⟩)
    · simp [hcAt, fK, hjN]
  have hcAt_sub : ∀ j, List.Sublist (cAt j) (List.range p) := by
    intro j
    by_cases hjN : j < Indexed.size K
    · obtain ⟨κ, rfl⟩ := exists_idx (K := K) hjN
      rw [hcAtidx, List.range_eq_range']
      exact sublist_range' p 0 _ (hcol κ) fun m hm => ⟨Nat.zero_le _, by simpa using hcolp κ m hm⟩
    · simp [hcAt, fK, hjN]
  have hsumS : ∀ (F : K → ℤ), (∀ κ, col κ = [] → F κ = 0) → ∑ κ ∈ S, F κ = ∑ κ, F κ := by
    intro F hF
    refine Finset.sum_subset (Finset.subset_univ _) fun κ _ hκ => hF κ ?_
    by_contra h
    exact hκ ((hmemS κ).2 h)
  -- the sizes
  set sz := SL.map fun i => (cAt i).length with hszdef
  simp only [List.all_eq_true, List.mem_range, List.mem_sublistsLen, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at hsupp
  rcases hsupp L.length (by omega) L ⟨hsub, rfl⟩ with h | h
  · rw [← hSL, hs2] at h
    exact Bool.noConfusion h
  have hsz : sz ∈ vecs p (L.length + 1) := by
    have hl : sz.length = L.length + 1 := by simp [hszdef, hSL]
    rw [← hl]
    refine mem_vecs p sz fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    obtain ⟨κ, hκ, rfl⟩ := (hmemSL i).1 hi
    rw [hcAtidx]
    exact ⟨hpos κ hκ, by have := hlen κ; omega⟩
  rcases h sz hsz with (h | h) | h
  · apply h
    rw [hszdef, List.map_map, sum_list_eq hSLnd hmemSL]
    simpa only [Function.comp_apply, hcAtidx] using hFS
  · -- the root passes box and C7
    have hprs : (0 :: L).zip sz = SL.map fun j => (j, (cAt j).length) := by
      rw [← hSL, hszdef, zip_map_self]
    have hlk : ∀ κ, lk 0 (Indexed.equiv κ : ℕ) ((0 :: L).zip sz) = (col κ).length := by
      intro κ
      rw [hprs, lk_map]
      split_ifs with hκ
      · rw [hcAtidx]
      · rw [← hcAtidx, hcAt_off _ hκ, List.length_nil]
    have hbm : boxM p b c k (Indexed.size K) zl ((0 :: L).zip sz) = true := by
      simp only [boxM, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨fun e he => ?_, ?_⟩, ?_⟩
      · rw [hprs] at he
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
        obtain ⟨κ, hκ, rfl⟩ := (hmemSL j).1 hj
        dsimp only
        rw [hcAtidx, hzAt]
        exact ⟨(hbox κ).1, (hbox κ).2.resolve_left (by have := hpos κ hκ; omega)⟩
      · rw [sum_range_size]
        simpa only [hlk, hzAt] using hMa
      · rw [sum_range_size]
        simpa only [hlk, hzAt] using hMm
    rw [List.any_eq_true.2 ⟨zl, hzlmem, hbm⟩] at h
    exact Bool.noConfusion h
  · -- the columns are a leaf of the search
    have hw := searchGo_false (ch := fun q => List.sublistsLen (sz.getD q 0) (List.range p))
      (ok := okP p (Indexed.size K) (Indexed.addIdx K) (0 :: L)) (leaf := leafP p n' (0 :: L))
      (SL.map cAt) [] ?_ ?_ ?_
    · have hl : (SL.map cAt).length = L.length + 1 := by simp [hSL]
      rw [hl, h] at hw
      exact Bool.noConfusion hw
    · intro i hi
      simp only [List.length_nil, zero_add, List.getElem_map, List.mem_sublistsLen]
      refine ⟨hcAt_sub _, ?_⟩
      rw [hszdef, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
    · intro m hm hmw
      have hml : ((SL.map cAt).take m).length = m := by
        rw [List.length_take]
        omega
      have hprs : SL.zip ((SL.map cAt).take m) = (SL.take m).map fun j => (j, cAt j) :=
        zip_take_map cAt SL m
      have hlkm : ∀ j, lk [] j (SL.zip ((SL.map cAt).take m)) =
          if j ∈ SL.take m then cAt j else [] := fun j => by rw [hprs, lk_map]
      simp only [List.nil_append, okP, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        Bool.eq_false_iff, decide_eq_true_eq, List.mem_range'_1, hml, ← hSL]
      intro g hg
      rw [or_iff_not_imp_left, not_not]
      intro hA
      simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        Bool.and_eq_true, decide_eq_true_eq] at hA
      obtain ⟨γ, hγ⟩ := exists_idx (K := K) (i := g) (by omega)
      have hγ0 : γ ≠ 0 := fun h0' => by
        subst h0'
        rw [Indexed.equiv_zero] at hγ
        omega
      have key : ∀ d', (SL.map fun i => (corr p (lk [] i (SL.zip ((SL.map cAt).take m)))
          (lk [] (Indexed.addIdx K i g) (SL.zip ((SL.map cAt).take m))) d' : ℤ)).sum =
          ∑ κ, (corr p (col κ) (col (κ + γ)) d' : ℤ) := by
        intro d'
        rw [sum_list_eq hSLnd hmemSL, ← hsumS]
        · refine Finset.sum_congr rfl fun κ hκ => ?_
          have hκSL : (Indexed.equiv κ : ℕ) ∈ SL := (hmemSL _).2 ⟨κ, hκ, rfl⟩
          rw [← hγ, idx_add, hlkm, hlkm]
          rcases hA _ hκSL with h1 | ⟨h1, h2⟩
          · rw [← hγ, idx_add] at h1
            have hc : col (κ + γ) = [] := by
              rw [← hcAtidx]
              exact hcAt_off _ h1
            rw [ite_eq_right (fun h' => h1 (List.mem_of_mem_take h')), hcAtidx, hc, corr_nil_right,
              corr_nil_right]
          · rw [← hγ, idx_add] at h2
            rw [ite_eq_left h1, ite_eq_left h2, hcAtidx, hcAtidx]
        · intro κ hκ
          simp [hκ, corr]
      intro d hd
      have := hE1 γ d hd.1 (by omega)
      rw [ite_eq_right hγ0] at this
      rw [key d, key 0]
      linarith
    · simp only [List.nil_append, leafP, List.all_eq_true, decide_eq_true_eq, List.mem_range'_1]
      intro d hd
      have hprs : SL.zip (SL.map cAt) = SL.map fun j => (j, cAt j) := zip_map_self cAt SL
      rw [← hSL, hprs]
      simp only [lk_map]
      rw [sum_list_eq hSLnd hmemSL]
      have := hE1 0 d hd.1 (by omega)
      rw [ite_eq_left rfl] at this
      rw [← this, ← Finset.sum_sub_distrib, ← hsumS]
      · refine Finset.sum_congr rfl fun κ hκ => ?_
        have hκSL : (Indexed.equiv κ : ℕ) ∈ SL := (hmemSL _).2 ⟨κ, hκ, rfl⟩
        rw [ite_eq_left hκSL, hcAtidx, add_zero, corr_self_zero (hcolp κ)]
      · intro κ hκ
        simp [hκ, corr]

/-- C113's full search is sound: columns and a root with (F2), (S2), (E1), the root relations,
the box and C7's bounds contradict a passing `fullDead` (`n' > 0`). -/
theorem false_of_fullDead [DecidableEq K] {p b c k n' : ℕ} {lam s t : ℤ}
    {roots : List (List ℤ)}
    (col : K → List ℕ) (ζ : K → ℤ) (hp : 2 ≤ p)
    (hcol : ∀ κ, (col κ).Pairwise (· < ·)) (hcolp : ∀ κ, ∀ x ∈ col κ, x < p)
    (hlen : ∀ κ, (col κ).length ≤ p - 1)
    (hF2 : ∑ κ, ((col κ).length : ℤ) * (p - (col κ).length) = (p - 1) * n')
    (hS2 : ∀ x y : K, col x ≠ [] → col y ≠ [] → x ≠ y →
      ∃ x', x' ≠ x ∧ col x' ≠ [] ∧ col (x' + (y - x)) ≠ [])
    (hE1 : ∀ γ : K, ∀ d, 1 ≤ d → d < p → ∑ κ, (corr p (col κ) (col (κ + γ)) d : ℤ) -
      ∑ κ, (corr p (col κ) (col (κ + γ)) 0 : ℤ) = if γ = 0 then -(n' : ℤ) else 0)
    (hζc : ∀ κ, |ζ κ| ≤ c) (hsum : (p : ℤ) * ∑ κ, ζ κ = s)
    (hsq : (p : ℤ) * p * ∑ κ, ζ κ * ζ κ = k + lam * (p * c - 1))
    (hac : ∀ γ : K, γ ≠ 0 → (p : ℤ) * p * ∑ κ, ζ κ * ζ (κ + γ) = lam * (p * c))
    (hbox : ∀ κ, |ζ κ - (p : ℤ) ^ (b - 1) * ((col κ).length : ℕ)| ≤ c ∧
      ((col κ).length = 0 ∨ |ζ κ - (p : ℤ) ^ (b - 1) * ((col κ).length : ℕ) + (p : ℤ) ^ b| ≤ c))
    (hMa : ∑ κ, mterm p b (fun y => |y|) (ζ κ) (col κ).length ≤ k)
    (hMm : (k : ℤ) ≤ ∑ κ, mterm p b (maxMarked c) (ζ κ) (col κ).length)
    (hn' : 0 < n')
    (hchk : fullDead p b c k lam s n' (Indexed.size K) (Indexed.addIdx K) t roots = true) :
    False := by
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀, col κ₀ ≠ [] := by
    by_contra h
    push Not at h
    simp only [h, List.length_nil, Nat.cast_zero, zero_mul, Finset.sum_const_zero] at hF2
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp
    have : (0 : ℤ) < n' := by exact_mod_cast hn'
    nlinarith
  have h1 := fun (f : K → ℤ) => (Equiv.sum_comp (Equiv.addRight κ₀) f)
  refine false_of_fullDead_zero (fun κ => col (κ + κ₀)) (fun κ => ζ (κ + κ₀)) hp
    (fun κ => hcol _) (fun κ => hcolp _) (fun κ => hlen _) ?_ ?_ ?_ (fun κ => hζc _) ?_ ?_ ?_
    (fun κ => hbox _) ?_ ?_ (by simpa using hκ₀) hchk
  · rw [← hF2]
    exact h1 fun κ => ((col κ).length : ℤ) * (p - (col κ).length)
  · intro x y hx hy hxy
    obtain ⟨x', hne, h2, h3⟩ := hS2 (x + κ₀) (y + κ₀) hx hy (fun h => hxy (add_right_cancel h))
    refine ⟨x' - κ₀, fun h => hne (by rw [← h, sub_add_cancel]), by simpa using h2, ?_⟩
    rw [show x' - κ₀ + (y - x) + κ₀ = x' + (y + κ₀ - (x + κ₀)) by abel]
    exact h3
  · intro γ d hd1 hd2
    have e := fun d' => sum_shift κ₀ (fun a b => (corr p (col a) (col b) d' : ℤ)) γ
    rw [e d, e 0]
    exact hE1 γ d hd1 hd2
  · rw [← hsum]
    exact congrArg ((p : ℤ) * ·) (h1 ζ)
  · rw [← hsq]
    exact congrArg ((p : ℤ) * p * ·) (h1 fun κ => ζ κ * ζ κ)
  · intro γ hγ
    have e := sum_shift κ₀ (fun a b => ζ a * ζ b) γ
    rw [e]
    exact hac γ hγ
  · exact (h1 fun κ => mterm p b (fun y => |y|) (ζ κ) (col κ).length).trans_le hMa
  · exact hMm.trans_eq (h1 fun κ => mterm p b (maxMarked c) (ζ κ) (col κ).length).symm

end Abstract

end MaEPattern

end SignedDifferenceSets
