module

public import SignedDifferenceSets.TomographyQuot
public import SignedDifferenceSets.QuotSplit

/-!
# Line tomography with lattice-listed line vectors (I23, WP2.3)

For a prime `q ∣ n = k − λ` with `p ∤ q`, a line vector `b` on `ZMod p` meeting C3's demands has
`ψ(b) ψ(b^(−1)) = 0` for every nontrivial character into characteristic `q` (C24 on `ZMod p`,
`QuotSplit`). So `b` satisfies, per pair of character classes, the rows mod `q` of one side; each
branch is a lattice whose vectors of the right square sum and sum `Fincke.fpOK` lists. Here the leaf
does not reject every vector: it accepts one that is not centred (`m1ok`) or lies in `W`
(`goodL`). `lists_of_split`: if every branch closes this way and `W` is closed under `h ↦ −h`
(`reflOK`), every centred vector meeting the demands with sum `s` is in `W`, which is
`not_hasSDS_grp`'s list hypothesis (with `t = 1`).
-/

@[expose] public section

namespace SignedDifferenceSets.Tomography

open Finset QuotSplit ModQSplit

variable {p : ℕ} [hp : Fact p.Prime]

/-- `v` reflected: entry `i` is `v[(p − i) % p]`. -/
def refl (p : ℕ) (v : List ℤ) : List ℤ := List.ofFn fun i : Fin p => v.getD ((p - i) % p) 0

/-- `W` is closed under reflection. -/
def reflOK (p : ℕ) (W : List (List ℤ)) : Bool := W.all fun w => W.contains (refl p w)

/-- A leaf accepts a vector that is not centred or is listed. -/
def goodL (p : ℕ) (W : List (List ℤ)) (y : List ℤ) : Bool := !m1ok p y || W.contains y

theorem refl_vecOf (b : ZMod p → ℤ) : refl p (vecOf p fun h => b (-h)) = vecOf p b := by
  unfold refl
  conv_rhs => rw [vecOf]
  congr 1
  funext i
  rw [vecOf_getD _ (Nat.mod_lt _ hp.out.pos), ZMod.natCast_mod, Nat.cast_sub i.isLt.le,
    ZMod.natCast_self, zero_sub, neg_neg]

/-- Every vector meeting the demands and the rows is accepted by `good`. -/
def MConcl (q h : ℕ) (add : ℕ → ℕ → ℕ) (c S t k s : ℤ) (good : List ℤ → Bool)
    (rows : List (List ℤ)) : Prop :=
  ∀ y : List ℤ, vecOK h add c S t k s y = true →
    (∀ r ∈ rows, (q : ℤ) ∣ dotZ r (fun i => y.getD i 0)) → good y = true

theorem mconcl_of_branchOK {q h K : ℕ} {add : ℕ → ℕ → ℕ} {c S t k s W : ℤ}
    {good : List ℤ → Bool} {rows B C : List (List ℤ)}
    (hok : branchOK q h K W s S (fun y => !vecOK h add c S t k s y || good y) rows B C = true) :
    MConcl q h add c S t k s good rows := by
  intro y hy hrows
  simp only [branchOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨hE, -⟩, hC⟩, hfp⟩ := hok
  have hy' := hy
  simp only [vecOK, SignedDifferenceSets.leafOK, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hy'
  obtain ⟨⟨hylen, -⟩, ⟨⟨⟨⟨hys, hysq⟩, -⟩, -⟩, -⟩⟩ := hy'
  obtain ⟨z, hz⟩ := gamma_param hE (rref_sound hrows)
  have hfp' := hfp
  simp only [Fincke.fpOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hfp'
  have hBpos : 0 < B.length := hfp'.1.1.1.2
  have hBlen : ∀ r ∈ B, r.length = h := hfp'.1.1.1.1
  let x : ℕ → ℤ := fun l => ∑ i ∈ range h, z i * (C.getD i []).getD l 0
  have hyx : ∀ k < h, y.getD k 0 = ∑ l ∈ range B.length, x l * (B.getD l []).getD k 0 := by
    intro k hk
    rw [hz k hk]
    have e1 : ∀ i ∈ range h, z i * (gammaRow q h (rref q h rows) i).getD k 0 =
        ∑ l ∈ range B.length, z i * (C.getD i []).getD l 0 * (B.getD l []).getD k 0 := by
      intro i hi
      rw [(hC i (mem_range.1 hi)).2, Fincke.getD_comb, (hC i (mem_range.1 hi)).1, min_self,
        mul_sum]
      exact sum_congr rfl fun l _ => by ring
    rw [sum_congr rfl e1, sum_comm]
    refine sum_congr rfl fun l _ => ?_
    simp only [x, sum_mul]
  have hQ : (∑ k ∈ range h, (∑ i ∈ range B.length, x i * (B.getD i []).getD k 0) ^ 2) +
      W * W * (∑ k ∈ range h, ∑ i ∈ range B.length, x i * (B.getD i []).getD k 0 - s) ^ 2 =
        S := by
    have e1 : ∑ k ∈ range h, (∑ i ∈ range B.length, x i * (B.getD i []).getD k 0) ^ 2 =
        ∑ k ∈ range h, y.getD k 0 ^ 2 :=
      sum_congr rfl fun k hk => by rw [hyx k (mem_range.1 hk)]
    have e2 : ∑ k ∈ range h, ∑ i ∈ range B.length, x i * (B.getD i []).getD k 0 =
        ∑ k ∈ range h, y.getD k 0 :=
      sum_congr rfl fun k hk => by rw [hyx k (mem_range.1 hk)]
    have e3 : ∑ k ∈ range h, y.getD k 0 = s := by
      rw [← hys, Fincke.sum_eq_range, hylen]
    have e4 : ∑ k ∈ range h, y.getD k 0 ^ 2 = S := by
      rw [← hysq, sqSum, Fincke.sum_eq_range, List.length_map, hylen]
      refine sum_congr rfl fun k hk => ?_
      have hk' : k < y.length := by rw [hylen]; exact mem_range.1 hk
      rw [List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ (by simpa using hk'),
        List.getElem_map, sq]
    rw [e1, e2, e3, e4, sub_self]
    ring
  have hfails := Fincke.fpOK_sound hfp x hQ
  have hcomb : Fincke.comb (Fincke.sfx x B.length 0) B = y := by
    refine List.ext_getElem ?_ fun k h1 h2 => ?_
    · have h0 : 0 < min (Fincke.sfx x B.length 0).length B.length := by
        rw [Fincke.length_sfx, Nat.sub_zero, min_self]
        exact hBpos
      rw [Fincke.length_comb _ _ hBlen h0, hylen]
    · rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, Fincke.getD_comb,
        Fincke.length_sfx, Nat.sub_zero, min_self]
      have hk : k < h := by rw [← hylen]; exact h2
      rw [hyx k hk]
      refine sum_congr rfl fun l hl => ?_
      rw [Fincke.getD_sfx x (by simpa using hl), zero_add]
  rw [hcomb, hy] at hfails
  simpa using hfails

/-- The tree of branches with an accepting leaf. -/
def TMConcl (q h : ℕ) (add : ℕ → ℕ → ℕ) (c S t k s : ℤ) (good : List ℤ → Bool)
    (prs : List (List (List ℤ) × List (List ℤ))) (acc : List (List ℤ)) : Prop :=
  ∀ y : List ℤ, vecOK h add c S t k s y = true →
    (∀ r ∈ acc, (q : ℤ) ∣ dotZ r (fun i => y.getD i 0)) →
    (∀ p ∈ prs, (∀ r ∈ p.1, (q : ℤ) ∣ dotZ r (fun i => y.getD i 0)) ∨
      (∀ r ∈ p.2, (q : ℤ) ∣ dotZ r (fun i => y.getD i 0))) → good y = true

theorem tmconcl_nil {q h : ℕ} {add : ℕ → ℕ → ℕ} {c S t k s : ℤ} {good : List ℤ → Bool}
    {acc : List (List ℤ)} (hb : MConcl q h add c S t k s good acc) :
    TMConcl q h add c S t k s good [] acc :=
  fun y hy hacc _ => hb y hy hacc

theorem tmconcl_cons {q h : ℕ} {add : ℕ → ℕ → ℕ} {c S t k s : ℤ} {good : List ℤ → Bool}
    {A B : List (List ℤ)} {prs : List (List (List ℤ) × List (List ℤ))} {acc : List (List ℤ)}
    (h1 : TMConcl q h add c S t k s good prs (A ++ acc))
    (h2 : TMConcl q h add c S t k s good prs (B ++ acc)) :
    TMConcl q h add c S t k s good ((A, B) :: prs) acc := by
  intro y hy hacc hprs
  rcases hprs (A, B) List.mem_cons_self with hA | hB
  · exact h1 y hy (fun r hr => (List.mem_append.1 hr).elim (hA r) (hacc r))
      fun p hp => hprs p (List.mem_cons_of_mem _ hp)
  · exact h2 y hy (fun r hr => (List.mem_append.1 hr).elim (hB r) (hacc r))
      fun p hp => hprs p (List.mem_cons_of_mem _ hp)

/-- The lattice split lists every centred vector on `ZMod p` meeting the demands (fibres of `C`)
with sum `s`: the classes check, every branch accepts (`goodL`), `W` is closed under reflection.
The multiplier argument `t` is unused (the shape of `not_hasSDS_grp`'s list hypothesis). -/
theorem lists_of_split {q : ℕ} [hq : Fact q.Prime] {C k : ℕ} {lam s : ℤ}
    (hqn : (q : ℤ) ∣ (k : ℤ) - lam) {ds : List ℕ} {c0 : Cls} {selfs pairs : List Cls}
    {W : List (List ℤ)}
    (hok : (c0 :: (selfs ++ pairs)).all
      (clsOK q (Indexed.size (ZMod p)) (Indexed.addIdx (ZMod p)) ds) = true)
    (hself : selfs.all (selfOK q) = true)
    (hT : TMConcl q (Indexed.size (ZMod p)) (Indexed.addIdx (ZMod p)) C
      (k + lam * ((C : ℤ) - 1)) (lam * C) k s (goodL p W)
      (pairs.map fun cl => (rowsE q (Indexed.size (ZMod p)) ds cl,
        rowsN q (Indexed.size (ZMod p)) ds cl))
      (rowsE q (Indexed.size (ZMod p)) ds c0 ++
        selfs.flatMap (rowsE q (Indexed.size (ZMod p)) ds)))
    (hR : reflOK p W = true) (t : ℕ) (b : ZMod p → ℤ) (hb : Demands C k lam b)
    (hs : ∑ h, b h = s) (hm : ∑ x, ((b x : ℤ) : ZMod p) * x = 0)
    (_ : ∀ h, b ((t : ZMod p) * h) = b h) : vecOf p b ∈ W := by
  simp only [List.all_eq_true, List.mem_cons, List.mem_append] at hok hself
  obtain ⟨ψ0, hψ0, hE0, -, -⟩ := cls_spec (H := ZMod p) (hok c0 (Or.inl rfl))
  -- one vector whose first class vanishes is listed
  have via : ∀ b' : ZMod p → ℤ, Demands C k lam b' → ∑ x, b' x = s →
      ∑ x, ((b' x : ℤ) : ZMod p) * x = 0 →
      (∑ x, (b' x : ACl q) * ψ0 (Multiplicative.ofAdd x)) = 0 → vecOf p b' ∈ W := by
    intro b' hb' hs' hm' h0
    have hg := hT (yOf b') (vecOK_yOf hb' hs') (fun r hr => ?_) (fun pr hpr => ?_)
    · have hy : yOf b' = vecOf p b' := rfl
      rw [hy, goodL, m1ok_vecOf b' hm'] at hg
      simpa using hg
    · rcases List.mem_append.1 hr with hr | hr
      · exact hE0 b' h0 r hr
      · obtain ⟨cl, hcl, hr⟩ := List.mem_flatMap.1 hr
        obtain ⟨ψ, hψ, hE, -, hS⟩ := cls_spec (H := ZMod p) (hok cl (Or.inr (Or.inl hcl)))
        have h1 := hb'.charSum_mul_charSum_neg q hqn ψ hψ
        rw [hS (hself cl hcl) b', ← pow_succ'] at h1
        exact hE b' (pow_eq_zero_iff (by positivity) |>.1 h1) r hr
    · obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hpr
      obtain ⟨ψ, hψ, hE, hN, -⟩ := cls_spec (H := ZMod p) (hok cl (Or.inr (Or.inr hcl)))
      rcases mul_eq_zero.1 (hb'.charSum_mul_charSum_neg q hqn ψ hψ) with h | h
      · exact Or.inl (hE b' h)
      · exact Or.inr (hN b' h)
  rcases mul_eq_zero.1 (hb.charSum_mul_charSum_neg q hqn ψ0 hψ0) with h | h
  · exact via b hb hs hm h
  · have hneg : vecOf p (fun x => b (-x)) ∈ W := by
      refine via _ hb.comp_neg ?_ ?_ h
      · rw [← hs]
        exact Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun _ => rfl
      · have e : ∑ x, ((b (-x) : ℤ) : ZMod p) * x = ∑ x, ((b x : ℤ) : ZMod p) * (-x) :=
          Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun x => by simp
        rw [e]
        simp only [mul_neg, Finset.sum_neg_distrib, hm, neg_zero]
    have := (List.all_eq_true.1 hR) _ hneg
    rw [List.contains_iff_mem, refl_vecOf] at this
    exact this

end SignedDifferenceSets.Tomography
