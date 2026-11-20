module

public import SignedDifferenceSets.Channel

/-!
# The join of the contraction and a channel of order 2, for `|U| = 2`

`ψ : G →+ H` with fibres of size 2 (`ker ψ = {0, u}`) and `ε : G →+ ZMod 2` with `ε u = 1`: each
fibre is `{x, x + u}`, so the contraction `c` and the channel `X = twist ε ψ D` give
`{D x, D (x + u)} = {(c ± X)/2}`: in every column `(c ± X)/2 ∈ {0, ±1}`, and `Σ max(|c|, |X|) = k`
(`col_pair`, `col_twoFibre`). C10 and `IsSDS.exists_translate_fixed_twist` give translates of `c`
and `X` fixed by a multiplier `t`; up to sign each lies in the list the coset search returns
(`cosetListCheck`: `valSearch` whose surviving leaves must lie in a given list; `entryVal` reads an
entry back as a vector). `join1` checks that no entry of each list with a relative shift `γ` meets
every column and the count; then there is no SDS (`false_of_join1`; rows
`not_hasSDS_of_join1Row`).
-/

@[expose] public section

namespace SignedDifferenceSets

namespace CosetSearch

open OrbitSearch

/-! ### The coset search with a list of survivors -/

/-- `valSearch` whose leaves that meet the demands and miss no shift must lie in `L` (as shifted
class values in class order). -/
def valSearchL (Ws : List (List (List ℕ))) (C QN k ST : ℕ) (T : ℤ) (L : List (List ℕ)) :
    List (ℕ × ℕ) → ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, pre, su, sq, ab, mm =>
    !leafOK QN k ST su sq ab mm || leafKilledN Ws T C pre.reverse || L.contains pre.reverse
  | (_, z) :: cls, rem, pre, su, sq, ab, mm =>
    allNat (fun u => !keepN C QN ST z rem su sq u ||
        valSearchL Ws C QN k ST T L cls (Nat.sub rem z) (u :: pre) (Nat.add su (Nat.mul z u))
          (Nat.add sq (Nat.mul z (Nat.mul (ndist C u) (ndist C u))))
          (Nat.add ab (Nat.mul z (ndist C u))) (Nat.add mm (Nat.mul z (mmN C u))))
      (spanN C ST z rem su).1 (spanN C ST z rem su).2

theorem valSearchL_cons (Ws : List (List (List ℕ))) (C QN k ST : ℕ) (T : ℤ)
    (L : List (List ℕ)) (r z : ℕ) (cls : List (ℕ × ℕ)) (rem : ℕ) (pre : List ℕ)
    (su sq ab mm : ℕ) :
    valSearchL Ws C QN k ST T L ((r, z) :: cls) rem pre su sq ab mm =
      allNat (fun u => !keepN C QN ST z rem su sq u ||
          valSearchL Ws C QN k ST T L cls (rem - z) (u :: pre) (su + z * u)
            (sq + z * (ndist C u * ndist C u)) (ab + z * ndist C u) (mm + z * mmN C u))
        (spanN C ST z rem su).1 (spanN C ST z rem su).2 := rfl

/-- `valSearchL` is sound: a choice `τ` on the classes that meets the demands is killed at some
shift or lies in `L`. -/
theorem valSearchL_sound {Ws : List (List (List ℕ))} {C QN k ST : ℕ} {T : ℤ}
    {L : List (List ℕ)} (τ : ℕ → ℤ) :
    ∀ (cls : List (ℕ × ℕ)) (rem : ℕ) (pre : List ℕ) (su sq ab mm : ℕ),
      valSearchL Ws C QN k ST T L cls rem pre su sq ab mm = true →
      rem = wsumN (fun _ => 1) cls → (∀ cz ∈ cls, |τ cz.1| ≤ C) →
      su + wsumN (fun r => shiftVal C (τ r)) cls = ST →
      sq + wsumN (fun r => (τ r).natAbs * (τ r).natAbs) cls = QN →
      ab + wsumN (fun r => (τ r).natAbs) cls ≤ k →
      (k - (ab + wsumN (fun r => (τ r).natAbs) cls)) % 2 = 0 →
      k ≤ mm + wsumN (fun r => mmN C (shiftVal C (τ r))) cls →
      leafKilled Ws T (unshift C (pre.reverse ++ cls.map fun cz => shiftVal C (τ cz.1))) = true ∨
        pre.reverse ++ cls.map (fun cz => shiftVal C (τ cz.1)) ∈ L
  | [], _, pre, su, sq, ab, mm, h, _, _, hs, hq, ha, hp, hm => by
    simp only [wsumN, add_zero] at hs hq ha hp hm
    have hl : leafOK QN k ST su sq ab mm = true := by
      simp only [leafOK, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]
      exact ⟨⟨⟨⟨hs, hq⟩, ha⟩, hm⟩, hp⟩
    simp only [valSearchL, hl, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
    simp only [List.map_nil, List.append_nil]
    rcases h with h | h
    · exact Or.inl (leafKilled_of_leafKilledN h)
    · exact Or.inr (by simpa using h)
  | (r, z) :: cls, rem, pre, su, sq, ab, mm, h, hr, hc, hs, hq, ha, hp, hm => by
    simp only [List.mem_cons, forall_eq_or_imp] at hc
    simp only [wsumN, mul_one] at hr hs hq ha hp hm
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
    simp only [valSearchL_cons, allNat_iff] at h
    have hx := h _ hspan.1 hspan.2
    rw [hkeep, Bool.not_true, Bool.false_or] at hx
    have ih := valSearchL_sound τ cls _ _ _ _ _ _ hx hR hc.2 (by omega) (by rw [hnd]; omega)
      (by rw [hnd]; omega) (by rw [hnd]; omega) (by omega)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.map_cons]
      using ih

/-- The coset search whose survivors must lie in `L`, on the numbers `0, …, v − 1`. -/
def cosetListCheck (v : ℕ) (add : ℕ → ℕ → ℕ) (c k : ℕ) (lam : ℤ) (t : ℕ) (s : ℤ)
    (L : List (List ℕ)) : Bool :=
  cycLabelsOK v add t &&
    valSearchL (shiftWs v add t) c (k + lam * (c - 1)).toNat k (s + c * v).toNat (lam * c) L
      (sortedCls v add t) (wsumN (fun _ => 1) (sortedCls v add t)) [] 0 0 0 0

/-- `cosetListCheck` lists every `f` that `cosetCheck_sound` rules out: its shifted values on the
classes lie in `L`. -/
theorem cosetListCheck_sound {v : ℕ} {add : ℕ → ℕ → ℕ} {c k : ℕ} {lam : ℤ} {t : ℕ} {s : ℤ}
    {L : List (List ℕ)} (h : cosetListCheck v add c k lam t s L = true) (f : ℕ → ℤ)
    (hb : ∀ y < v, |f y| ≤ c) (hinv : ∀ y < v, f (mulIdx add y t t) = f y)
    (hs : ∑ y ∈ Finset.range v, f y = s)
    (hq : ∑ y ∈ Finset.range v, f y * f y = k + lam * ((c : ℤ) - 1))
    (ha : ∑ y ∈ Finset.range v, |f y| ≤ k)
    (hp : ((k : ℤ) - ∑ y ∈ Finset.range v, |f y|) % 2 = 0)
    (hm : (k : ℤ) ≤ ∑ y ∈ Finset.range v, maxMarked c (f y))
    (hadd : ∀ y g, y < v → g < v → add y g < v)
    (hcorr : ∀ g, 0 < g → g < v → ∑ y ∈ Finset.range v, f y * f (add y g) = lam * c) :
    (sortedCls v add t).map (fun cz => shiftVal c (f cz.1)) ∈ L := by
  simp only [cosetListCheck, Bool.and_eq_true] at h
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
  have hsq : wsumN (fun r => (f r).natAbs * (f r).natAbs) (sortedCls v add t) =
      (k + lam * (c - 1)).toNat := by
    have e : (wsumN (fun r => (f r).natAbs * (f r).natAbs) (sortedCls v add t) : ℤ) =
        k + lam * (c - 1) := by
      rw [natCast_wsumN_sq, ← hq]
      exact hw fun x => x * x
    rw [← e, Int.toNat_natCast]
  have hab : (wsumN (fun r => (f r).natAbs) (sortedCls v add t) : ℤ) =
      ∑ y ∈ Finset.range v, |f y| := by
    rw [natCast_wsumN_abs]
    exact hw fun x => |x|
  have hmm : (k : ℤ) ≤ wsumN (fun r => mmN c (shiftVal c (f r))) (sortedCls v add t) := by
    rw [natCast_wsumN]
    refine hm.trans (le_of_eq_of_le (hw fun x => maxMarked c x).symm ?_)
    exact wsum_mono _ fun cz hcz => maxMarked_le_mmN (hb' cz hcz)
  rw [← hab] at ha hp
  have hk := valSearchL_sound f _ _ [] 0 0 0 0 hv rfl hb' (by rw [zero_add, hsu])
    (by rw [zero_add, hsq]) (by rw [zero_add]; exact_mod_cast ha) (by rw [zero_add]; omega)
    (by rw [zero_add]; exact_mod_cast hmm)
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

/-! ### The vector of a list entry -/

/-- The value `us` holds at the class with root `x` (`0` if none). -/
def lookup : List (ℕ × ℕ) → List ℕ → ℕ → ℕ
  | (r, _) :: cls, u :: us, x => if r = x then u else lookup cls us x
  | _, _, _ => 0

theorem lookup_map (F : ℕ → ℕ) : ∀ (cls : List (ℕ × ℕ)) (x : ℕ), x ∈ cls.map Prod.fst →
    lookup cls (cls.map fun cz => F cz.1) x = F x
  | [], x, h => by simp at h
  | (r, z) :: cls, x, h => by
    simp only [List.map_cons, lookup]
    split_ifs with hr
    · rw [hr]
    · rcases List.mem_cons.1 h with h | h
      · exact absurd h.symm hr
      · exact lookup_map F cls x h

/-- The vector of the entry `us` (shifted class values in `sortedCls`'s order) on `0, …, v − 1`. -/
def entryVal (v : ℕ) (add : ℕ → ℕ → ℕ) (t c : ℕ) (us : List ℕ) (y : ℕ) : ℤ :=
  (lookup (sortedCls v add t) us (cycLab v add t y) : ℤ) - c

/-- An entry made from `f` (constant on the cycles of `t`, `|f| ≤ c`) gives back `f`. -/
theorem entryVal_eq {v : ℕ} {add : ℕ → ℕ → ℕ} {t c : ℕ} (hl : cycLabelsOK v add t = true)
    {f : ℕ → ℤ} (hinv : ∀ y < v, f (mulIdx add y t t) = f y) (hb : ∀ y < v, |f y| ≤ c)
    {y : ℕ} (hy : y < v) :
    entryVal v add t c ((sortedCls v add t).map fun cz => shiftVal c (f cz.1)) y = f y := by
  have hlab := labelsOK_spec (f := f) hl hinv
  have hperm : (sortedCls v add t).Perm (classes v (cycLab v add t) (cycDist v add t)) :=
    perm_sortBySize _
  have hkeys : (classes v (cycLab v add t) (cycDist v add t)).map Prod.fst =
      roots v (cycDist v add t) := by
    simp [classes, List.map_map, Function.comp_def]
  have hrs : ((sortedCls v add t).map Prod.fst).Perm (roots v (cycDist v add t)) := by
    rw [← hkeys]
    exact hperm.map Prod.fst
  have hroot : cycLab v add t y ∈ (sortedCls v add t).map Prod.fst :=
    hrs.mem_iff.2 (by
      simp only [roots, List.mem_filter, List.mem_range, beq_iff_eq]
      exact ⟨(hlab y hy).1, (hlab y hy).2.1⟩)
  have e := lookup_map (fun r => shiftVal c (f r)) _ _ hroot
  rw [entryVal, e, natCast_shiftVal (hb _ (hlab y hy).1), ← (hlab y hy).2.2]
  ring

/-! ### Splitting the list search over several declarations -/

/-- `valSearchL` from the node `n`. -/
def Node.runL (Ws : List (List (List ℕ))) (C QN k ST : ℕ) (T : ℤ) (L : List (List ℕ))
    (n : Node) : Bool :=
  valSearchL Ws C QN k ST T L n.cls n.rem n.pre n.su n.sq n.ab n.mm

/-- `valSearchL` holds at a node when it holds at every node of its frontier. -/
theorem valSearchL_of_frontier {Ws : List (List (List ℕ))} {C QN k ST : ℕ} {T : ℤ}
    {L : List (List ℕ)} :
    ∀ (d : ℕ) (cls : List (ℕ × ℕ)) (rem : ℕ) (pre : List ℕ) (su sq ab mm : ℕ),
      (∀ n ∈ frontier C QN ST d cls rem pre su sq ab mm, n.runL Ws C QN k ST T L = true) →
      valSearchL Ws C QN k ST T L cls rem pre su sq ab mm = true
  | 0, _, _, _, _, _, _, _, h => h _ List.mem_cons_self
  | _ + 1, [], _, _, _, _, _, _, h => h _ List.mem_cons_self
  | d + 1, (r, z) :: cls, rem, pre, su, sq, ab, mm, h => by
    simp only [valSearchL_cons, allNat_iff]
    intro u h1 h2
    cases hk : keepN C QN ST z rem su sq u
    · rfl
    · simp only [Bool.not_true, Bool.false_or]
      refine valSearchL_of_frontier d cls _ _ _ _ _ _ fun n hn => h n ?_
      simp only [frontier, mem_flatNat]
      exact ⟨u, h1, h2, by simpa only [hk, ↓reduceIte] using hn⟩

/-- `cosetListCheck`'s search from a node. -/
def cosetListRun (v : ℕ) (add : ℕ → ℕ → ℕ) (c k : ℕ) (lam : ℤ) (t : ℕ) (s : ℤ)
    (L : List (List ℕ)) (n : Node) : Bool :=
  n.runL (shiftWs v add t) c (k + lam * (c - 1)).toNat k (s + c * v).toNat (lam * c) L

theorem cosetListCheck_of_nodes {v : ℕ} {add : ℕ → ℕ → ℕ} {c k : ℕ} {lam : ℤ} {t : ℕ} {s : ℤ}
    {L : List (List ℕ)} {d : ℕ} (hl : cycLabelsOK v add t = true)
    (h : ∀ n ∈ cosetNodes v add c k lam t s d, cosetListRun v add c k lam t s L n = true) :
    cosetListCheck v add c k lam t s L = true := by
  rw [cosetListCheck, hl, Bool.true_and]
  exact valSearchL_of_frontier d _ _ _ _ _ _ _ h

end CosetSearch

open CosetSearch OrbitSearch KleinTomography

/-! ### On a group -/

section Group

variable {H : Type*} [AddCommGroup H] [Fintype H] [Indexed H]

/-- `a` on `H`'s numbers (`0` past the end). -/
def natFun (a : H → ℤ) (y : ℕ) : ℤ :=
  if hy : y < Indexed.size H then a (Indexed.equiv.symm ⟨y, hy⟩) else 0

omit [Fintype H] in
theorem natFun_equiv (a : H → ℤ) (x : H) : natFun a (Indexed.equiv x) = a x := by
  simp [natFun]

omit [Fintype H] in
theorem exists_equiv_eq {y : ℕ} (hy : y < Indexed.size H) :
    ∃ x : H, (Indexed.equiv x : ℕ) = y :=
  ⟨Indexed.equiv.symm ⟨y, hy⟩, by simp⟩

omit [Fintype H] in
/-- `natFun a` is fixed by `t` on the numbers and bounded by `c` when `a` is. -/
theorem natFun_facts {a : H → ℤ} {t c : ℕ} (ht : ∀ x, a (t • x) = a x) (hb : ∀ x, |a x| ≤ c) :
    (∀ y < Indexed.size H, natFun a (mulIdx (Indexed.addIdx H) y t t) = natFun a y) ∧
      ∀ y < Indexed.size H, |natFun a y| ≤ c := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨x, rfl⟩ := exists_equiv_eq hy
    rw [← Indexed.equiv_nsmul x t t le_rfl, natFun_equiv, natFun_equiv, ht]
  · obtain ⟨x, rfl⟩ := exists_equiv_eq hy
    rw [natFun_equiv]
    exact hb x

/-- Every `a : H → ℤ` fixed by `x ↦ t x` that meets what C3 and C7 demand of coset sums with
fibres of size `c`, with `Σ a = s`, is in the list `cosetListCheck` was given. -/
theorem mem_of_cosetListCheck {c k : ℕ} {lam : ℤ} {t : ℕ} {s : ℤ} {L : List (List ℕ)}
    (h : cosetListCheck (Indexed.size H) (Indexed.addIdx H) c k lam t s L = true) {a : H → ℤ}
    (hd : Demands c k lam a) (hm : (k : ℤ) ≤ ∑ x, maxMarked c (a x))
    (ht : ∀ x, a (t • x) = a x) (hs : ∑ x, a x = s) :
    (sortedCls (Indexed.size H) (Indexed.addIdx H) t).map
      (fun cz => shiftVal c (natFun a cz.1)) ∈ L := by
  classical
  have hsum (F : ℤ → ℤ) : ∑ y ∈ Finset.range (Indexed.size H), F (natFun a y) = ∑ x, F (a x) := by
    rw [← sum_equiv (G := H) fun y => F (natFun a y)]
    simp only [natFun_equiv]
  obtain ⟨hinv, hb⟩ := natFun_facts ht hd.bound
  refine cosetListCheck_sound h (natFun a) hb hinv ?_ ?_ ?_ ?_ ?_ (fun y g hy hg => ?_)
    (fun g hg0 hg => ?_)
  · rw [← hs]
    exact hsum fun x => x
  · rw [hsum fun x => x * x]
    exact hd.sq
  · rw [hsum fun x => |x|]
    exact hd.abs
  · rw [hsum fun x => |x|]
    exact hd.parity
  · rw [hsum fun x => maxMarked c x]
    exact hm
  · obtain ⟨x, rfl⟩ := exists_equiv_eq hy
    obtain ⟨x', rfl⟩ := exists_equiv_eq hg
    rw [← Indexed.equiv_add]
    exact (Indexed.equiv _).isLt
  · obtain ⟨gH, rfl⟩ := exists_equiv_eq hg
    have hne : gH ≠ 0 := by
      rintro rfl
      rw [Indexed.equiv_zero] at hg0
      omega
    rw [← hd.corr gH hne,
      ← sum_equiv (G := H) fun y => natFun a y * natFun a (Indexed.addIdx H y (Indexed.equiv gH))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Indexed.equiv_add, natFun_equiv, natFun_equiv]

theorem sign_of_mul_self {x s : ℤ} (h : x * x = s * s) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ σ * x = s := by
  rcases mul_self_eq_mul_self_iff.1 h with h | h
  · exact ⟨1, Or.inl rfl, by rw [one_mul, h]⟩
  · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩

omit [Indexed H] in
theorem Demands.sign {c k : ℕ} {lam : ℤ} {b : H → ℤ} (hb : Demands c k lam b) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) : Demands c k lam (fun h => σ * b h) := by
  rcases hσ with rfl | rfl
  · simpa only [one_mul] using hb
  · simpa only [neg_one_mul] using hb.neg

theorem maxMarked_sign (c x : ℤ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    maxMarked c (σ * x) = maxMarked c x := by
  rcases hσ with rfl | rfl
  · rw [one_mul]
  · rw [neg_one_mul, maxMarked_neg]

/-- A fixed translate of `b` (by every `t`), signed so that its sum is `s`, lies in the list of a
passing `cosetListCheck`, and gives `b` back through `entryVal`. -/
theorem exists_entry {c k' : ℕ} {lam' : ℤ} {t : ℕ} {s : ℤ} {L : List (List ℕ)}
    (hL : cosetListCheck (Indexed.size H) (Indexed.addIdx H) c k' lam' t s L = true)
    {b : H → ℤ} {b₀ : H} (hd : Demands c k' lam' b)
    (hm : (k' : ℤ) ≤ ∑ x, maxMarked c (b x)) (hfix : ∀ x, b (t • x + b₀) = b (x + b₀))
    (hs : (∑ x, b x) * (∑ x, b x) = s * s) :
    ∃ us ∈ L, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ x : H,
      entryVal (Indexed.size H) (Indexed.addIdx H) t c us (Indexed.equiv x) = σ * b (x + b₀) := by
  obtain ⟨σ, hσ, hσs⟩ := sign_of_mul_self hs
  let b' : H → ℤ := fun x => σ * b (x + b₀)
  have hd' : Demands c k' lam' b' := (hd.translate b₀).sign hσ
  have hm' : (k' : ℤ) ≤ ∑ x, maxMarked c (b' x) := by
    simp only [b', maxMarked_sign _ _ hσ]
    rw [Fintype.sum_equiv (Equiv.addRight b₀) (fun x => maxMarked c (b (x + b₀)))
      (fun x => maxMarked c (b x)) fun _ => rfl]
    exact hm
  have ht' : ∀ x, b' (t • x) = b' x := fun x => by simp only [b', hfix]
  have hs' : ∑ x, b' x = s := by
    simp only [b']
    rw [← Finset.mul_sum, Fintype.sum_equiv (Equiv.addRight b₀) (fun x => b (x + b₀)) b
      fun _ => rfl, hσs]
  refine ⟨_, mem_of_cosetListCheck hL hd' hm' ht' hs', σ, hσ, fun x => ?_⟩
  simp only [cosetListCheck, Bool.and_eq_true] at hL
  obtain ⟨hinv, hb⟩ := natFun_facts ht' hd'.bound
  rw [entryVal_eq hL.1 hinv hb (Indexed.equiv x).isLt, natFun_equiv]

end Group

open CosetSearch in
/-- The list search's nodes `a, …, b − 1`, `d` levels down, all pass. -/
def cosetListSlice (ds : List ℕ) (c k : ℕ) (lam : ℤ) (t : ℕ) (s : ℤ) (L : List (List ℕ))
    (d a b : ℕ) : Bool :=
  onGrp ds fun v add =>
    sliceOK (cosetNodes v add c k lam t s d) (cosetListRun v add c k lam t s L) a b

open CosetSearch in
/-- The list search from `cosetTop` and slices `[0, c₁), [c₁, c₂), …` of the nodes `d` levels
down. -/
theorem cosetList_of_slices {ds : List ℕ} {c k : ℕ} {lam : ℤ} {t : ℕ} {s : ℤ}
    {L : List (List ℕ)} {d : ℕ} (cuts : List ℕ)
    (htop : cosetTop ds c k lam t s d (lastCut 0 cuts) = true)
    (hsl : SlicesPass (cosetListSlice ds c k lam t s L d) (0 :: cuts)) :
    onGrp ds (fun v add => cosetListCheck v add c k lam t s L) = true := by
  obtain ⟨hds, htop⟩ := onGrp_spec htop
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htop
  have e : cosetListSlice ds c k lam t s L d = fun a b =>
      sliceOK (cosetNodes (@Indexed.size (Grp ds) _ (Grp.indexed ds hds))
        (@Indexed.addIdx (Grp ds) _ (Grp.indexed ds hds)) c k lam t s d)
        (cosetListRun (@Indexed.size (Grp ds) _ (Grp.indexed ds hds))
          (@Indexed.addIdx (Grp ds) _ (Grp.indexed ds hds)) c k lam t s L) a b := by
    funext a b
    simp only [cosetListSlice, onGrp, dite_eq_left hds]
  rw [e] at hsl
  simp only [onGrp, dite_eq_left hds]
  exact cosetListCheck_of_nodes htop.1 fun n hn =>
    all_of_slices cuts 0 hsl htop.2 n (by rwa [List.drop_zero])

/-! ### Fibres of size 2 -/

/-- Column test: `(a + b)/2` and `(a − b)/2` in `{0, ±1}`. -/
def colOK (a b : ℤ) : Bool :=
  decide (-2 ≤ a + b ∧ a + b ≤ 2) && decide (-2 ≤ a - b ∧ a - b ≤ 2) && decide ((a + b) % 2 = 0)

theorem colOK_iff (a b : ℤ) : colOK a b = true ↔
    ((-2 ≤ a + b ∧ a + b ≤ 2) ∧ (-2 ≤ a - b ∧ a - b ≤ 2)) ∧ (a + b) % 2 = 0 := by
  simp only [colOK, Bool.and_eq_true, decide_eq_true_eq]

theorem colOK_signs {a b σ τ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) :
    colOK (σ * a) (τ * b) = colOK a b := by
  rw [Bool.eq_iff_iff, colOK_iff, colOK_iff]
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> constructor <;> intro h <;> omega

theorem abs_signs {a σ : ℤ} (hσ : σ = 1 ∨ σ = -1) : |σ * a| = |a| := by
  rcases hσ with rfl | rfl <;> simp

/-- The two values of a fibre `{x, x + u}`: the column passes and `max(|c|, |X|)` counts it. -/
theorem col_pair (p q : SignType) (e : ZMod 2) :
    colOK ((p : ℤ) + q) (bitSign e * p + bitSign (e + 1) * q) = true ∧
      max |(p : ℤ) + q| |bitSign e * p + bitSign (e + 1) * q| = |(p : ℤ)| + |(q : ℤ)| := by
  revert p q e
  decide +kernel

section Pair

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
  [DecidableEq H]

/-- With fibres of size 2 and `u ∈ ker ψ`, `ε u = 1`, every column of the contraction and the
channel passes `colOK`, and `max(|c|, |X|)` is the column's marked count. -/
theorem col_twoFibre (ψ : G →+ H) (hψ : Function.Surjective ψ)
    (hcard : Fintype.card G = 2 * Fintype.card H) (ε : G →+ ZMod 2) {u : G} (hu : ψ u = 0)
    (hεu : ε u = 1) (D : G → SignType) (h : H) :
    colOK (contract ψ D h) (twist ε ψ D h) = true ∧
      max |contract ψ D h| |twist ε ψ D h| = ∑ x ∈ fibre ψ h, |(D x : ℤ)| := by
  classical
  obtain ⟨x, rfl⟩ := hψ h
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hεu
  have hne : x ≠ x + u := fun e => hu0 (by simpa using e.symm)
  have hfib : fibre ψ (ψ x) = {x, x + u} := by
    refine (Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> simp [fibre, hu]
    · rw [card_fibre_eq hψ hcard, Finset.card_pair hne]
  have hc : contract ψ D (ψ x) = D x + D (x + u) := by
    change ∑ y ∈ fibre ψ (ψ x), (D y : ℤ) = _
    rw [hfib, Finset.sum_pair hne]
  have hX : twist ε ψ D (ψ x) = bitSign (ε x) * D x + bitSign (ε x + 1) * D (x + u) := by
    rw [twist, hfib, Finset.sum_pair hne, map_add, hεu]
  rw [hc, hX, hfib, Finset.sum_pair hne]
  exact col_pair (D x) (D (x + u)) (ε x)

end Pair

/-! ### The join -/

/-- The entries `fc`, `fx` with `fx` shifted by `γ` meet every column and the count `k`. -/
def pairOK (v : ℕ) (add : ℕ → ℕ → ℕ) (k : ℕ) (fc fx : ℕ → ℤ) (γ : ℕ) : Bool :=
  allTo (fun y => colOK (fc y) (fx (add y γ))) v &&
    sumTo (fun y => max |fc y| |fx (add y γ)|) v == (k : ℤ)

/-- No entry of `Lc`, entry of `Lx` and shift `γ` pair up. -/
def join1 (v : ℕ) (add : ℕ → ℕ → ℕ) (t c k : ℕ) (Lc Lx : List (List ℕ)) : Bool :=
  Lc.all fun uc => Lx.all fun ux =>
    allTo (fun γ => !pairOK v add k (entryVal v add t c uc) (entryVal v add t c ux) γ) v

/-! ### The join on precomputed vectors

`join1` reads each entry through `entryVal`, which recomputes the classes; `join1V` reads vectors
given once as data, checked against the lists by `vecOf` (`join1_of_vecs`). -/

/-- The vector of an entry on `0, …, v − 1`. -/
def vecOf (v : ℕ) (add : ℕ → ℕ → ℕ) (t c : ℕ) (us : List ℕ) : List ℤ :=
  (List.range v).map (entryVal v add t c us)

/-- `join1` on the vectors `VLc`, `VLx`. -/
def join1V (v : ℕ) (add : ℕ → ℕ → ℕ) (k : ℕ) (VLc VLx : List (List ℤ)) : Bool :=
  VLc.all fun fc => VLx.all fun fx =>
    allTo (fun γ => !pairOK v add k (fun y => fc.getD y 0) (fun y => fx.getD y 0) γ) v

theorem getD_vecOf {v : ℕ} {add : ℕ → ℕ → ℕ} {t c : ℕ} {us : List ℕ} {y : ℕ} (hy : y < v) :
    (vecOf v add t c us).getD y 0 = entryVal v add t c us y := by
  simp [vecOf, List.getD_eq_getElem?_getD, hy]

theorem allTo_congr {p q : ℕ → Bool} {n : ℕ} (h : ∀ i < n, p i = q i) :
    allTo p n = allTo q n := by
  rw [Bool.eq_iff_iff, allTo_iff, allTo_iff]
  exact ⟨fun hp i hi => (h i hi) ▸ hp i hi, fun hq i hi => (h i hi).symm ▸ hq i hi⟩

theorem sumTo_congr {f g : ℕ → ℤ} {n : ℕ} (h : ∀ i < n, f i = g i) : sumTo f n = sumTo g n := by
  rw [sumTo_eq, sumTo_eq]
  exact Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.1 hi)

theorem pairOK_congr {v : ℕ} {add : ℕ → ℕ → ℕ} {k : ℕ} {fc fx gc gx : ℕ → ℤ} {γ : ℕ}
    (hadd : ∀ y, y < v → add y γ < v) (hc : ∀ y < v, fc y = gc y) (hx : ∀ y < v, fx y = gx y) :
    pairOK v add k fc fx γ = pairOK v add k gc gx γ := by
  unfold pairOK
  rw [allTo_congr fun y hy => by rw [hc y hy, hx _ (hadd y hy)],
    sumTo_congr fun y hy => by rw [hc y hy, hx _ (hadd y hy)]]

/-- `join1` from the join on vectors that `vecOf` gives for the lists. -/
theorem join1_of_vecs {v : ℕ} {add : ℕ → ℕ → ℕ} (hadd : ∀ y g, y < v → g < v → add y g < v)
    {t c k : ℕ} {Lc Lx : List (List ℕ)} {VLc VLx : List (List ℤ)}
    (hc : Lc.map (vecOf v add t c) = VLc) (hx : Lx.map (vecOf v add t c) = VLx)
    (hj : join1V v add k VLc VLx = true) : join1 v add t c k Lc Lx = true := by
  simp only [join1, join1V, List.all_eq_true] at hj ⊢
  intro uc huc ux hux
  have h1 := hj _ (by rw [← hc]; exact List.mem_map_of_mem huc) _
    (by rw [← hx]; exact List.mem_map_of_mem hux)
  rw [allTo_iff] at h1 ⊢
  intro γ hγ
  rw [← h1 γ hγ, pairOK_congr (fun y hy => hadd y γ hy hγ) (fun y hy => (getD_vecOf hy).symm)
    (fun y hy => (getD_vecOf hy).symm)]

theorem addIdx_lt {H : Type*} [AddCommGroup H] [Indexed H] {y g : ℕ} (hy : y < Indexed.size H)
    (hg : g < Indexed.size H) : Indexed.addIdx H y g < Indexed.size H := by
  obtain ⟨x, rfl⟩ := exists_equiv_eq hy
  obtain ⟨x', rfl⟩ := exists_equiv_eq hg
  rw [← Indexed.equiv_add]
  exact (Indexed.equiv _).isLt

/-- The join on vectors, one contraction entry at a time (one declaration each). -/
theorem onGrp_join1V_cons {ds : List ℕ} {k : ℕ} {a : List ℤ} {l VLx : List (List ℤ)}
    (h1 : onGrp ds (fun v add => join1V v add k [a] VLx) = true)
    (h2 : onGrp ds (fun v add => join1V v add k l VLx) = true) :
    onGrp ds (fun v add => join1V v add k (a :: l) VLx) = true := by
  obtain ⟨hds, h1⟩ := onGrp_spec h1
  obtain ⟨hds₂, h2⟩ := onGrp_spec h2
  simp only [onGrp, dite_eq_left hds]
  simp only [join1V, List.all_cons, List.all_nil, Bool.and_true] at h1 h2 ⊢
  rw [h1, h2, Bool.and_self]

theorem onGrp_join1V_nil {ds : List ℕ} {k : ℕ} {VLx : List (List ℤ)} (hds : ∀ d ∈ ds, 0 < d) :
    onGrp ds (fun v add => join1V v add k [] VLx) = true := by
  simp only [onGrp, dite_eq_left hds, join1V, List.all_nil]

/-- `join1` on a row's quotient from the vectors. -/
theorem onGrp_join1_of_vecs {ds : List ℕ} {t c k : ℕ} {Lc Lx : List (List ℕ)}
    {VLc VLx : List (List ℤ)}
    (hc : onGrp ds (fun v add => decide (Lc.map (vecOf v add t c) = VLc)) = true)
    (hx : onGrp ds (fun v add => decide (Lx.map (vecOf v add t c) = VLx)) = true)
    (hj : onGrp ds (fun v add => join1V v add k VLc VLx) = true) :
    onGrp ds (fun v add => join1 v add t c k Lc Lx) = true := by
  obtain ⟨hds, hc⟩ := onGrp_spec hc
  obtain ⟨hds₂, hx⟩ := onGrp_spec hx
  obtain ⟨hds₃, hj⟩ := onGrp_spec hj
  simp only [onGrp, dite_eq_left hds]
  exact join1_of_vecs (fun y g hy hg => @addIdx_lt (Grp ds) _ (Grp.indexed ds hds) y g hy hg)
    (of_decide_eq_true hc) (of_decide_eq_true hx) hj

section Join

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
  [DecidableEq H] [Indexed H] {k : ℕ} {lam : ℤ} {D : G → SignType}

omit [DecidableEq H] in
/-- No SDS when the lists of `cosetListCheck` hold every fixed contraction (sum `s`) and every
fixed channel of order 2 (sum `s₂ = √n`) up to sign, and `join1` pairs none of them up. -/
theorem false_of_join1 (hD : IsSDS k lam D) (ψ : G →+ H) (hψ : Function.Surjective ψ)
    (hcard : Fintype.card G = 2 * Fintype.card H) (ε : G →+ ZMod 2) {u : G} (hu : ψ u = 0)
    (hεu : ε u = 1) {n : ℕ} (hn : (n : ℤ) = k - lam) (hn0 : 0 < n) (hlam : 0 ≤ lam)
    (hcop : Nat.Coprime (Fintype.card H) n) {t : ℕ} (htH : Nat.Coprime t (Fintype.card H))
    (ht : ∀ p : ℕ, p.Prime → p ∣ n → ∃ f : ℕ, ∀ x : H, t • x = p ^ f • x) {s s₂ : ℤ}
    (hs : s * s = k + lam * (2 * Fintype.card H - 1)) (hs₂ : s₂ * s₂ = n)
    {Lc Lx : List (List ℕ)}
    (hc : cosetListCheck (Indexed.size H) (Indexed.addIdx H) 2 k lam t s Lc = true)
    (hx : cosetListCheck (Indexed.size H) (Indexed.addIdx H) 2 n 0 t s₂ Lx = true)
    (hj : join1 (Indexed.size H) (Indexed.addIdx H) t 2 k Lc Lx = true) : False := by
  classical
  have hn0' : (k : ℤ) - lam ≠ 0 := by rw [← hn]; exact_mod_cast hn0.ne'
  have hcop' : IsCoprime (Fintype.card H : ℤ) ((k : ℤ) - lam) := by
    rw [← hn]; exact Nat.isCoprime_iff_coprime.2 hcop
  have ht' : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (k : ℤ) - lam → ∃ f : ℕ, ∀ x : H, t • x = p ^ f • x :=
    fun p hp hpn => ht p hp (by rw [← hn] at hpn; exact_mod_cast hpn)
  have hfib := card_fibre_eq hψ hcard
  -- the contraction
  have hda : Demands 2 k lam (contract ψ D) :=
    { bound := fun h => by have := abs_contract_le ψ D h; rwa [hfib] at this
      sq := by rw [hD.contract_sq ψ, hfib 0]; norm_num
      corr := fun g hg => by rw [hD.contract_autocorr ψ g hg, hfib]
      abs := hD.sum_abs_contract_le ψ
      parity := hD.sum_abs_contract_parity ψ }
  have hma : (k : ℤ) ≤ ∑ h, maxMarked ((2 : ℕ) : ℤ) (contract ψ D h) := by
    rw [← hD.sum_marked ψ]
    refine Finset.sum_le_sum fun h _ => marked_le_maxMarked _ D h ?_
    have := marked_le_card ψ D h
    rw [hfib] at this
    exact_mod_cast this
  obtain ⟨b₀, hb₀⟩ := hD.exists_translate_fixed_contract' ψ hψ hcard hn0' hcop'
  have hsa : (∑ h, contract ψ D h) * (∑ h, contract ψ D h) = s * s := by
    rw [← sq, hD.sum_contract_sq ψ hψ hcard, hs]
    push_cast
    ring
  obtain ⟨uc, huc, σ, hσ, hcv⟩ := exists_entry hc hda hma (hb₀ t htH ht') hsa
  -- the channel
  have hdx : Demands 2 n 0 (twist ε ψ D) := twist_demands hD ε ψ hψ hcard hu hεu hn
  have hmx : (n : ℤ) ≤ ∑ h, maxMarked ((2 : ℕ) : ℤ) (twist ε ψ D h) :=
    twist_le_sum_maxMarked hD ε ψ hψ hcard hn hlam
  obtain ⟨b₁, hb₁⟩ := hD.exists_translate_fixed_twist ε ψ hu hεu hn0' hcop'
  have hsx : (∑ h, twist ε ψ D h) * (∑ h, twist ε ψ D h) = s₂ * s₂ := by
    rw [twist_sum_sq_of_isSDS hD ε ψ hu hεu, hs₂, hn]
  obtain ⟨ux, hux, τ, hτ, hxv⟩ := exists_entry hx hdx hmx (hb₁ t htH ht') hsx
  -- the pair `(uc, ux)` with `γ = b₀ − b₁` passes, against `join1`
  simp only [join1, List.all_eq_true] at hj
  have hγ := (allTo_iff _ _).1 (hj uc huc ux hux) _ (Indexed.equiv (b₀ - b₁)).isLt
  have hcol (x : H) :
      entryVal (Indexed.size H) (Indexed.addIdx H) t 2 ux
        (Indexed.addIdx H (Indexed.equiv x) (Indexed.equiv (b₀ - b₁))) =
          τ * twist ε ψ D (x + b₀) := by
    rw [← Indexed.equiv_add, hxv, show x + (b₀ - b₁) + b₁ = x + b₀ by abel]
  have hp : pairOK (Indexed.size H) (Indexed.addIdx H) k
      (entryVal (Indexed.size H) (Indexed.addIdx H) t 2 uc)
      (entryVal (Indexed.size H) (Indexed.addIdx H) t 2 ux) (Indexed.equiv (b₀ - b₁)) = true := by
    simp only [pairOK, Bool.and_eq_true, allTo_iff, beq_iff_eq]
    refine ⟨fun y hy => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := exists_equiv_eq hy
      rw [hcv, hcol, colOK_signs hσ hτ]
      exact (col_twoFibre ψ hψ hcard ε hu hεu D (x + b₀)).1
    · rw [sumTo_eq, ← sum_equiv (G := H)]
      simp only [hcv, hcol, abs_signs hσ, abs_signs hτ]
      rw [Fintype.sum_equiv (Equiv.addRight b₀)
        (fun x => max |contract ψ D (x + b₀)| |twist ε ψ D (x + b₀)|)
        (fun x => max |contract ψ D x| |twist ε ψ D x|) fun _ => rfl,
        Finset.sum_congr rfl fun h _ => (col_twoFibre ψ hψ hcard ε hu hεu D h).2, sum_fibre,
        hD.sum_abs]
  rw [hp] at hγ
  exact absurd hγ (by decide)

end Join

/-! ### Rows -/

/-- A row `Grp ms` with `|U| = 2` (fibres of size 2 onto `Grp ds`), `λ ≥ 0`: no SDS when the lists
`Lc` (contraction, `CosetRow` for `(k, λ, s)`) and `Lx` (channel along the form `as`, nontrivial at
`us ∈ ker`, `CosetRow` for `(n, 0, s₂)`) pass `cosetListCheck` and `join1` pairs none of them up. -/
theorem not_hasSDS_of_join1Row {ms ds as us : List ℕ} {k n t : ℕ} {lam s s₂ : ℤ}
    {Lc Lx : List (List ℕ)} (hdv : Dvds ds ms) (hF : FormOk 2 as ms)
    (hu : quot ms ds hdv (Grp.ofList ms us) = 0) (hεu : form 2 as ms hF (Grp.ofList ms us) = 1)
    (hn : (n : ℤ) = k - lam) (hlam : 0 ≤ lam) (hrow : CosetRow ms ds 2 k lam t s)
    (hrow₂ : CosetRow ms ds 2 n 0 t s₂)
    (hc : onGrp ds (fun v add => cosetListCheck v add 2 k lam t s Lc) = true)
    (hx : onGrp ds (fun v add => cosetListCheck v add 2 n 0 t s₂ Lx) = true)
    (hj : onGrp ds (fun v add => join1 v add t 2 k Lc Lx) = true)
    (inst : Fintype (Grp ms)) : ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨-, hprod, -, -, -, -, hss⟩ := hrow
  obtain ⟨-, -, hn', hcop, htH, hpf, hss₂⟩ := hrow₂
  obtain ⟨hds, hc⟩ := onGrp_spec hc
  obtain ⟨hds₂, hx⟩ := onGrp_spec hx
  obtain ⟨hds₃, hj⟩ := onGrp_spec hj
  let _ : Fintype (Grp ds) := Grp.fintype ds hds
  have hφ := quot_surjective ms ds hdv
  have hcard : Fintype.card (Grp ms) = 2 * Fintype.card (Grp ds) := by
    rw [Grp.card_eq, Grp.card_eq, hprod]
  have hnn : ((n : ℤ) - 0).toNat = n := by simp
  rw [hnn] at hcop hpf
  have hn0 : 0 < n := by omega
  refine @false_of_join1 (Grp ms) (Grp ds) _ inst _ _ (Grp.indexed ds hds) k lam D hD
    (quot ms ds hdv) hφ hcard (form 2 as ms hF) _ hu hεu n hn hn0 hlam
    (by rw [Grp.card_eq]; exact hcop) t (by rw [Grp.card_eq]; exact htH) (fun p hp hpn => ?_) s s₂
    (by rw [hss, Grp.card_eq, hprod]; push_cast; ring) (by simpa using hss₂) Lc Lx hc hx hj
  obtain ⟨f, -, hf⟩ := hpf p (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hn0 hpn)))
    (Nat.mod_eq_zero_of_dvd hpn) (isPrimeTD_of_prime hp)
  exact ⟨f, Grp.nsmul_eq_of_mod ds hf⟩

end SignedDifferenceSets
