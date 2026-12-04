module

public import SignedDifferenceSets.CosetSearch

/-!
# The coset search with prescribed fibre sums (RL's lift, hand-over H127)

`fibSearch` is `CosetSearch.valSearch` with one more state: for each fibre `j` (a coset of the
kernel of `H̃ → H`) the shifted residual `res j` (the target minus the sum so far, plus `C` times
the count left) and the count `cnt j` of its elements not yet assigned, both in ℕ. Each class of
`x ↦ t x` on `H̃` comes with its incidence row `a` (its elements per fibre); a shifted value
`u = x + C` is cut unless `a u ≤ res` and `res − a u ≤ 2C (cnt − a)` in every fibre (the rest can
still reach the target), and updates `res ← res − a u`, `cnt ← cnt − a`: `Nat` arithmetic called
directly, as in `valSearch`. Soundness (`fibSearch_sound`): along a true choice the shifted
residual is the remaining classes' `Σ a u` (`contrib`), which never fails the cut, so the choice
reaches a leaf and is killed there as in `valSearch`.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace LiftFibre

open CosetSearch OrbitSearch

/-! ### Lists of shifted residuals and counts -/

/-- `l − a u`, entry by entry. -/
def subMul (u : ℕ) : List ℕ → List ℕ → List ℕ
  | r :: rs, c :: cs => Nat.sub r (Nat.mul c u) :: subMul u rs cs
  | _, _ => []

/-- `l + a u`, entry by entry. -/
def addMul (u : ℕ) : List ℕ → List ℕ → List ℕ
  | r :: rs, c :: cs => (r + c * u) :: addMul u rs cs
  | _, _ => []

/-- `l − a`, entry by entry. -/
def subNat : List ℕ → List ℕ → List ℕ
  | r :: rs, c :: cs => Nat.sub r c :: subNat rs cs
  | _, _ => []

/-- `l + a`, entry by entry. -/
def addNat : List ℕ → List ℕ → List ℕ
  | r :: rs, c :: cs => (r + c) :: addNat rs cs
  | _, _ => []

/-- The cut for the shifted value `u` on a class with incidence row `a`: in every fibre
`a u ≤ r` and `r − a u ≤ 2C (cnt − a)`. -/
def fibOK (C u : ℕ) : List ℕ → List ℕ → List ℕ → Bool
  | r :: rs, c :: cs, a :: as => Nat.ble (Nat.mul a u) r &&
      Nat.ble (Nat.sub r (Nat.mul a u)) (Nat.mul (Nat.mul 2 C) (Nat.sub c a)) && fibOK C u rs cs as
  | _, _, _ => true

/-- Every shifted residual is at most `2C` times its count. -/
def Fits (C : ℕ) : List ℕ → List ℕ → Prop
  | r :: rs, c :: cs => r ≤ 2 * C * c ∧ Fits C rs cs
  | _, _ => True

theorem subMul_addMul (u : ℕ) : ∀ (l a : List ℕ), l.length = a.length →
    subMul u (addMul u l a) a = l
  | [], [], _ => rfl
  | r :: rs, c :: cs, h => by
    simp only [addMul, subMul, Nat.sub_eq, Nat.mul_eq, Nat.add_sub_cancel,
      subMul_addMul u rs cs (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem subNat_addNat : ∀ (l a : List ℕ), l.length = a.length → subNat (addNat l a) a = l
  | [], [], _ => rfl
  | r :: rs, c :: cs, h => by
    simp only [addNat, subNat, Nat.sub_eq, Nat.add_sub_cancel,
      subNat_addNat rs cs (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem length_addMul (u : ℕ) : ∀ (l a : List ℕ), l.length = a.length →
    (addMul u l a).length = l.length
  | [], [], _ => rfl
  | _ :: rs, _ :: cs, h => by
    simp only [addMul, List.length_cons, length_addMul u rs cs (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem length_addNat : ∀ (l a : List ℕ), l.length = a.length → (addNat l a).length = l.length
  | [], [], _ => rfl
  | _ :: rs, _ :: cs, h => by
    simp only [addNat, List.length_cons, length_addNat rs cs (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- Adding a class with a value `u ≤ 2C` to fitting residuals passes the cut. -/
theorem fibOK_addMul {C u : ℕ} (hu : u ≤ 2 * C) : ∀ (l m a : List ℕ),
    l.length = m.length → m.length = a.length → Fits C l m →
    fibOK C u (addMul u l a) (addNat m a) a = true
  | [], [], [], _, _, _ => rfl
  | r :: rs, c :: cs, d :: ds, h1, h2, h => by
    simp only [addMul, addNat, fibOK, Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.sub_eq]
    refine ⟨⟨Nat.le_add_left _ _, ?_⟩,
      fibOK_addMul hu rs cs ds (by simpa using h1) (by simpa using h2) h.2⟩
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
    exact h.1
  | [], [], _ :: _, _, h2, _ => by simp at h2
  | [], _ :: _, _, h1, _, _ => by simp at h1
  | _ :: _, [], _, h1, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, h2, _ => by simp at h2

/-- Adding a class with a value `u ≤ 2C` keeps the residuals fitting. -/
theorem Fits_addMul {C u : ℕ} (hu : u ≤ 2 * C) : ∀ (l m a : List ℕ), Fits C l m →
    Fits C (addMul u l a) (addNat m a)
  | r :: rs, c :: cs, d :: ds, h => by
    refine ⟨?_, Fits_addMul hu rs cs ds h.2⟩
    have := Nat.mul_le_mul_left d hu
    have h1 := h.1
    nlinarith
  | [], _, a, _ => by cases a <;> simp [addMul, Fits]
  | _ :: _, [], a, _ => by cases a <;> simp [addMul, addNat, Fits]
  | _ :: _, _ :: _, [], _ => by simp [addMul, addNat, Fits]

/-! ### The remaining classes' contribution -/

/-- `base + Σ inc·shift(τ root)` over the classes `cls` with incidence rows `incs`. -/
def contrib (τ : ℕ → ℤ) (C : ℕ) (base : List ℕ) : List (ℕ × ℕ) → List (List ℕ) → List ℕ
  | (r, _) :: cls, a :: incs => addMul (shiftVal C (τ r)) (contrib τ C base cls incs) a
  | _, _ => base

/-- `base + Σ inc` over the classes. -/
def cntSum (base : List ℕ) : List (ℕ × ℕ) → List (List ℕ) → List ℕ
  | _ :: cls, a :: incs => addNat (cntSum base cls incs) a
  | _, _ => base

theorem length_contrib (τ : ℕ → ℤ) (C : ℕ) (base : List ℕ) (N : ℕ) (hb : base.length = N) :
    ∀ (cls : List (ℕ × ℕ)) (incs : List (List ℕ)), (∀ a ∈ incs, a.length = N) →
      (contrib τ C base cls incs).length = N
  | (r, _) :: cls, a :: incs, h => by
    have ih := length_contrib τ C base N hb cls incs fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [contrib]
    rw [length_addMul _ _ _ (by rw [ih, h a List.mem_cons_self]), ih]
  | [], _, _ => hb
  | _ :: _, [], _ => hb

theorem length_cntSum (base : List ℕ) (N : ℕ) (hb : base.length = N) :
    ∀ (cls : List (ℕ × ℕ)) (incs : List (List ℕ)), (∀ a ∈ incs, a.length = N) →
      (cntSum base cls incs).length = N
  | _ :: cls, a :: incs, h => by
    have ih := length_cntSum base N hb cls incs fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [cntSum]
    rw [length_addNat _ _ (by rw [ih, h a List.mem_cons_self]), ih]
  | [], _, _ => hb
  | _ :: _, [], _ => hb

theorem Fits_replicate (C N : ℕ) : Fits C (List.replicate N 0) (List.replicate N 0) := by
  induction N with
  | zero => trivial
  | succ N ih => exact ⟨Nat.zero_le _, ih⟩

/-- The contribution of classes with values in `[−C, C]` fits the counts. -/
theorem Fits_contrib {C : ℕ} (τ : ℕ → ℤ) (N : ℕ) :
    ∀ (cls : List (ℕ × ℕ)) (incs : List (List ℕ)), (∀ cz ∈ cls, |τ cz.1| ≤ C) →
      Fits C (contrib τ C (List.replicate N 0) cls incs) (cntSum (List.replicate N 0) cls incs)
  | (r, z) :: cls, a :: incs, hc => by
    simp only [contrib, cntSum]
    exact Fits_addMul (shiftVal_le (hc (r, z) List.mem_cons_self)) _ _ _
      (Fits_contrib τ N cls incs fun cz hcz => hc cz (List.mem_cons_of_mem _ hcz))
  | [], _, _ => Fits_replicate C N
  | _ :: _, [], _ => Fits_replicate C N

/-! ### The search -/

/-- `valSearch` with shifted fibre residuals `res` and counts `cnt`: the classes `cls` (root,
size) come with their incidence rows `incs`; a value is cut when `keepN` or `fibOK` fails. -/
def fibSearch (Ws : List (List (List ℕ))) (C QN k ST : ℕ) (T : ℤ) :
    List (ℕ × ℕ) → List (List ℕ) → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _, _, pre, su, sq, ab, mm =>
    !CosetSearch.leafOK QN k ST su sq ab mm || leafKilledN Ws T C pre.reverse
  | (_, z) :: cls, a :: incs, res, cnt, rem, pre, su, sq, ab, mm =>
    allNat (fun u => !keepN C QN ST z rem su sq u || !fibOK C u res cnt a ||
        fibSearch Ws C QN k ST T cls incs (subMul u res a) (subNat cnt a)
          (Nat.sub rem z) (u :: pre) (Nat.add su (Nat.mul z u))
          (Nat.add sq (Nat.mul z (Nat.mul (ndist C u) (ndist C u))))
          (Nat.add ab (Nat.mul z (ndist C u))) (Nat.add mm (Nat.mul z (mmN C u))))
      (spanN C ST z rem su).1 (spanN C ST z rem su).2
  | _ :: _, [], _, _, _, _, _, _, _, _ => false

theorem fibSearch_cons (Ws : List (List (List ℕ))) (C QN k ST : ℕ) (T : ℤ) (r z : ℕ)
    (cls : List (ℕ × ℕ)) (a : List ℕ) (incs : List (List ℕ)) (res cnt : List ℕ)
    (rem : ℕ) (pre : List ℕ) (su sq ab mm : ℕ) :
    fibSearch Ws C QN k ST T ((r, z) :: cls) (a :: incs) res cnt rem pre su sq ab mm =
      allNat (fun u => !keepN C QN ST z rem su sq u || !fibOK C u res cnt a ||
          fibSearch Ws C QN k ST T cls incs (subMul u res a) (subNat cnt a)
            (rem - z) (u :: pre) (su + z * u) (sq + z * (ndist C u * ndist C u))
            (ab + z * ndist C u) (mm + z * mmN C u))
        (spanN C ST z rem su).1 (spanN C ST z rem su).2 := rfl

/-- `fibSearch` is sound: a choice `τ` on the classes that meets the demands, with the shifted
residuals its remaining contribution, is killed at some shift. -/
theorem fibSearch_sound {Ws : List (List (List ℕ))} {C QN k ST : ℕ} {T : ℤ} (τ : ℕ → ℤ) {N : ℕ} :
    ∀ (cls : List (ℕ × ℕ)) (incs : List (List ℕ)) (res cnt : List ℕ) (rem : ℕ)
      (pre : List ℕ) (su sq ab mm : ℕ),
      fibSearch Ws C QN k ST T cls incs res cnt rem pre su sq ab mm = true →
      incs.length = cls.length → (∀ a ∈ incs, a.length = N) →
      res = contrib τ C (List.replicate N 0) cls incs →
      cnt = cntSum (List.replicate N 0) cls incs →
      rem = wsumN (fun _ => 1) cls → (∀ cz ∈ cls, |τ cz.1| ≤ C) →
      su + wsumN (fun r => shiftVal C (τ r)) cls = ST →
      sq + wsumN (fun r => (τ r).natAbs * (τ r).natAbs) cls = QN →
      ab + wsumN (fun r => (τ r).natAbs) cls ≤ k →
      (k - (ab + wsumN (fun r => (τ r).natAbs) cls)) % 2 = 0 →
      k ≤ mm + wsumN (fun r => mmN C (shiftVal C (τ r))) cls →
      leafKilled Ws T (unshift C (pre.reverse ++ cls.map fun cz => shiftVal C (τ cz.1))) = true
  | [], _, _, _, _, pre, su, sq, ab, mm, h, _, _, _, _, _, _, hs, hq, ha, hp, hm => by
    simp only [wsumN, add_zero] at hs hq ha hp hm
    have hl : CosetSearch.leafOK QN k ST su sq ab mm = true := by
      simp only [CosetSearch.leafOK, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]
      exact ⟨⟨⟨⟨hs, hq⟩, ha⟩, hm⟩, hp⟩
    simp only [fibSearch, hl, Bool.not_true, Bool.false_or] at h
    simpa using leafKilled_of_leafKilledN h
  | (r, z) :: cls, a :: incs, res, cnt, rem, pre, su, sq, ab, mm, h, hlen, hN, hres, hcnt, hr,
      hc, hs, hq, ha, hp, hm => by
    simp only [List.mem_cons, forall_eq_or_imp] at hc
    simp only [wsumN, mul_one] at hr hs hq ha hp hm
    have hlen' : incs.length = cls.length := by simpa using hlen
    have hN' : ∀ b ∈ incs, b.length = N := fun b hb => hN b (List.mem_cons_of_mem _ hb)
    have haN : a.length = N := hN a List.mem_cons_self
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
    -- the residuals along `τ`
    have hlc := length_contrib τ C (List.replicate N 0) N (by simp) cls incs hN'
    have hlcn := length_cntSum (List.replicate N 0) N (by simp) cls incs hN'
    have hres' : subMul (shiftVal C (τ r)) res a = contrib τ C (List.replicate N 0) cls incs := by
      rw [hres]
      exact subMul_addMul _ _ _ (by rw [hlc, haN])
    have hcnt' : subNat cnt a = cntSum (List.replicate N 0) cls incs := by
      rw [hcnt]
      exact subNat_addNat _ _ (by rw [hlcn, haN])
    have hfib : fibOK C (shiftVal C (τ r)) res cnt a = true := by
      rw [hres, hcnt]
      exact fibOK_addMul hu2 _ _ _ (by rw [hlc, hlcn]) (by rw [hlcn, haN])
        (Fits_contrib τ N cls incs hc.2)
    simp only [fibSearch_cons, allNat_iff] at h
    have hx := h _ hspan.1 hspan.2
    simp only [hkeep, hfib, Bool.not_true, Bool.false_or] at hx
    have ih := fibSearch_sound τ cls incs _ _ _ _ _ _ _ _ hx hlen' hN' hres' hcnt' hR hc.2
      (by omega) (by rw [hnd]; omega) (by rw [hnd]; omega) (by rw [hnd]; omega) (by omega)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.map_cons]
      using ih
  | _ :: _, [], _, _, _, _, _, _, _, _, _, hlen, _, _, _, _, _, _, _, _, _, _ => by
    simp at hlen

/-! ### Fibre sums on the numbers -/

theorem getD_addMul (u : ℕ) : ∀ (l a : List ℕ) (j : ℕ), l.length = a.length →
    (addMul u l a).getD j 0 = l.getD j 0 + a.getD j 0 * u
  | [], [], _, _ => by simp [addMul]
  | _ :: _, _ :: _, 0, _ => by simp [addMul]
  | _ :: rs, _ :: cs, j + 1, h => by
    simp only [addMul, List.getD_cons_succ]
    exact getD_addMul u rs cs j (by simpa using h)
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

theorem getD_addNat : ∀ (l a : List ℕ) (j : ℕ), l.length = a.length →
    (addNat l a).getD j 0 = l.getD j 0 + a.getD j 0
  | [], [], _, _ => by simp [addNat]
  | _ :: _, _ :: _, 0, _ => by simp [addNat]
  | _ :: rs, _ :: cs, j + 1, h => by
    simp only [addNat, List.getD_cons_succ]
    exact getD_addNat rs cs j (by simpa using h)
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

/-- An entry of the contribution: the incidence-weighted sum of the shifted values. -/
theorem getD_contrib (τ : ℕ → ℤ) (C N : ℕ) :
    ∀ (cls : List (ℕ × ℕ)) (incs : List (List ℕ)), incs.length = cls.length →
      (∀ a ∈ incs, a.length = N) → ∀ j,
      (contrib τ C (List.replicate N 0) cls incs).getD j 0 =
        ((cls.zip incs).map fun p => p.2.getD j 0 * shiftVal C (τ p.1.1)).sum
  | [], [], _, _, j => by simp [contrib]
  | (r, z) :: cls, a :: incs, hl, hN, j => by
    have hN' : ∀ b ∈ incs, b.length = N := fun b hb => hN b (List.mem_cons_of_mem _ hb)
    simp only [contrib, List.zip_cons_cons, List.map_cons, List.sum_cons]
    rw [getD_addMul _ _ _ _ (by rw [length_contrib τ C _ N (by simp) cls incs hN',
      hN a List.mem_cons_self]), getD_contrib τ C N cls incs (by simpa using hl) hN' j, add_comm]
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl

/-- An entry of the counts: the incidence sum. -/
theorem getD_cntSum (N : ℕ) :
    ∀ (cls : List (ℕ × ℕ)) (incs : List (List ℕ)), incs.length = cls.length →
      (∀ a ∈ incs, a.length = N) → ∀ j,
      (cntSum (List.replicate N 0) cls incs).getD j 0 =
        ((cls.zip incs).map fun p => p.2.getD j 0).sum
  | [], [], _, _, j => by simp [cntSum]
  | (r, z) :: cls, a :: incs, hl, hN, j => by
    have hN' : ∀ b ∈ incs, b.length = N := fun b hb => hN b (List.mem_cons_of_mem _ hb)
    simp only [cntSum, List.zip_cons_cons, List.map_cons, List.sum_cons]
    rw [getD_addNat _ _ _ (by rw [length_cntSum _ N (by simp) cls incs hN',
      hN a List.mem_cons_self]), getD_cntSum N cls incs (by simpa using hl) hN' j, add_comm]
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl

/-- The shifted targets `t + C c`, in ℕ. -/
def shiftTgt (C : ℕ) : List ℤ → List ℕ → List ℕ
  | t :: ts, c :: cs => (t + (C : ℤ) * c).toNat :: shiftTgt C ts cs
  | _, _ => []

theorem length_shiftTgt (C : ℕ) : ∀ (ts : List ℤ) (cs : List ℕ), ts.length = cs.length →
    (shiftTgt C ts cs).length = ts.length
  | [], [], _ => rfl
  | _ :: ts, _ :: cs, h => by
    simp only [shiftTgt, List.length_cons, length_shiftTgt C ts cs (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem getD_shiftTgt (C : ℕ) : ∀ (ts : List ℤ) (cs : List ℕ) (j : ℕ), ts.length = cs.length →
    ((shiftTgt C ts cs).getD j 0 : ℕ) = (ts.getD j 0 + (C : ℤ) * cs.getD j 0).toNat
  | [], [], _, _ => by simp [shiftTgt]
  | _ :: _, _ :: _, 0, _ => by simp [shiftTgt]
  | _ :: ts, _ :: cs, j + 1, h => by
    simp only [shiftTgt, List.getD_cons_succ]
    exact getD_shiftTgt C ts cs j (by simpa using h)
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

/-- With checked labels, a fibre's sum is the classes' incidence-weighted sum. -/
theorem sum_fibre_range {v : ℕ} {lab dist q : ℕ → ℕ} {f : ℕ → ℤ}
    (hlab : ∀ y < v, lab y < v ∧ dist (lab y) = 0 ∧ f y = f (lab y)) (j : ℕ) :
    ∑ y ∈ Finset.range v, (if q y = j then f y else 0) =
      ((classes v lab dist).map fun cz =>
        (countTo (fun y => lab y == cz.1 && q y == j) v : ℤ) * f cz.1).sum := by
  have hroot : ∀ y ∈ Finset.range v, lab y ∈ (roots v dist).toFinset := fun y hy => by
    have h := hlab y (Finset.mem_range.1 hy)
    simp only [List.mem_toFinset, roots, List.mem_filter, List.mem_range, beq_iff_eq]
    exact ⟨h.1, h.2.1⟩
  have hnodup : (roots v dist).Nodup := List.nodup_range.filter _
  calc ∑ y ∈ Finset.range v, (if q y = j then f y else 0)
      = ∑ y ∈ Finset.range v, (if q y = j then f (lab y) else 0) :=
        Finset.sum_congr rfl fun y hy => by rw [(hlab y (Finset.mem_range.1 hy)).2.2]
    _ = ∑ r ∈ (roots v dist).toFinset, ∑ y ∈ Finset.range v with lab y = r,
          (if q y = j then f (lab y) else 0) :=
        (Finset.sum_fiberwise_of_maps_to hroot _).symm
    _ = ∑ r ∈ (roots v dist).toFinset,
          (countTo (fun y => lab y == r && q y == j) v : ℤ) * f r := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2],
          Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          Finset.filter_filter, countTo_eq]
        congr 2
    _ = ((classes v lab dist).map fun cz =>
          (countTo (fun y => lab y == cz.1 && q y == j) v : ℤ) * f cz.1).sum := by
        rw [List.sum_toFinset _ hnodup, classes, List.map_map]
        rfl

/-- The incidence rows of `t`'s classes (in `sortedCls` order) over the fibres `q y < N`. -/
def incRows (v N : ℕ) (add : ℕ → ℕ → ℕ) (q : ℕ → ℕ) (t : ℕ) : List (List ℕ) :=
  (sortedCls v add t).map fun cz =>
    (List.range N).map fun j => countTo (fun y => cycLab v add t y == cz.1 && q y == j) v

/-- The coset search on `0, …, v − 1` with fibres `q y < N` and fibre targets `tgt`. -/
def fibCheck (v N : ℕ) (add : ℕ → ℕ → ℕ) (q : ℕ → ℕ) (c k : ℕ) (lam : ℤ) (t : ℕ) (s : ℤ)
    (tgt : List ℤ) : Bool :=
  cycLabelsOK v add t && Nat.beq tgt.length N &&
    fibSearch (shiftWs v add t) c (k + lam * (c - 1)).toNat k (s + c * v).toNat (lam * c)
      (sortedCls v add t) (incRows v N add q t)
      (shiftTgt c tgt (cntSum (List.replicate N 0) (sortedCls v add t) (incRows v N add q t)))
      (cntSum (List.replicate N 0) (sortedCls v add t) (incRows v N add q t))
      (wsumN (fun _ => 1) (sortedCls v add t)) [] 0 0 0 0

theorem sum_zip_map_self {α β M : Type} [AddCommMonoid M] (F : α × β → M) (g : α → β) :
    ∀ cls : List α, ((cls.zip (cls.map g)).map F).sum = (cls.map fun cz => F (cz, g cz)).sum
  | [] => rfl
  | a :: cls => by
    simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, sum_zip_map_self F g cls]

/-- The shifted values' weighted sum, cast to ℤ: `Σ g (x + C) = Σ g x + C Σ g`. -/
theorem sum_shift_cast {C : ℕ} (f : ℕ → ℤ) (g : ℕ × ℕ → ℕ) :
    ∀ L : List (ℕ × ℕ), (∀ cz ∈ L, |f cz.1| ≤ C) →
      (((L.map fun cz => g cz * shiftVal C (f cz.1)).sum : ℕ) : ℤ) =
        (L.map fun cz => (g cz : ℤ) * f cz.1).sum + (C : ℤ) * ((L.map g).sum : ℕ)
  | [], _ => by simp
  | cz :: L, h => by
    have ih := sum_shift_cast f g L fun c hc => h c (List.mem_cons_of_mem _ hc)
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, ih,
      natCast_shiftVal (h cz List.mem_cons_self)]
    ring

/-- `fibCheck` is `true` only if no `f` on `0, …, v − 1` fixed by `t` meets the demands of
`cosetCheck` and has fibre sums `tgt` (`Σ_{q y = j} f y = tgt j` for `j < N`). -/
theorem fibCheck_sound {v N : ℕ} {add : ℕ → ℕ → ℕ} {q : ℕ → ℕ} {c k : ℕ} {lam : ℤ} {t : ℕ}
    {s : ℤ} {tgt : List ℤ} (h : fibCheck v N add q c k lam t s tgt = true) (f : ℕ → ℤ)
    (hb : ∀ y < v, |f y| ≤ c)
    (hinv : ∀ y < v, f (mulIdx add y t t) = f y) (hs : ∑ y ∈ Finset.range v, f y = s)
    (hq : ∑ y ∈ Finset.range v, f y * f y = k + lam * ((c : ℤ) - 1))
    (ha : ∑ y ∈ Finset.range v, |f y| ≤ k)
    (hp : ((k : ℤ) - ∑ y ∈ Finset.range v, |f y|) % 2 = 0)
    (hm : (k : ℤ) ≤ ∑ y ∈ Finset.range v, maxMarked c (f y))
    (hadd : ∀ y g, y < v → g < v → add y g < v)
    (hcorr : ∀ g, 0 < g → g < v → ∑ y ∈ Finset.range v, f y * f (add y g) = lam * c)
    (hfib : ∀ j < N, ∑ y ∈ Finset.range v, (if q y = j then f y else 0) = tgt.getD j 0) :
    False := by
  simp only [fibCheck, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨hl, hlen⟩, hv⟩ := h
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
  -- the sums over the classes, in ℕ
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
  -- the targets are the classes' contribution
  have hrows : ∀ a ∈ incRows v N add q t, a.length = N := by
    intro a ha
    simp only [incRows, List.mem_map] at ha
    obtain ⟨cz, _, rfl⟩ := ha
    simp
  have hilen : (incRows v N add q t).length = (sortedCls v add t).length := by simp [incRows]
  have hclen : (cntSum (List.replicate N 0) (sortedCls v add t) (incRows v N add q t)).length = N :=
    length_cntSum _ N (by simp) _ _ hrows
  have hres : shiftTgt c tgt (cntSum (List.replicate N 0) (sortedCls v add t)
      (incRows v N add q t)) = contrib f c (List.replicate N 0) (sortedCls v add t)
      (incRows v N add q t) := by
    apply List.ext_getElem (by rw [length_shiftTgt _ _ _ (by rw [hlen, hclen]), hlen,
      length_contrib f c _ N (by simp) _ _ hrows])
    intro j h1 h2
    have hjN : j < N := by rw [length_shiftTgt _ _ _ (by rw [hlen, hclen]), hlen] at h1; exact h1
    have hrow (cz : ℕ × ℕ) : ((List.range N).map fun j' =>
        countTo (fun y => cycLab v add t y == cz.1 && q y == j') v).getD j 0 =
        countTo (fun y => cycLab v add t y == cz.1 && q y == j) v := by
      rw [List.getD_eq_getElem _ 0 (by simpa using hjN), List.getElem_map, List.getElem_range]
    rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2,
      getD_shiftTgt c _ _ j (by rw [hlen, hclen]), getD_contrib f c N _ _ hilen hrows j,
      getD_cntSum N _ _ hilen hrows j, ← hfib j hjN, sum_fibre_range (q := q) hlab j]
    simp only [incRows]
    rw [sum_zip_map_self, sum_zip_map_self, ((hperm.map _).sum_eq).symm]
    simp only [hrow]
    rw [← sum_shift_cast f (fun cz => countTo (fun y => cycLab v add t y == cz.1 && q y == j) v)
      _ hb', Int.toNat_natCast]
  have hk := fibSearch_sound f _ _ _ _ _ [] 0 0 0 0 hv hilen hrows hres rfl rfl hb'
    (by rw [zero_add, hsu]) (by rw [zero_add, hsq]) (by rw [zero_add]; exact_mod_cast ha)
    (by rw [zero_add]; omega) (by rw [zero_add]; exact_mod_cast hmm)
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

/-! ### Splitting one search over several declarations -/

/-- A node of `fibSearch`: its arguments after `Ws C QN k ST T`. -/
structure FNode where
  /-- The classes left. -/
  cls : List (ℕ × ℕ)
  /-- Their incidence rows. -/
  incs : List (List ℕ)
  /-- The shifted fibre residuals. -/
  res : List ℕ
  /-- The fibres' counts left. -/
  cnt : List ℕ
  /-- The classes' total size. -/
  rem : ℕ
  /-- The shifted values chosen, reversed. -/
  pre : List ℕ
  /-- Weighted `Σ u`. -/
  su : ℕ
  /-- Weighted `Σ x²`. -/
  sq : ℕ
  /-- Weighted `Σ |x|`. -/
  ab : ℕ
  /-- Weighted `Σ maxMarked C x`. -/
  mm : ℕ

/-- `fibSearch` from the node `n`. -/
def FNode.run (Ws : List (List (List ℕ))) (C QN k ST : ℕ) (T : ℤ) (n : FNode) : Bool :=
  fibSearch Ws C QN k ST T n.cls n.incs n.res n.cnt n.rem n.pre n.su n.sq n.ab n.mm

/-- The nodes `d` levels below `fibSearch`'s node that it does not cut, in the order it visits
them; a node with classes but no incidence rows (where `fibSearch` fails) is kept. -/
def fibFrontier (C QN ST : ℕ) : ℕ → List (ℕ × ℕ) → List (List ℕ) → List ℕ → List ℕ → ℕ →
    List ℕ → ℕ → ℕ → ℕ → ℕ → List FNode
  | 0, cls, incs, res, cnt, rem, pre, su, sq, ab, mm =>
    [⟨cls, incs, res, cnt, rem, pre, su, sq, ab, mm⟩]
  | _ + 1, [], incs, res, cnt, rem, pre, su, sq, ab, mm =>
    [⟨[], incs, res, cnt, rem, pre, su, sq, ab, mm⟩]
  | _ + 1, c :: cls, [], res, cnt, rem, pre, su, sq, ab, mm =>
    [⟨c :: cls, [], res, cnt, rem, pre, su, sq, ab, mm⟩]
  | d + 1, (_, z) :: cls, a :: incs, res, cnt, rem, pre, su, sq, ab, mm =>
    flatNat (fun u => if keepN C QN ST z rem su sq u && fibOK C u res cnt a then
        fibFrontier C QN ST d cls incs (subMul u res a) (subNat cnt a) (rem - z)
          (u :: pre) (su + z * u) (sq + z * (ndist C u * ndist C u)) (ab + z * ndist C u)
          (mm + z * mmN C u)
      else [])
      (spanN C ST z rem su).1 (spanN C ST z rem su).2

/-- `fibSearch` holds at a node when it holds at every node of its frontier. -/
theorem fibSearch_of_frontier {Ws : List (List (List ℕ))} {C QN k ST : ℕ} {T : ℤ} :
    ∀ (d : ℕ) (cls : List (ℕ × ℕ)) (incs : List (List ℕ)) (res cnt : List ℕ)
      (rem : ℕ) (pre : List ℕ) (su sq ab mm : ℕ),
      (∀ n ∈ fibFrontier C QN ST d cls incs res cnt rem pre su sq ab mm,
        n.run Ws C QN k ST T = true) →
      fibSearch Ws C QN k ST T cls incs res cnt rem pre su sq ab mm = true
  | 0, _, _, _, _, _, _, _, _, _, _, h => h _ List.mem_cons_self
  | _ + 1, [], _, _, _, _, _, _, _, _, _, h => h _ List.mem_cons_self
  | _ + 1, _ :: _, [], _, _, _, _, _, _, _, _, h => h _ List.mem_cons_self
  | d + 1, (r, z) :: cls, a :: incs, res, cnt, rem, pre, su, sq, ab, mm, h => by
    simp only [fibSearch_cons, allNat_iff]
    intro u h1 h2
    cases hk : keepN C QN ST z rem su sq u
    · rfl
    · cases hf : fibOK C u res cnt a
      · simp
      · simp only [Bool.not_true, Bool.false_or]
        refine fibSearch_of_frontier d cls incs _ _ _ _ _ _ _ _ fun n hn => h n ?_
        simp only [fibFrontier, mem_flatNat]
        exact ⟨u, h1, h2, by simpa only [hk, hf, Bool.and_self, ↓reduceIte] using hn⟩

/-- The nodes `a, …, b − 1` of `P` pass `run`. -/
def sliceAll (P : List FNode) (run : FNode → Bool) (a b : ℕ) : Bool :=
  ((P.drop a).take (b - a)).all run

/-- Slices from `a` up to a last cut past the end cover every node from `a` on. -/
theorem all_of_sliceAll {P : List FNode} {run : FNode → Bool} :
    ∀ (cuts : List ℕ) (a : ℕ), SlicesPass (sliceAll P run) (a :: cuts) →
      P.length ≤ lastCut a cuts → ∀ n ∈ P.drop a, run n = true
  | [], a, _, hl, n, hn => by
    simp only [lastCut] at hl
    rw [List.drop_eq_nil_of_le hl] at hn
    simp at hn
  | b :: cuts, a, h, hl, n, hn => by
    have h' : sliceAll P run a b = true ∧ SlicesPass (sliceAll P run) (b :: cuts) := h
    rw [← List.take_append_drop (b - a) (P.drop a), List.mem_append, List.drop_drop] at hn
    rcases hn with hn | hn
    · exact List.all_eq_true.1 h'.1 n hn
    · exact all_of_sliceAll cuts b h'.2 hl n (List.drop_subset_drop_left P (by omega) hn)

/-- `fibCheck`'s nodes `d` levels down. -/
def fibNodes (v N : ℕ) (add : ℕ → ℕ → ℕ) (q : ℕ → ℕ) (c k : ℕ) (lam : ℤ) (t : ℕ) (s : ℤ)
    (tgt : List ℤ) (d : ℕ) : List FNode :=
  fibFrontier c (k + lam * (c - 1)).toNat (s + c * v).toNat d (sortedCls v add t)
    (incRows v N add q t)
    (shiftTgt c tgt (cntSum (List.replicate N 0) (sortedCls v add t) (incRows v N add q t)))
    (cntSum (List.replicate N 0) (sortedCls v add t) (incRows v N add q t))
    (wsumN (fun _ => 1) (sortedCls v add t)) [] 0 0 0 0

/-- `fibCheck`'s search from a node. -/
def fibRun (v : ℕ) (add : ℕ → ℕ → ℕ) (c k : ℕ) (lam : ℤ) (t : ℕ) (s : ℤ) (n : FNode) : Bool :=
  n.run (shiftWs v add t) c (k + lam * (c - 1)).toNat k (s + c * v).toNat (lam * c)

theorem fibCheck_of_nodes {v N : ℕ} {add : ℕ → ℕ → ℕ} {q : ℕ → ℕ} {c k : ℕ} {lam : ℤ} {t : ℕ}
    {s : ℤ} {tgt : List ℤ} {d : ℕ} (hl : cycLabelsOK v add t = true) (hlen : tgt.length = N)
    (h : ∀ n ∈ fibNodes v N add q c k lam t s tgt d, fibRun v add c k lam t s n = true) :
    fibCheck v N add q c k lam t s tgt = true := by
  rw [fibCheck, hl, Bool.true_and, hlen, Nat.beq_refl, Bool.true_and]
  exact fibSearch_of_frontier d _ _ _ _ _ _ _ _ _ _ h

end LiftFibre

end SignedDifferenceSets
