module

public import SignedDifferenceSets.SliceOrbits

/-!
# Rule T6 split into slabs of the largest class's value

`wCheckG`'s search branches first on the value `u ≤ 2c` of the largest class (`wBody`). A row
too large for one kernel check is split into slabs `[a, a + len)` of `u` (`wSlab`), each checked
in its own declaration and joined by `wSlab_append`; `rSearch_of_slab` turns the slabs covering
`[0, 2m]` into `rSearch`.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace SliceT

open CosetSearch OrbitSearch SliceW

/-- `wCheckG`'s search below the value `u` of the largest class (the whole search if there is
no class). -/
def wBody (ok : ℕ → ℕ → Bool) (p v : ℕ) (add : ℕ → ℕ → ℕ) (c k : ℕ) (lam : ℤ) (t : ℕ) (s : ℤ)
    (u : ℕ) : Bool :=
  if (sortedCls v add t).isEmpty then
    xSearch (wKilledG ok p c k ((sortedCls v add t).map Prod.snd)) (shiftWs v add t) c
      (k + lam * (c - 1)).toNat k (s + c * v).toNat (lam * c)
      (sortedCls v add t) (wsumN (fun _ => 1) (sortedCls v add t)) [] 0 0 0 0
  else
    !keepN c (k + lam * (c - 1)).toNat (s + c * v).toNat
        ((sortedCls v add t).headD (0, 0)).2 (wsumN (fun _ => 1) (sortedCls v add t)) 0 0 u ||
      xSearch (wKilledG ok p c k ((sortedCls v add t).map Prod.snd)) (shiftWs v add t) c
        (k + lam * (c - 1)).toNat k (s + c * v).toNat (lam * c) (sortedCls v add t).tail
        (wsumN (fun _ => 1) (sortedCls v add t) - ((sortedCls v add t).headD (0, 0)).2) (u :: [])
        (0 + ((sortedCls v add t).headD (0, 0)).2 * u)
        (0 + ((sortedCls v add t).headD (0, 0)).2 * (ndist c u * ndist c u))
        (0 + ((sortedCls v add t).headD (0, 0)).2 * ndist c u)
        (0 + ((sortedCls v add t).headD (0, 0)).2 * mmN c u)

/-- `wBody` holds for every `u ∈ [a, a + len)`. -/
def wSlab (ok : ℕ → ℕ → Bool) (p v : ℕ) (add : ℕ → ℕ → ℕ) (c k : ℕ) (lam : ℤ) (t : ℕ) (s : ℤ)
    (a len : ℕ) : Bool :=
  allNat (wBody ok p v add c k lam t s) a len

/-- `wBody` for every `u ≤ 2c` gives `wCheckG`. -/
theorem wCheckG_of_body {ok : ℕ → ℕ → Bool} {p v : ℕ} {add : ℕ → ℕ → ℕ} {c k : ℕ} {lam : ℤ}
    {t : ℕ} {s : ℤ} (hl : cycLabelsOK v add t = true)
    (h : ∀ u, u ≤ 2 * c → wBody ok p v add c k lam t s u = true) :
    wCheckG ok p v add c k lam t s = true := by
  rw [wCheckG, hl, Bool.true_and]
  unfold wBody at h
  generalize wKilledG ok p c k ((sortedCls v add t).map Prod.snd) = X at h ⊢
  generalize wsumN (fun _ => 1) (sortedCls v add t) = rem at h ⊢
  generalize sortedCls v add t = cls at h ⊢
  rcases cls with _ | ⟨⟨r, z⟩, cls⟩
  · simpa using h 0 (Nat.zero_le _)
  · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
      List.tail_cons] at h
    rw [xSearch_cons, allNat_iff]
    intro u hu1 hu2
    refine h u ?_
    rw [spanN] at hu1 hu2
    split_ifs at hu1 hu2 with hz
    · omega
    · simp only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq] at hu1 hu2
      have hmin := min_le_left (2 * c) (((s + c * v).toNat - 0) / z)
      omega

/-- Two adjacent slabs make one. -/
theorem wSlab_append {ok : ℕ → ℕ → Bool} {p v : ℕ} {add : ℕ → ℕ → ℕ} {c k : ℕ} {lam : ℤ}
    {t : ℕ} {s : ℤ} {a l₁ l₂ : ℕ} (h₁ : wSlab ok p v add c k lam t s a l₁ = true)
    (h₂ : wSlab ok p v add c k lam t s (a + l₁) l₂ = true) :
    wSlab ok p v add c k lam t s a (l₁ + l₂) = true := by
  rw [wSlab, allNat_iff] at h₁ h₂ ⊢
  intro u hu1 hu2
  by_cases hu : u < a + l₁
  · exact h₁ u hu1 hu
  · exact h₂ u (by omega) (by omega)

theorem onGrp_and {ds : List ℕ} {f g : ℕ → (ℕ → ℕ → ℕ) → Bool} (hf : onGrp ds f = true)
    (hg : onGrp ds g = true) : onGrp ds (fun v add => f v add && g v add) = true := by
  unfold onGrp at hf hg ⊢
  split_ifs at hf hg ⊢ with hds
  exact Bool.and_eq_true_iff.2 ⟨hf, hg⟩

theorem onGrp_mono {ds : List ℕ} {f g : ℕ → (ℕ → ℕ → ℕ) → Bool}
    (h : ∀ v add, f v add = true → g v add = true) (hf : onGrp ds f = true) :
    onGrp ds g = true := by
  unfold onGrp at hf ⊢
  split_ifs at hf ⊢ with hds
  exact h _ _ hf

/-- Two adjacent slabs on `ZMod p` make one. -/
theorem onGrp_wSlab_append {ok : ℕ → ℕ → Bool} {p c k : ℕ} {lam : ℤ} {t : ℕ} {s : ℤ}
    {a l₁ l₂ : ℕ} (h₁ : onGrp [p] (fun v add => wSlab ok p v add c k lam t s a l₁) = true)
    (h₂ : onGrp [p] (fun v add => wSlab ok p v add c k lam t s (a + l₁) l₂) = true) :
    onGrp [p] (fun v add => wSlab ok p v add c k lam t s a (l₁ + l₂)) = true :=
  onGrp_mono (fun _ _ h => by
    rw [Bool.and_eq_true] at h
    exact wSlab_append h.1 h.2) (onGrp_and h₁ h₂)

end SliceT

open CosetSearch OrbitSearch SliceW SliceT

/-- `rSearch` from its group check, the labels on `ZMod p` and slabs covering `[0, 2m]`. -/
theorem rSearch_of_slab {ms : List ℕ} {p m k : ℕ} {lam : ℤ} {t : ℕ} {s : ℤ} {u : ℕ}
    (hG : onGrp ms (fun v add => v == p * m && cycLabelsOK v add u) = true)
    (hl : onGrp [p] (fun v add => cycLabelsOK v add t) = true)
    (hs : onGrp [p] (fun v add => wSlab (okT (rMask ms u m) (m + 1) p m
      (((k : ℤ) - lam).toNat / p)) p v add m k lam t s 0 (2 * m + 1)) = true) :
    rSearch ms p m k lam t s u = true := by
  rw [rSearch, hG, Bool.true_and]
  refine onGrp_mono (fun v add h => ?_) (onGrp_and hl hs)
  rw [Bool.and_eq_true] at h
  refine wCheckG_of_body h.1 fun u hu => ?_
  have := h.2
  rw [wSlab, allNat_iff] at this
  exact this u (Nat.zero_le _) (by omega)

end SignedDifferenceSets
