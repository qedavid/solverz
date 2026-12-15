module

public import SignedDifferenceSets.ContractionCheck
public import SignedDifferenceSets.FibreResidue

/-!
# Fibre sums mod the cycle length, searched (G2 angle 3, N7451)

When `varCheck` is not enough, search the fibre sums `A` on `H`: `resGo` is `VectorSearch.go`
with every value in `[−c, c]` restricted to `resOK f` (`≡ −1, 0, 1 mod f`, S2), coordinates in a
search order `ord` where a flagged coordinate is `t` times the one before and repeats its value
(`A (t h) = A h` when `D` is fixed by `t`, `contract_nsmul`); no translate normalisation, so it
runs for `s` and `−s`. `false_of_resSearch_fixed` joins S2 (`dvd_contract_sub`, multiplier `t'`)
and C3 (`Demands`).
-/

@[expose] public section

namespace SignedDifferenceSets.FibreResidue

open FixedFibre

/-- Entry `i` of the vector in `H`'s order is entry `pos i` of `v`. -/
def unperm (n : ℕ) (pos : List ℕ) (v : List ℤ) : List ℤ :=
  (List.range n).map fun i => v.getD (pos.getD i 0) 0

/-- `VectorSearch.go` over the values `resOK f` allows in `[−c, c]`, coordinates in a search
order: a coordinate flagged in `ts` repeats the previous one; the leaf is put back in `H`'s order
by `unperm`. -/
def resGo (n : ℕ) (add : ℕ → ℕ → ℕ) (c Q t k s : ℤ) (f : ℕ) (pos : List ℕ) :
    List Bool → List ℤ → ℤ → ℤ → ℤ → Bool
  | [], pre, sum, sq, abs =>
    !(sum == s && sq == Q && decide (abs ≤ k) && (k - abs) % 2 == 0 &&
      shiftsOK n add t (unperm n pos pre.reverse))
  | tie :: ts, pre, sum, sq, abs =>
    cut c Q s (ts.length + 1) sum sq ||
      if tie then
        decide (Q - sq < pre.headD 0 * pre.headD 0) ||
          resGo n add c Q t k s f pos ts (pre.headD 0 :: pre) (sum + pre.headD 0)
            (sq + pre.headD 0 * pre.headD 0) (abs + |pre.headD 0|)
      else
        allRange (fun x => !resOK f x || decide (Q - sq < x * x) ||
          resGo n add c Q t k s f pos ts (x :: pre) (sum + x) (sq + x * x) (abs + |x|))
          (-c) (2 * c + 1).toNat

/-- Each flagged entry of `w` repeats the one before (`prev` before the first). -/
def TieOK : List Bool → ℤ → List ℤ → Prop
  | b :: ts, prev, x :: w => (b = true → x = prev) ∧ TieOK ts x w
  | _, _, _ => True

theorem tieOK_of : ∀ (w : List ℤ) (ts : List Bool) (prev : ℤ),
    (∀ j < w.length, ts.getD j false = true → w.getD j 0 = (prev :: w).getD j 0) →
    TieOK ts prev w
  | [], ts, _, _ => by cases ts <;> trivial
  | x :: w, [], _, _ => trivial
  | x :: w, b :: ts, prev, h => by
    refine ⟨fun hb => by simpa using h 0 (by simp) (by simpa using hb), ?_⟩
    exact tieOK_of w ts x fun j hj htj => by
      simpa using h (j + 1) (by simpa using hj) (by simpa using htj)

theorem resGo_sound {n : ℕ} {add : ℕ → ℕ → ℕ} {c Q t k s : ℤ} {f : ℕ} {pos : List ℕ} :
    ∀ (ts : List Bool) (w pre : List ℤ) (sum sq abs : ℤ), w.length = ts.length →
      resGo n add c Q t k s f pos ts pre sum sq abs = true → TieOK ts (pre.headD 0) w →
      (∀ y ∈ w, resOK f y = true) → (∀ y ∈ w, |y| ≤ c) →
      sum + w.sum = s → sq + sqSum w = Q → abs + absSum w ≤ k →
      (k - (abs + absSum w)) % 2 = 0 →
      shiftsOK n add t (unperm n pos (pre.reverse ++ w)) = true → False
  | [], [], pre, sum, sq, abs, _, h, _, _, _, hs, hq, ha, hp, hw => by
    simp only [List.sum_nil, add_zero, sqSum, absSum, List.map_nil, List.append_nil] at *
    simp [resGo, hs, hq, ha, hp, hw] at h
  | [], _ :: _, _, _, _, _, hl, _, _, _, _, _, _, _, _, _ => by simp at hl
  | _ :: _, [], _, _, _, _, hl, _, _, _, _, _, _, _, _, _ => by simp at hl
  | b :: ts, x :: w, pre, sum, sq, abs, hl, h, htie, hr, hc, hs, hq, ha, hp, hw => by
    have hcut := cut_false (x :: w) hc hs hq
    simp only [List.length_cons, add_left_inj] at hl
    rw [List.length_cons, hl] at hcut
    simp only [resGo, hcut, Bool.false_or] at h
    obtain ⟨hb, htie'⟩ := htie
    simp only [List.mem_cons, forall_eq_or_imp] at hr hc
    simp only [sqSum, absSum, List.map_cons, List.sum_cons] at hs hq ha hp
    have hsq : ¬ Q - sq < x * x := by have := sqSum_nonneg w; simp only [sqSum] at this; linarith
    have hx : resGo n add c Q t k s f pos ts (x :: pre) (sum + x) (sq + x * x) (abs + |x|) =
        true := by
      cases b with
      | true =>
        have hxe := hb rfl
        subst hxe
        simpa only [↓reduceIte, hsq, decide_false, Bool.false_or] using h
      | false =>
        have := allRange_abs (by simpa only [Bool.false_eq_true, ↓reduceIte] using h) hc.1
        simpa only [hr.1, Bool.not_true, hsq, decide_false, Bool.false_or] using this
    exact resGo_sound ts w (x :: pre) (sum + x) (sq + x * x) (abs + |x|) hl hx htie' hr.2 hc.2
      (by linarith) (by simp only [sqSum]; linarith) (by simp only [absSum]; linarith)
      (by simp only [absSum]; rw [show abs + |x| + absSum w = abs + (|x| + absSum w) by ring]
          exact hp)
      (by simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hw)

/-- `m • i` on indices, by repeated `add`. -/
def mulIdx (add : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, i => add i (mulIdx add m i)

/-- The search order `ord`, its inverse `pos` and the flags `ts` (each flagged entry is `t`
times the one before) fit `n` and `add`. -/
def OrderOK (n : ℕ) (add : ℕ → ℕ → ℕ) (t : ℕ) (ord pos : List ℕ) (ts : List Bool) : Bool :=
  ord.length == n && ts.length == n && ord.isPerm (List.range n) &&
    (List.range n).all (fun i => decide (pos.getD i 0 < n) && ord.getD (pos.getD i 0) 0 == i) &&
    (List.range n).all (fun j => !ts.getD j false ||
      (decide (0 < j) && ord.getD j 0 == mulIdx add t (ord.getD (j - 1) 0)))

/-- The full search from the empty prefix. -/
def resSearch (n : ℕ) (add : ℕ → ℕ → ℕ) (c Q t k s : ℤ) (f : ℕ) (pos : List ℕ)
    (ts : List Bool) : Bool :=
  resGo n add c Q t k s f pos ts [] 0 0 0

/-- Splitting `resGo` at a free coordinate: every allowed value lies in `xs`, and each subtree
is decided on its own. -/
theorem resGo_free_of {n : ℕ} {add : ℕ → ℕ → ℕ} {c Q t k s : ℤ} {f : ℕ} {pos : List ℕ}
    {ts : List Bool} {pre : List ℤ} {sum sq abs : ℤ} (xs : List ℤ)
    (hxs : allRange (fun x => !resOK f x || xs.contains x) (-c) (2 * c + 1).toNat = true)
    (h : ∀ x ∈ xs,
      resGo n add c Q t k s f pos ts (x :: pre) (sum + x) (sq + x * x) (abs + |x|) = true) :
    resGo n add c Q t k s f pos (false :: ts) pre sum sq abs = true := by
  simp only [resGo, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
  right
  rw [allRange_iff] at hxs ⊢
  intro x h1 h2
  have hx := hxs x h1 h2
  cases hr : resOK f x
  · simp
  · rw [hr, Bool.not_true, Bool.false_or, List.contains_iff_mem] at hx
    simp only [Bool.not_true, Bool.false_or, h x hx, Bool.or_true]

/-- Splitting `resGo` at a flagged coordinate: it repeats the previous value `x`. -/
theorem resGo_tie_of {n : ℕ} {add : ℕ → ℕ → ℕ} {c Q t k s : ℤ} {f : ℕ} {pos : List ℕ}
    {ts : List Bool} {x : ℤ} {pre : List ℤ} {sum sq abs : ℤ}
    (h : resGo n add c Q t k s f pos ts (x :: x :: pre) (sum + x) (sq + x * x) (abs + |x|) =
      true) :
    resGo n add c Q t k s f pos (true :: ts) (x :: pre) sum sq abs = true := by
  simp only [resGo, ↓reduceIte, List.headD_cons, h, Bool.or_true]

theorem sum_map_range (F : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map F).sum = ∑ i ∈ Finset.range n, F i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

section Vec

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] [Indexed H]
  {c k : ℕ} {lam : ℤ} {b : H → ℤ}

omit [Fintype H] [DecidableEq H] in
theorem equiv_mulIdx (m : ℕ) (h : H) :
    (Indexed.equiv (m • h) : ℕ) = mulIdx (Indexed.addIdx H) m (Indexed.equiv h) := by
  induction m with
  | zero => simp [mulIdx, Indexed.equiv_zero]
  | succ m ih => rw [succ_nsmul', Indexed.equiv_add, ih, mulIdx]

omit [DecidableEq H] in
/-- A vector meeting the demands, fixed by `t`, with every value `resOK f` and `Σ b = s`
contradicts `resSearch`. -/
theorem false_of_resSearch {s : ℤ} {f t : ℕ} {ord pos : List ℕ} {ts : List Bool}
    (ho : OrderOK (Indexed.size H) (Indexed.addIdx H) t ord pos ts = true)
    (hn : resSearch (Indexed.size H) (Indexed.addIdx H) c (k + lam * ((c : ℤ) - 1)) (lam * c) k
      s f pos ts = true)
    (hb : Demands c k lam b) (hfix : ∀ h, b (t • h) = b h) (hr : ∀ h, resOK f (b h) = true)
    (hs : ∑ h, b h = s) : False := by
  classical
  set n := Indexed.size H
  set e : H ≃ Fin n := Indexed.equiv
  simp only [OrderOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at ho
  obtain ⟨⟨⟨⟨hol, htl⟩, hperm⟩, hpos⟩, hties⟩ := ho
  have hperm' := List.isPerm_iff.1 hperm
  set B : ℕ → ℤ := fun i => if hi : i < n then b (e.symm ⟨i, hi⟩) else 0 with hB
  have hBe (h : H) : B (e h) = b h := by simp [hB, (e h).isLt]
  have hmemB : ∀ i ∈ ord, ∃ h, B i = b h := by
    intro i hi
    have hi' : i < n := List.mem_range.1 (hperm'.subset hi)
    exact ⟨e.symm ⟨i, hi'⟩, by simp [hB, hi']⟩
  set v := ord.map B with hv
  have hsum (g : ℤ → ℤ) : (v.map g).sum = ∑ h, g (b h) := by
    rw [hv, List.map_map, (hperm'.map _).sum_eq, sum_map_range, ← sum_equiv (G := H)]
    exact Finset.sum_congr rfl fun h _ => congrArg g (hBe h)
  have hmem : ∀ y ∈ v, ∃ h, b h = y := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    obtain ⟨h, hh⟩ := hmemB i hi
    exact ⟨h, hh.symm⟩
  have hvl : v.length = n := by rw [hv, List.length_map, hol]
  have hvget (j : ℕ) (hj : j < n) : v.getD j 0 = B (ord.getD j 0) := by
    rw [hv, List.getD_eq_getElem _ _ (by rw [List.length_map, hol]; exact hj),
      List.getElem_map, List.getD_eq_getElem _ _ (by rw [hol]; exact hj)]
  have htie : TieOK ts 0 v := by
    refine tieOK_of v ts 0 fun j hj htj => ?_
    rw [hvl] at hj
    obtain ⟨hj0, hoj⟩ := (hties j hj).resolve_left (by rw [htj]; decide)
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [List.getD_cons_succ, hvget _ hj, hvget _ (by omega), hoj, Nat.add_sub_cancel]
    have hi' : ord.getD j' 0 < n := by
      refine List.mem_range.1 (hperm'.subset ?_)
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    set h := e.symm ⟨ord.getD j' 0, hi'⟩
    have he : (e h : ℕ) = ord.getD j' 0 := by simp [h]
    rw [← he, ← equiv_mulIdx, hBe, hBe, hfix]
  have hun : unperm n pos v = List.ofFn fun i : Fin n => b (e.symm i) := by
    refine List.ext_getElem (by simp [unperm]) fun i h1 h2 => ?_
    have hi : i < n := by simpa [unperm] using h1
    obtain ⟨hp, hop⟩ := hpos i hi
    simp only [unperm, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [hvget _ hp, hop]
    simp [hB, hi]
  refine resGo_sound ts v [] 0 0 0 (by rw [hvl, htl]) hn htie
    (fun y hy => ?_) (fun y hy => ?_) ?_ ?_ ?_ ?_ ?_
  · obtain ⟨h, rfl⟩ := hmem y hy
    exact hr h
  · obtain ⟨h, rfl⟩ := hmem y hy
    exact hb.bound h
  · rw [zero_add, ← hs]
    simpa using hsum id
  · rw [zero_add, ← hb.sq]
    exact hsum fun y => y * y
  · rw [zero_add]
    simp only [absSum]
    rw [hsum fun y => |y|]
    exact hb.abs
  · rw [zero_add]
    simp only [absSum]
    rw [hsum fun y => |y|]
    exact hb.parity
  · rw [List.reverse_nil, List.nil_append, hun, shiftsOK, allTo_iff]
    intro g hg
    rcases Nat.eq_zero_or_pos g with rfl | hg0
    · simp
    set gH := e.symm ⟨g, hg⟩
    have hgH : (e gH : ℕ) = g := by simp [gH]
    have hgH0 : gH ≠ 0 := by
      intro h0
      have := hgH
      rw [h0, Indexed.equiv_zero] at this
      omega
    simp only [Bool.or_eq_true, beq_iff_eq]
    right
    rw [← hb.corr gH hgH0, sumTo_eq, ← sum_equiv (G := H)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← hgH, ← Indexed.equiv_add, getD_ofFn _ (e u).isLt, getD_ofFn _ (e (u + gH)).isLt]
    simp

end Vec

section Group

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
  [DecidableEq H] [Indexed H] {q : ℕ} [NeZero q]

omit [Fintype H] [Indexed H] in
/-- A fibre sum of `D` fixed by `t` is constant on `h ↦ t h` when `u t` acts as `1` on `G`. -/
theorem contract_nsmul {D : G → SignType} {t u : ℕ} (hu : ∀ x : G, (u * t) • x = x)
    (hfix : ∀ x : G, D (t • x) = D x) {φ : G →+ H} (hφ : Function.Surjective φ) (h : H) :
    contract φ D (t • h) = contract φ D h := by
  classical
  have hinj : Function.Injective fun x : G => t • x := fun a b hab => by
    have := congrArg (fun y : G => u • y) hab
    simp only [smul_smul] at this
    rwa [hu, hu] at this
  symm
  refine Finset.sum_nbij (fun x => t • x) (fun x hx => ?_) (fun a _ b _ hab => hinj hab)
    (fun x hx => ?_) (fun x _ => by simp [hfix])
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [map_nsmul, hx]
  · refine ⟨u • x, ?_, ?_⟩
    · have hx' : φ x = t • h := by simpa using hx
      have : φ (u • x) = h := by
        obtain ⟨g, rfl⟩ := hφ h
        rw [map_nsmul, hx', smul_smul, ← map_nsmul, hu]
      simpa using this
    · simp only [smul_smul, mul_comm t u, hu]

omit [DecidableEq H] in
/-- No SDS fixed by `t` (giving the ties) and by `t'` (giving the residues mod `f`) whose fibre
sums `resSearch` rules out for `s` and `−s`. -/
theorem false_of_resSearch_fixed {k : ℕ} {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D)
    {t t' u : ℕ} (hu : ∀ x : G, (u * t) • x = x) (hfix : ∀ x : G, D (t • x) = D x)
    (hfix' : ∀ x : G, D (t' • x) = D x)
    {φ : G →+ H} (hφ : Function.Surjective φ) {ι : ZMod q →+ G} (hι : ∀ y, ι y = 0 → y = 0)
    (hφι : ∀ y, φ (ι y) = 0) (hcard : Fintype.card G = q * Fintype.card H)
    {a : ℕ} (haφ : ∀ x : G, φ (a • x) = φ x) (hat : ∀ x : G, t' • (a • x) = a • x)
    {T : Finset (ZMod q)} {f : ℕ} (hT : OrbitCert q (t' : ZMod q) T f) {s : ℤ}
    (hss : s * s = k + lam * ((Fintype.card G : ℤ) - 1)) {ord pos : List ℕ} {ts : List Bool}
    (ho : OrderOK (Indexed.size H) (Indexed.addIdx H) t ord pos ts = true)
    (hn : resSearch (Indexed.size H) (Indexed.addIdx H) q (k + lam * ((q : ℤ) - 1)) (lam * q) k
      s f pos ts = true)
    (hn' : resSearch (Indexed.size H) (Indexed.addIdx H) q (k + lam * ((q : ℤ) - 1)) (lam * q) k
      (-s) f pos ts = true) : False := by
  classical
  have hfib := card_fibre_q hφ hcard
  set A := contract φ D
  have hdem : Demands q k lam A :=
    { bound := fun h => by
        have := abs_contract_le φ D h
        rwa [hfib] at this
      sq := by rw [hD.contract_sq φ, hfib 0, Nat.cast_sub NeZero.one_le, Nat.cast_one]
      corr := fun g hg => by rw [hD.contract_autocorr φ g hg, hfib]
      abs := hD.sum_abs_contract_le φ
      parity := hD.sum_abs_contract_parity φ }
  have hr (h : H) : resOK f (A h) = true := by
    obtain ⟨u, hu⟩ := dvd_contract_sub hfix' hφ hι hφι hcard haφ hat hT h
    exact resOK_of_dvd (by rcases D u <;> simp) hu
  have hA (h : H) : A (t • h) = A h := contract_nsmul hu hfix hφ h
  have hSS : (∑ h, A h) * (∑ h, A h) = s * s := by
    rw [show ∑ h, A h = ∑ x, (D x : ℤ) from sum_fibre φ _, ← sq, hD.sum_sq, hss]
  rcases mul_self_eq_mul_self_iff.1 hSS with h1 | h1
  · exact false_of_resSearch ho hn hdem hA hr h1
  · exact false_of_resSearch ho hn' hdem hA hr h1

end Group

end SignedDifferenceSets.FibreResidue
