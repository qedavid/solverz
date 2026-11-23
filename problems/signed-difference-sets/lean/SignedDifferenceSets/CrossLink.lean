module

public import SignedDifferenceSets.FixedSubgroup
public import SignedDifferenceSets.LiftSearch
public import SignedDifferenceSets.FibreRules

/-!
# The cross-link on the fixed subgroup (the L2 round-2 Angle 1, R83)

`D` an SDS on `Grp ms` with `n = m²`, translated so that every multiplier `u ∈ us` fixes it (C9),
`t ∈ us`, `F = Fix(t)`. On a quotient `H = Grp ds` with every prime of `m` self-conjugate the
coset sums are rigid, `b + ε m [h]` (C54), `h` fixed by every `u ∈ us`; for `x ∈ F` the coset
through `x` is `⟨t⟩`-invariant, so its sum is `≡` its sum over `F` modulo `g` when `g` divides
every orbit size on the coset off `F` (`compl_eq_on`, checked per orbit label; `g = 0` is
equality). With C66's congruences on `F` (`FixedSub.compl_eq`) and the box of `G/F` (C3 on
`x ↦ t x − x`), the class values of `D|F` (constant on the `us`-classes of `F`) meet linear
tests and a leaf test; a search (`ldfs`) that finds no class values for either sign of the sum
and every rigid choice shows no SDS (`not_hasSDS_of_linkRow`).
-/

@[expose] public section

namespace SignedDifferenceSets

namespace CrossLink

open OrbitSearch IndexQ FixedSub LiftSearch

/-! ### The complement congruence on a set of orbits -/

/-- `complOk` for the orbits whose head satisfies `P` only. -/
def complOkOn (v : ℕ) (add : ℕ → ℕ → ℕ) (t m : ℕ) (P : ℕ → Bool) : Bool :=
  let sc := fun y => mulIdx add y t t
  let b := Nat.log2 v + 1
  match scan v b sc v 0 (0, 0, 0) with
  | (_, L, Ds) =>
    labelsOK v sc (field b L) (field b Ds) &&
      (roots v (field b Ds)).all fun c =>
        !P c || countTo (fun y => field b L y == c && sc y != y) v % m == 0

theorem compl_eq_on {v : ℕ} {add : ℕ → ℕ → ℕ} {t m : ℕ} {P : ℕ → Bool}
    (h : complOkOn v add t m P = true) (φ : ℕ → ℤ)
    (hinv : ∀ y < v, φ (mulIdx add y t t) = φ y) (hP : ∀ y < v, P y = false → φ y = 0) :
    ((∑ y ∈ Finset.range v, φ y : ℤ) : ZMod m) = ((((fixL v add t).map φ).sum : ℤ) : ZMod m) := by
  classical
  simp only [complOkOn] at h
  generalize scan _ _ _ _ _ _ = res at h
  obtain ⟨_, L, Ds⟩ := res
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hl, hc⟩ := h
  set b := Nat.log2 v + 1
  set lab := field b L
  set sc := fun y => mulIdx add y t t
  have hlab := labelsOK_spec hl hinv
  have hroot : ∀ y < v, lab y ∈ roots v (field b Ds) := fun y hy => by
    simp only [roots, List.mem_filter, List.mem_range, beq_iff_eq]
    exact ⟨(hlab y hy).1, (hlab y hy).2.1⟩
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun y => sc y = y)]
  have hfix : ∑ y ∈ (Finset.range v).filter (fun y => sc y = y), φ y =
      ((fixL v add t).map φ).sum := by
    rw [← List.sum_toFinset _ nodup_fixL]
    congr 1
    ext y
    simp [fixL, sc]
  have hmaps : Set.MapsTo lab ↑((Finset.range v).filter fun y => ¬ sc y = y)
      ↑(roots v (field b Ds)).toFinset := fun y hy => by
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hy
    exact List.mem_toFinset.2 (hroot y hy.1)
  rw [hfix, Int.cast_add, ← Finset.sum_fiberwise_of_maps_to hmaps, Int.cast_sum]
  conv_rhs => rw [← add_zero ((((fixL v add t).map φ).sum : ℤ) : ZMod m)]
  congr 1
  refine Finset.sum_eq_zero fun c hcr => ?_
  have hcnt : ∑ y ∈ (Finset.range v).filter (fun y => ¬ sc y = y) with lab y = c, φ y =
      (((Finset.range v).filter fun y => (lab y == c && sc y != y) = true).card : ℤ) * φ c := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.filter_filter]
    refine Finset.sum_congr ?_ fun y hy => ?_
    · ext y
      simp only [Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, beq_iff_eq,
        bne_iff_ne, ne_eq]
      tauto
    · simp only [Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, beq_iff_eq] at hy
      rw [(hlab y hy.1).2.2, hy.2.1]
  rw [hcnt, Int.cast_mul, Int.cast_natCast]
  have hcm := List.mem_toFinset.1 hcr
  have hcv : c < v := by
    simp only [roots, List.mem_filter, List.mem_range] at hcm
    exact hcm.1
  have h0 := hc c hcm
  cases hPc : P c
  · rw [hP c hcv hPc, Int.cast_zero, mul_zero]
  · simp only [hPc, Bool.not_true, Bool.false_or, beq_iff_eq] at h0
    rw [countTo_eq] at h0
    rw [(ZMod.natCast_eq_natCast_iff' _ 0 m).2 (by simpa using h0), Nat.cast_zero, zero_mul]

/-! ### The search over class values -/

/-- A linear test: `Σ κ · V[p] ≡ tgt (mod M)` over `(p, κ) ∈ coefs` (`M = 0`: equality). -/
structure LTest where
  coefs : List (ℕ × ℤ)
  tgt : ℤ
  M : ℕ
  deriving DecidableEq

/-- `Σ κ · V[p]`. -/
def lsum (coefs : List (ℕ × ℤ)) (V : List ℤ) : ℤ := (coefs.map fun pk => pk.2 * V.getD pk.1 0).sum

/-- The test holds on `V`. -/
def lpass (V : List ℤ) (t : LTest) : Bool := decide ((lsum t.coefs V - t.tgt) % t.M = 0)

/-- The level of a test: its last position. -/
def lvl (t : LTest) : ℕ := t.coefs.foldl (fun a pk => max a pk.1) 0

/-- The search: `true` when no values `0, ±1` pass every level's tests and the leaf. -/
def ldfs (leaf : List ℤ → Bool) : List ℤ → List (List LTest) → Bool
  | acc, [] => !(leaf acc)
  | acc, ts :: rest => [0, 1, -1].all fun o =>
      !(ts.all (lpass (acc ++ [o]))) || ldfs leaf (acc ++ [o]) rest

/-- The tests sorted by level. -/
def levelsOf (C : ℕ) (tests : List LTest) : List (List LTest) :=
  (List.range C).map fun p => tests.filter fun t => lvl t == p

theorem take_succ_eq {V : List ℤ} {n : ℕ} (h : n < V.length) :
    V.take (n + 1) = V.take n ++ [V.getD n 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h]
  rfl

theorem ldfs_sound {leaf : List ℤ → Bool} (V : List ℤ) :
    ∀ (lvs : List (List LTest)) (n : ℕ), ldfs leaf (V.take n) lvs = true →
      n + lvs.length = V.length →
      (∀ i < lvs.length, V.getD (n + i) 0 ∈ [(0 : ℤ), 1, -1] ∧
        ∀ t ∈ lvs.getD i [], lpass (V.take (n + i + 1)) t = true) →
      leaf V = true → False
  | [], n, h, hlen, _, hleaf => by
    simp only [List.length_nil, add_zero] at hlen
    rw [List.take_of_length_le (by omega)] at h
    simp [ldfs, hleaf] at h
  | ts :: rest, n, h, hlen, hv, hleaf => by
    have hn : n < V.length := by simp at hlen; omega
    have h0 := hv 0 (by simp)
    simp only [List.getD_cons_zero, add_zero] at h0
    simp only [ldfs, List.all_eq_true] at h
    have h1 := h _ h0.1
    rw [← take_succ_eq hn, List.all_eq_true.2 h0.2] at h1
    simp only [Bool.not_true, Bool.false_or] at h1
    refine ldfs_sound V rest (n + 1) h1 (by simp at hlen; omega) (fun i hi => ?_) hleaf
    have := hv (i + 1) (by simp; omega)
    simp only [List.getD_cons_succ] at this
    rw [show n + 1 + i = n + (i + 1) by omega]
    exact this

theorem lsum_take {coefs : List (ℕ × ℤ)} {V : List ℤ} {n : ℕ}
    (h : ∀ pk ∈ coefs, pk.1 < n) : lsum coefs (V.take n) = lsum coefs V := by
  unfold lsum
  congr 1
  refine List.map_congr_left fun pk hpk => ?_
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (h pk hpk)]

theorem le_lvl_aux : ∀ (l : List (ℕ × ℤ)) (a : ℕ),
    a ≤ l.foldl (fun a pk => max a pk.1) a ∧ ∀ pk ∈ l, pk.1 ≤ l.foldl (fun a pk => max a pk.1) a
  | [], a => by simp
  | pk :: l, a => by
    obtain ⟨h1, h2⟩ := le_lvl_aux l (max a pk.1)
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1, h2⟩

theorem le_lvl {t : LTest} {pk : ℕ × ℤ} (h : pk ∈ t.coefs) : pk.1 ≤ lvl t :=
  (le_lvl_aux t.coefs 0).2 pk h

/-- If every test holds on `V` (values `0, ±1`, length `C`) and the leaf too, the search is not
empty. -/
theorem ldfs_false {leaf : List ℤ → Bool} {C : ℕ} {tests : List LTest} {V : List ℤ}
    (h : ldfs leaf [] (levelsOf C tests) = true) (hlen : V.length = C)
    (hval : ∀ v ∈ V, v = 0 ∨ v = 1 ∨ v = -1) (htests : ∀ t ∈ tests, lpass V t = true)
    (hleaf : leaf V = true) : False := by
  refine ldfs_sound V (levelsOf C tests) 0 (by simpa using h) (by simp [levelsOf, hlen])
    (fun i hi => ?_) hleaf
  have hiC : i < C := by simpa [levelsOf] using hi
  have hlv : (levelsOf C tests).getD i [] = tests.filter fun t => lvl t == i := by
    rw [List.getD_eq_getElem _ _ hi]
    simp [levelsOf]
  rw [hlv, zero_add]
  refine ⟨?_, fun t ht => ?_⟩
  · have hm : V.getD i 0 ∈ V := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact hval _ hm
  · obtain ⟨ht, hl⟩ := List.mem_filter.1 ht
    have hl' : lvl t = i := by simpa using hl
    have := htests t ht
    simp only [lpass] at this ⊢
    rw [lsum_take fun pk hpk => by have := le_lvl hpk; omega]
    exact this

/-! ### The row's numbers -/

/-- The position of the class holding `x`. -/
def pos (cls : List (List ℕ)) (x : ℕ) : ℕ := cls.findIdx fun cl => cl.contains x

/-- The quotient labels of `F`. -/
def flab (ms ds : List ℕ) (F : List ℕ) : List ℕ := (F.map (qIdx ms ds)).dedup

/-- The coefficients of the coset through label `z`: per class, its members over `z`. -/
def zcoefs (ms ds : List ℕ) (cls : List (List ℕ)) (z : ℕ) : List (ℕ × ℤ) :=
  (List.range cls.length).filterMap fun i =>
    let c := ((cls.getD i []).filter fun y => qIdx ms ds y == z).length
    if c = 0 then none else some (i, (c : ℤ))

/-- The sizes of the classes. -/
def scoefs (cls : List (List ℕ)) : List (ℕ × ℤ) :=
  (List.range cls.length).map fun i => (i, ((cls.getD i []).length : ℤ))

/-- A quotient: its factors `ds`, the modulus on its cosets through `F`, the self-conjugacy
exponents `(p, i)`. -/
structure Quo where
  ds : List ℕ
  g : ℕ
  pe : List (ℕ × ℕ)
  deriving DecidableEq

/-- The points of `Grp ds` fixed by every `u ∈ us`. -/
def fixH (ds us : List ℕ) : List ℕ :=
  if h : ∀ d ∈ ds, 0 < d then
    (List.range (@Indexed.size (Grp ds) _ (Grp.indexed ds h))).filter fun z =>
      us.all fun u => mulIdx (@Indexed.addIdx (Grp ds) _ (Grp.indexed ds h)) z u u == z
  else []

/-- The rigid images `b + ε m [h]` with `|H| b + ε m = s`, `|b|, |b + ε m| ≤ c`, `h ∈ fixH`. -/
def rigidOpts (ms ds us : List ℕ) (m : ℕ) (s : ℤ) : List (ℤ × ℤ × ℕ) :=
  let N : ℤ := ds.prod
  let c : ℤ := (ms.prod / ds.prod : ℕ)
  [(1 : ℤ), -1].flatMap fun ε =>
    if (s - ε * m) % N = 0 ∧ |(s - ε * m) / N| ≤ c ∧ |(s - ε * m) / N + ε * m| ≤ c then
      (fixH ds us).map fun h => ((s - ε * m) / N, ε, h)
    else []

/-- All choices, one per list. -/
def prodL {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | l :: ls => l.flatMap fun a => (prodL ls).map fun r => a :: r

/-- The linear tests of one quotient and rigid choice. -/
def quoTests (ms : List ℕ) (F : List ℕ) (cls : List (List ℕ)) (m : ℕ) (Q : Quo)
    (o : ℤ × ℤ × ℕ) : List LTest :=
  (flab ms Q.ds F).map fun z =>
    ⟨zcoefs ms Q.ds cls z, o.1 + if z = o.2.2 then o.2.1 * m else 0, Q.g⟩

/-- The tests for the sign sum `s` and the rigid choices `os`. -/
def allTests (ms : List ℕ) (F : List ℕ) (cls : List (List ℕ)) (m gG : ℕ) (s : ℤ)
    (quos : List Quo) (os : List (ℤ × ℤ × ℕ)) : List LTest :=
  ⟨scoefs cls, s, gG⟩ :: ((quos.zip os).flatMap fun qo => quoTests ms F cls m qo.1 qo.2)

/-- The leaf: weight and the tested autocorrelations `≡ k`, `λ (mod g)`, and the box of `G/F`. -/
def leafOK (add : ℕ → ℕ → ℕ) (F : List ℕ) (cls : List (List ℕ)) (k : ℕ) (lam : ℤ) (gG : ℕ)
    (s : ℤ) (n qq : ℕ) (shifts : List ℕ) (V : List ℤ) : Bool :=
  let σ := lsum (scoefs cls) V
  decide (((scoefs cls).map fun pk => pk.2 * (V.getD pk.1 0) ^ 2).sum % gG = (k : ℤ) % gG) &&
    shifts.all (fun g => decide (((F.map fun x =>
      V.getD (pos cls x) 0 * V.getD (pos cls (add x g)) 0).sum - lam) % gG = 0)) &&
    decide (((qq : ℤ) - 1) * σ ^ 2 + (s - σ) ^ 2 ≤ ((qq : ℤ) - 1) * (n + lam * F.length))

/-- Every check on the numbers of `Grp ms`. -/
def linkCheck (ms : List ℕ) (v : ℕ) (add : ℕ → ℕ → ℕ) (k : ℕ) (lam : ℤ) (t m s0 gG qq : ℕ)
    (us : List ℕ) (cls : List (List ℕ)) (quos : List Quo) (shifts : List ℕ) : Bool :=
  let F := fixL v add t
  complOk v add t gG && cls.all (classOk add us) && cls.flatten.isPerm F &&
    quos.all (fun Q => complOkOn v add t Q.g fun y => (flab ms Q.ds F).contains (qIdx ms Q.ds y)) &&
    shifts.all (fun g => F.contains g && g != 0) && decide (F.length * qq = v) &&
    [(1 : ℤ), -1].all fun σ =>
      (prodL (quos.map fun Q => rigidOpts ms Q.ds us m (σ * s0))).all fun os =>
        ldfs (leafOK add F cls k lam gG (σ * s0) (m * m) qq shifts) []
          (levelsOf cls.length (allTests ms F cls m gG (σ * s0) quos os))

/-! ### List bookkeeping -/

theorem sum_ite_filter (P : ℕ → Bool) (g : ℕ → ℤ) : ∀ l : List ℕ,
    (l.map fun y => if P y then g y else 0).sum = ((l.filter P).map g).sum
  | [] => rfl
  | y :: l => by
    by_cases h : P y <;> simp [h, sum_ite_filter P g l]

theorem lsum_filterMap (c : ℕ → ℕ) (V : List ℤ) : ∀ l : List ℕ,
    ((l.filterMap fun i => if c i = 0 then none else some (i, (c i : ℤ))).map
      fun pk => pk.2 * V.getD pk.1 0).sum = (l.map fun i => (c i : ℤ) * V.getD i 0).sum
  | [] => rfl
  | i :: l => by
    by_cases hc : c i = 0
    · simp only [List.filterMap_cons, hc, ite_true, List.map_cons, List.sum_cons]
      rw [lsum_filterMap c V l]
      simp
    · simp only [List.filterMap_cons, hc, ite_false, List.map_cons, List.sum_cons]
      rw [lsum_filterMap c V l]

theorem map_range_getD {β : Type*} (L : List (List ℕ)) (g : List ℕ → β) :
    (List.range L.length).map (fun i => g (L.getD i [])) = L.map g := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using h1)]

theorem sum_const_on {l : List ℕ} {f : ℕ → ℤ} {e : ℤ} (h : ∀ x ∈ l, f x = e) :
    (l.map f).sum = l.length * e := by
  rw [List.map_congr_left h, List.map_const', List.sum_replicate, nsmul_eq_mul]

/-- The class decomposition: with `f` constant on each class and `V` the class values, a
weighted sum over the classes is a sum over `F`. -/
theorem sum_classes {cls : List (List ℕ)} {F : List ℕ} {f : ℕ → ℤ}
    (hperm : cls.flatten.Perm F) (hc : ∀ cl ∈ cls, ∀ x ∈ cl, f x = f (cl.headD 0))
    (P : ℕ → Bool) :
    ((List.range cls.length).map fun i =>
      (((cls.getD i []).filter P).length : ℤ) * (cls.map fun cl => f (cl.headD 0)).getD i 0).sum =
      ((F.filter P).map f).sum := by
  have e1 : ((List.range cls.length).map fun i =>
      (((cls.getD i []).filter P).length : ℤ) * (cls.map fun cl => f (cl.headD 0)).getD i 0) =
      cls.map fun cl => (((cl.filter P).map f).sum) := by
    rw [← map_range_getD cls (fun cl => (((cl.filter P).map f).sum))]
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.1 hi
    have hcl : cls.getD i [] ∈ cls := by
      rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem _
    have hVi : (cls.map fun cl => f (cl.headD 0)).getD i 0 = f ((cls.getD i []).headD 0) := by
      rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map,
        List.getD_eq_getElem _ _ hi']
    rw [hVi, sum_const_on fun x hx => hc _ hcl x (List.mem_filter.1 hx).1]
  rw [e1, ← (hperm.filter P).map f |>.sum_eq, List.filter_flatten, List.map_flatten,
    List.sum_flatten, List.map_map, List.map_map]
  rfl

theorem pos_spec {cls : List (List ℕ)} {x : ℕ} (hx : x ∈ cls.flatten) :
    pos cls x < cls.length ∧ x ∈ cls.getD (pos cls x) [] := by
  obtain ⟨cl, hcl, hxcl⟩ := List.mem_flatten.1 hx
  have hex : ∃ cl ∈ cls, (fun cl => cl.contains x) cl = true := ⟨cl, hcl, by simpa using hxcl⟩
  have hlt := List.findIdx_lt_length_of_exists hex
  refine ⟨hlt, ?_⟩
  have := List.findIdx_getElem (w := hlt)
  unfold pos
  rw [List.getD_eq_getElem _ _ hlt]
  simpa using this

theorem cast_emod {M : ℕ} {A B : ℤ} (h : (A : ZMod M) = (B : ZMod M)) : (A - B) % M = 0 :=
  Int.emod_eq_zero_of_dvd (by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub B A M).1 h.symm
    exact this)

/-! ### The box of `G/F` -/

section Box

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `x ↦ t x − x`. -/
def tsub (t : ℕ) : G →+ G where
  toFun x := t • x - x
  map_zero' := by simp
  map_add' x y := by rw [smul_add]; abel

/-- C3 on `G/F` with Cauchy–Schwarz on the cosets other than `F`. -/
theorem box_le {k : ℕ} {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D) (t qq : ℕ)
    (hqq : (Finset.univ.filter fun x : G => t • x = x).card * qq = Fintype.card G) :
    ((qq : ℤ) - 1) * (∑ x ∈ Finset.univ.filter (fun x : G => t • x = x), (D x : ℤ)) ^ 2 +
        (∑ x, (D x : ℤ) - ∑ x ∈ Finset.univ.filter (fun x : G => t • x = x), (D x : ℤ)) ^ 2 ≤
      ((qq : ℤ) - 1) * (((k : ℤ) - lam) +
        lam * (Finset.univ.filter fun x : G => t • x = x).card) := by
  classical
  set ψ : G →+ G := tsub t
  set Fs := Finset.univ.filter fun x : G => t • x = x
  have hfib0 : fibre ψ 0 = Fs := by
    ext x; simp [fibre, ψ, tsub, Fs, sub_eq_zero]
  set Y := contract ψ D
  have hY0 : Y 0 = ∑ x ∈ Fs, (D x : ℤ) := by
    simp only [Y, contract]; rw [← hfib0]; rfl
  have hsum : ∑ h, Y h = ∑ x, (D x : ℤ) := sum_fibre ψ _
  have hF1 : 1 ≤ Fs.card := Finset.card_pos.2 ⟨0, by simp [Fs]⟩
  have hsq : ∑ h, Y h * Y h = k + lam * ((Fs.card : ℤ) - 1) := by
    rw [hD.contract_sq ψ, hfib0, Nat.cast_sub hF1, Nat.cast_one]
  set R := Finset.univ.image ψ
  -- every fibre over the image has `|F|` points
  have hfib : ∀ h ∈ R, (Finset.univ.filter fun x => ψ x = h).card = Fs.card := by
    intro h hh
    obtain ⟨x0, -, rfl⟩ := Finset.mem_image.1 hh
    refine Finset.card_bij (fun x _ => x - x0) (fun x hx => ?_) (fun a _ b _ hab => by
      simpa using hab) (fun y hy => ⟨y + x0, ?_, by simp⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Fs, Finset.mem_filter, Finset.mem_univ, true_and]
      have : ψ (x - x0) = 0 := by rw [map_sub, hx, sub_self]
      simpa [ψ, tsub, sub_eq_zero] using this
    · simp only [Fs, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_add]
      have : ψ y = 0 := by simp [ψ, tsub, hy]
      rw [this, zero_add]
  have hR : R.card = qq := by
    have hc := Finset.card_eq_sum_card_image ψ Finset.univ
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ, ← hqq] at hc
    exact Nat.eq_of_mul_eq_mul_right hF1 (hc.symm.trans (Nat.mul_comm _ _))
  have hsupp : ∀ h, h ∉ R → Y h = 0 := by
    intro h hh
    simp only [Y, contract]
    refine Finset.sum_eq_zero fun x hx => absurd ?_ hh
    simp only [Finset.mem_filter] at hx
    exact Finset.mem_image.2 ⟨x, Finset.mem_univ _, hx.2⟩
  have h0R : (0 : G) ∈ R := Finset.mem_image.2 ⟨0, Finset.mem_univ _, map_zero ψ⟩
  set S := R.erase 0
  have hS : S.card = qq - 1 := by rw [Finset.card_erase_of_mem h0R, hR]
  have hsplit (w : G → ℤ) (hw : ∀ h, h ∉ R → w h = 0) : ∑ h, w h = w 0 + ∑ h ∈ S, w h := by
    rw [← Finset.sum_subset (Finset.subset_univ R) fun h _ hh => hw h hh,
      ← Finset.add_sum_erase R w h0R]
  have h1 := hsplit Y hsupp
  have h2 := hsplit (fun h => Y h * Y h) fun h hh => by simp [hsupp h hh]
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := Y)
  rw [hS] at hcs
  have hq1 : 1 ≤ qq := by
    rcases Nat.eq_zero_or_pos qq with h | h
    · rw [h, mul_zero] at hqq; exact absurd hqq.symm Fintype.card_ne_zero
    · exact h
  have hcast : ((qq - 1 : ℕ) : ℤ) = (qq : ℤ) - 1 := by push_cast [Nat.cast_sub hq1]; ring
  rw [hcast] at hcs
  have hSsq : ∑ h ∈ S, Y h ^ 2 = ∑ h ∈ S, Y h * Y h := by simp only [sq]
  rw [hSsq] at hcs
  rw [← hY0, ← hsum]
  have hA : ∑ h, Y h - Y 0 = ∑ h ∈ S, Y h := by linarith
  have hB : ∑ h ∈ S, Y h * Y h = k + lam * ((Fs.card : ℤ) - 1) - Y 0 * Y 0 := by
    linarith
  rw [hA]
  rw [hB] at hcs
  nlinarith [hcs]

end Box

/-! ### Soundness on a row -/

/-- A row: positive factors, C9 for `us ∋ t`, `n = m²`, C1 with `s₀`, each quotient's
self-conjugacy for every prime of `m`, and the checks. For `decide +kernel`. -/
def LinkRow (ms : List ℕ) (k : ℕ) (lam : ℤ) (t m s0 gG qq : ℕ) (us : List ℕ)
    (cls : List (List ℕ)) (quos : List Quo) (shifts : List ℕ) : Prop :=
  (∀ x ∈ ms, 0 < x) ∧ C9List ms k lam us ∧ t ∈ us ∧ (m : ℤ) * m = k - lam ∧ 0 < m ∧
    (s0 : ℤ) * s0 = k + lam * ((ms.prod : ℤ) - 1) ∧
    (∀ Q ∈ quos, Dvds Q.ds ms ∧ (∀ d ∈ Q.ds, 0 < d) ∧ 2 ≤ Q.ds.prod ∧ Nat.Coprime Q.ds.prod m ∧
      ∀ p ∈ List.range (m + 1), IsPrimeTD p → m % p = 0 →
        ∃ pi ∈ Q.pe, pi.1 = p ∧ 0 < pi.2 ∧ ∀ d ∈ Q.ds, (p ^ pi.2 + 1) % d = 0) ∧
    onGrp ms (fun v add => linkCheck ms v add k lam t m s0 gG qq us cls quos shifts) = true

instance (ms : List ℕ) (k : ℕ) (lam : ℤ) (t m s0 gG qq : ℕ) (us : List ℕ)
    (cls : List (List ℕ)) (quos : List Quo) (shifts : List ℕ) :
    Decidable (LinkRow ms k lam t m s0 gG qq us cls quos shifts) := by
  unfold LinkRow; infer_instance

theorem grp_neg_of_succ {us : List ℕ} {a : ℕ} (h : ∀ m ∈ us, (a + 1) % m = 0) (x : Grp us) :
    a • x = -x := by
  have h0 : (a + 1) • x = 0 :=
    Grp.nsmul_eq_zero us (fun m hm => Nat.dvd_of_mod_eq_zero (h m hm)) x
  rw [succ_nsmul] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- A contraction of a `u`-fixed `D` is `u`-fixed, for `u` prime to `|G|`. -/
theorem contract_smul {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H]
    [DecidableEq H] {D : G → SignType} {u : ℕ} (hu : Nat.Coprime (Nat.card G) u)
    (huH : Nat.Coprime (Nat.card H) u) (hD : ∀ x, D (u • x) = D x) (ρ : G →+ H) (z : H) :
    contract ρ D (u • z) = contract ρ D z := by
  classical
  have hbij := hu.nsmul_right_bijective (G := G)
  have hinj := (huH.nsmul_right_bijective (G := H)).1
  simp only [contract, Finset.sum_filter]
  refine (Fintype.sum_bijective (u • ·) hbij _ _ fun x => ?_).symm
  simp only [map_nsmul, hD]
  congr 1
  exact propext ⟨fun h => by rw [h], fun h => hinj h⟩

theorem false_of_link {ms : List ℕ} {k : ℕ} {lam : ℤ} {t m s0 gG qq : ℕ} {us : List ℕ}
    {cls : List (List ℕ)} {quos : List Quo} {shifts : List ℕ}
    (h : LinkRow ms k lam t m s0 gG qq us cls quos shifts) [Fintype (Grp ms)]
    {D : Grp ms → SignType} (hD : IsSDS k lam D) (hfix : ∀ u ∈ us, ∀ x, D (u • x) = D x) :
    False := by
  classical
  obtain ⟨hms, hc9, htu, hmm, hm0, hs0, hQ, hchk⟩ := h
  obtain ⟨hms', hchk⟩ := onGrp_spec hchk
  let _ : Indexed (Grp ms) := Grp.indexed ms hms'
  set v := Indexed.size (Grp ms)
  set add := Indexed.addIdx (Grp ms)
  have hadd_eq : ∀ x y : Grp ms,
      (Indexed.equiv (x + y) : ℕ) = add (Indexed.equiv x) (Indexed.equiv y) := Indexed.equiv_add
  have hnsm : ∀ (x : Grp ms) (u : ℕ),
      (Indexed.equiv (u • x) : ℕ) = mulIdx add (Indexed.equiv x) u u :=
    fun x u => Indexed.equiv_nsmul x u u le_rfl
  set F := fixL v add t with hFdef
  simp only [linkCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hco, hclsOK⟩, hperm⟩, hqo⟩, hsh⟩, hFq⟩, hsearch⟩ := hchk
  have hperm' : cls.flatten.Perm F := List.isPerm_iff.1 hperm
  -- the index function
  let f : ℕ → ℤ := fun y => if hy : y < v then (D (Indexed.equiv.symm ⟨y, hy⟩) : ℤ) else 0
  have hfe (x : Grp ms) : f (Indexed.equiv x) = D x := by
    have hlt : (Indexed.equiv x : ℕ) < v := (Indexed.equiv x).isLt
    simp [f, hlt]
  have hsurj (y : ℕ) (hy : y < v) : ∃ x : Grp ms, (Indexed.equiv x : ℕ) = y :=
    ⟨Indexed.equiv.symm ⟨y, hy⟩, by simp⟩
  have hfv : ∀ y, f y = 0 ∨ f y = 1 ∨ f y = -1 := by
    intro y
    by_cases hy : y < v
    · obtain ⟨x, rfl⟩ := hsurj y hy
      rw [hfe]
      cases D x <;> simp
    · have : f y = 0 := dite_eq_right_of_eq_false (eq_false hy)
      exact Or.inl this
  have hmul (u : ℕ) (hu : ∀ x, D (u • x) = D x) : ∀ y < v, f (mulIdx add y u u) = f y := by
    intro y hy
    obtain ⟨x, rfl⟩ := hsurj y hy
    rw [← hnsm x u, hfe, hfe, hu]
  have hFv : ∀ y ∈ F, y < v := fun y hy => by
    simp only [hFdef, fixL, List.mem_filter, List.mem_range] at hy
    exact hy.1
  have hFfix : ∀ y ∈ F, ∃ x : Grp ms, (Indexed.equiv x : ℕ) = y ∧ t • x = x := by
    intro y hy
    obtain ⟨x, rfl⟩ := hsurj y (hFv y hy)
    refine ⟨x, rfl, ?_⟩
    simp only [hFdef, fixL, List.mem_filter, beq_iff_eq] at hy
    apply Indexed.equiv.injective
    apply Fin.ext
    rw [hnsm x t]
    exact hy.2
  have hFmem : ∀ x : Grp ms, t • x = x → (Indexed.equiv x : ℕ) ∈ F := by
    intro x hx
    simp only [hFdef, fixL, List.mem_filter, List.mem_range, beq_iff_eq]
    exact ⟨(Indexed.equiv x).isLt, by rw [← hnsm x t, hx]⟩
  -- class values
  have hinvF : ∀ u ∈ us, ∀ y ∈ F, f (mulIdx add y u u) = f y :=
    fun u hu y hy => hmul u (hfix u hu) y (hFv y hy)
  have hcls : ∀ cl ∈ cls, ∀ x ∈ cl, f x = f (cl.headD 0) := fun cl hcl =>
    classOk_const hinvF (hclsOK cl hcl) fun x hx =>
      hperm'.subset (List.mem_flatten.2 ⟨cl, hcl, hx⟩)
  set V : List ℤ := cls.map fun cl => f (cl.headD 0) with hV
  have hVpos : ∀ x ∈ F, V.getD (pos cls x) 0 = f x := by
    intro x hx
    obtain ⟨hlt, hxin⟩ := pos_spec (hperm'.symm.subset hx)
    have hcl : cls.getD (pos cls x) [] ∈ cls := by
      rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem _
    rw [hV, List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map,
      ← List.getD_eq_getElem _ [] hlt, hcls _ hcl x hxin]
  have hdecomp (P : ℕ → Bool) : ((List.range cls.length).map fun i =>
      (((cls.getD i []).filter P).length : ℤ) * V.getD i 0).sum = ((F.filter P).map f).sum :=
    sum_classes hperm' hcls P
  -- sums over `G`
  have hsG : ∑ y ∈ Finset.range v, f y = ∑ x, (D x : ℤ) := by
    rw [← sum_equiv (G := Grp ms) f]; simp only [hfe]
  have hkG : ∑ y ∈ Finset.range v, f y * f y = k := by
    rw [← hD.1, ← sum_equiv (G := Grp ms) fun y => f y * f y, Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hfe]
    cases D x <;> simp
  -- the sign of the sum
  have hsq := hD.sum_sq
  rw [Grp.card_eq] at hsq
  obtain ⟨σ, hσ, hσs⟩ : ∃ σ ∈ [(1 : ℤ), -1], ∑ x, (D x : ℤ) = σ * s0 := by
    have hss : (∑ x, (D x : ℤ)) * (∑ x, (D x : ℤ)) = (s0 : ℤ) * s0 := by rw [hs0, ← hsq]; ring
    rcases mul_self_eq_mul_self_iff.1 hss with h | h
    · exact ⟨1, by simp, by rw [h]; ring⟩
    · exact ⟨-1, by simp, by rw [h]; ring⟩
  set s := σ * (s0 : ℤ)
  -- the tests of the quotients
  have hquo : ∀ Q ∈ quos, ∃ o ∈ rigidOpts ms Q.ds us m s,
      ∀ te ∈ quoTests ms F cls m Q o, lpass V te = true := by
    intro Q hQq
    obtain ⟨hdv, hd, hN2, hcopQ, hpe⟩ := hQ Q hQq
    let _ : Fintype (Grp Q.ds) := Grp.fintype Q.ds hd
    let _ : Indexed (Grp Q.ds) := Grp.indexed Q.ds hd
    have hcardH : Fintype.card (Grp Q.ds) = Q.ds.prod := Grp.card_eq _
    set ρ := quot ms Q.ds hdv
    have hρ : Function.Surjective ρ := quot_surjective ms Q.ds hdv
    have hsc : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (m : ℤ) →
        ∃ i : ℕ, 0 < i ∧ ∀ x : Grp Q.ds, p ^ i • x = -x := by
      intro p hp hpm
      have hpm' : p ∣ m := Int.natCast_dvd_natCast.1 hpm
      obtain ⟨pi, -, rfl, hi, hdi⟩ := hpe p (List.mem_range.2 (Nat.lt_succ_of_le
        (Nat.le_of_dvd hm0 hpm'))) (isPrimeTD_of_prime hp) (Nat.mod_eq_zero_of_dvd hpm')
      exact ⟨pi.2, hi, grp_neg_of_succ hdi⟩
    obtain ⟨b, c₀, ε, hε, hY, hYs⟩ := FibreBlock.IsSDS.rigid_fibres hD hρ (q := m)
      (by rw [← hmm]) hm0.ne' hsc
      (by rw [hcardH]; exact Nat.isCoprime_iff_coprime.2 hcopQ) (by rw [hcardH]; exact hN2)
    have hεm : ε * m ≠ 0 := mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num)
      (by exact_mod_cast hm0.ne')
    -- the spike is fixed by every `u ∈ us`
    have hcopG : ∀ u ∈ us, Nat.Coprime (Nat.card (Grp ms)) u := fun u hu => by
      rw [Grp.natCard_eq]; exact (hc9.2.2 u hu).1.symm
    have hcopH : ∀ u ∈ us, Nat.Coprime (Nat.card (Grp Q.ds)) u := fun u hu => by
      rw [Grp.natCard_eq]
      have := hcopG u hu
      rw [Grp.natCard_eq] at this
      exact Nat.Coprime.coprime_dvd_left (Dvds.prod_dvd _ _ hdv) this
    have hc₀ : ∀ u ∈ us, u • c₀ = c₀ := by
      intro u hu
      by_contra hne
      have e1 := contract_smul (hcopG u hu) (hcopH u hu) (hfix u hu) ρ c₀
      rw [hY, hY, ite_eq_right_of_eq_false _ _ (eq_false hne),
        ite_eq_left_of_eq_true _ _ (eq_true rfl)] at e1
      exact hεm (by linarith)
    -- the bounds
    have hcf : Fintype.card (Grp ms) = (ms.prod / Q.ds.prod) * Fintype.card (Grp Q.ds) := by
      rw [hcardH, Grp.card_eq, Nat.div_mul_cancel (Dvds.prod_dvd _ _ hdv)]
    have hbd : ∀ z, |contract ρ D z| ≤ ((ms.prod / Q.ds.prod : ℕ) : ℤ) := fun z => by
      have := abs_contract_le ρ D z
      rwa [card_fibre_eq hρ hcf] at this
    obtain ⟨z1, hz1⟩ := Fintype.exists_ne_of_one_lt_card (by rw [hcardH]; omega) c₀
    have hb1 := hbd z1
    have hb2 := hbd c₀
    rw [hY, ite_eq_right_of_eq_false _ _ (eq_false hz1), add_zero] at hb1
    rw [hY, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hb2
    have hNb : s - ε * m = (Q.ds.prod : ℤ) * b := by
      rw [← hσs, ← hYs, hcardH]; ring
    have hN0 : (Q.ds.prod : ℤ) ≠ 0 := by exact_mod_cast (show 0 < Q.ds.prod by omega).ne'
    refine ⟨(b, ε, (Indexed.equiv c₀ : ℕ)), ?_, ?_⟩
    · simp only [rigidOpts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨ε, by rcases hε with rfl | rfl <;> simp, ?_⟩
      rw [hNb, Int.mul_emod_right, Int.mul_ediv_cancel_left _ hN0,
        ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, hb1, hb2⟩)]
      refine List.mem_map.2 ⟨_, ?_, rfl⟩
      simp only [fixH, dite_eq_left_of_eq_true (eq_true hd), List.mem_filter, List.mem_range,
        List.all_eq_true, beq_iff_eq]
      refine ⟨(Indexed.equiv c₀).isLt, fun u hu => ?_⟩
      rw [← Indexed.equiv_nsmul c₀ u u le_rfl, hc₀ u hu]
    · intro te hte
      simp only [quoTests, List.mem_map] at hte
      obtain ⟨z, hz, rfl⟩ := hte
      obtain ⟨x0, hx0F, hx0z⟩ : ∃ x0 ∈ F, qIdx ms Q.ds x0 = z := by
        simpa [flab] using hz
      obtain ⟨x0G, hx0G, htx0⟩ := hFfix x0 hx0F
      have hzG : z = (Indexed.equiv (ρ x0G) : ℕ) := by
        rw [← hx0z, ← hx0G]; exact qIdx_spec ms Q.ds hdv hms' hd x0G
      have hlab : ∀ y : Grp ms, qIdx ms Q.ds (Indexed.equiv y) = z ↔ ρ y = ρ x0G := by
        intro y
        rw [qIdx_spec ms Q.ds hdv hms' hd y, hzG]
        exact ⟨fun h => Indexed.equiv.injective (Fin.ext h), fun h => by rw [h]⟩
      -- the coset sum over `G` is the contraction
      let φ : ℕ → ℤ := fun y => if qIdx ms Q.ds y == z then f y else 0
      have hφG : ∑ y ∈ Finset.range v, φ y = contract ρ D (ρ x0G) := by
        rw [← sum_equiv (G := Grp ms) φ]
        simp only [φ, beq_iff_eq, hlab, hfe, contract, Finset.sum_filter]
      have htz : t • ρ x0G = ρ x0G := by rw [← map_nsmul, htx0]
      have hcopt : Nat.Coprime (Nat.card (Grp Q.ds)) t := hcopH t htu
      have hφinv : ∀ y < v, φ (mulIdx add y t t) = φ y := by
        intro y hy
        obtain ⟨x, rfl⟩ := hsurj y hy
        have key : t • ρ x = ρ x0G ↔ ρ x = ρ x0G :=
          ⟨fun h => (hcopt.nsmul_right_bijective (G := Grp Q.ds)).1 (h.trans htz.symm),
            fun h => by rw [h, htz]⟩
        simp only [φ, beq_iff_eq]
        rw [← hnsm x t]
        simp only [hlab, hfe, hfix t htu, map_nsmul, key]
      have hφP : ∀ y < v, (flab ms Q.ds F).contains (qIdx ms Q.ds y) = false → φ y = 0 := by
        intro y _ hy
        simp only [φ]
        split_ifs with hyz
        · rw [beq_iff_eq] at hyz
          rw [hyz] at hy
          simp [hz] at hy
        · rfl
      have hcong := compl_eq_on (hqo Q hQq) φ hφinv hφP
      have hφF : (F.map φ).sum = ((F.filter fun y => qIdx ms Q.ds y == z).map f).sum :=
        sum_ite_filter _ f F
      have hlsum : lsum (zcoefs ms Q.ds cls z) V = (F.map φ).sum := by
        rw [lsum, zcoefs, lsum_filterMap, hφF, ← hdecomp]
      simp only [lpass, decide_eq_true_eq]
      rw [hlsum]
      have htg : b + (if z = (Indexed.equiv c₀ : ℕ) then ε * (m : ℤ) else 0) =
          ∑ y ∈ Finset.range v, φ y := by
        rw [hφG, hY]
        congr 1
        refine if_congr ⟨fun h => ?_, fun h => by rw [hzG, h]⟩ rfl rfl
        rw [hzG] at h
        exact Indexed.equiv.injective (Fin.ext h)
      rw [htg]
      exact cast_emod hcong.symm
  have hos : ∀ qs : List Quo, (∀ Q ∈ qs, Q ∈ quos) →
      ∃ os ∈ prodL (qs.map fun Q => rigidOpts ms Q.ds us m s),
        ∀ qo ∈ qs.zip os, ∀ te ∈ quoTests ms F cls m qo.1 qo.2, lpass V te = true := by
    intro qs
    induction qs with
    | nil => exact fun _ => ⟨[], by simp [prodL], by simp⟩
    | cons Q qs ih =>
      intro hsub
      obtain ⟨o, ho, hto⟩ := hquo Q (hsub Q List.mem_cons_self)
      obtain ⟨os, hos, htos⟩ := ih fun Q2 h => hsub Q2 (List.mem_cons_of_mem _ h)
      refine ⟨o :: os, ?_, ?_⟩
      · simp only [List.map_cons, prodL, List.mem_flatMap, List.mem_map]
        exact ⟨o, ho, os, hos, rfl⟩
      · intro qo hqo
        simp only [List.zip_cons_cons, List.mem_cons] at hqo
        rcases hqo with rfl | hqo
        · exact hto
        · exact htos qo hqo
  obtain ⟨os, hosm, hosT⟩ := hos quos fun Q h => h
  have hl := hsearch σ hσ os hosm
  -- C66 on `F`
  have hFsum : lsum (scoefs cls) V = (F.map f).sum := by
    have := hdecomp fun _ => true
    simp only [List.filter_true] at this
    rw [lsum, scoefs, List.map_map]
    exact this
  have hcongF := FixedSub.compl_eq hco f fun y hy => hmul t (hfix t htu) y hy
  rw [hsG] at hcongF
  refine ldfs_false (V := V) hl (by rw [hV, List.length_map]) (fun w hw => ?_) (fun te hte => ?_) ?_
  · obtain ⟨cl, -, rfl⟩ := List.mem_map.1 hw
    exact hfv _
  · simp only [allTests, List.mem_cons, List.mem_flatMap] at hte
    rcases hte with rfl | ⟨qo, hqo, hte⟩
    · simp only [lpass, decide_eq_true_eq]
      rw [hFsum]
      have h3 := hcongF
      rw [hσs] at h3
      exact cast_emod h3.symm
    · exact hosT qo hqo te hte
  · simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨?_, fun g hg => ?_⟩, ?_⟩
    · -- the weight
      have hcls2 : ∀ cl ∈ cls, ∀ x ∈ cl, f x * f x = f (cl.headD 0) * f (cl.headD 0) :=
        fun cl hcl x hx => by rw [hcls cl hcl x hx]
      have h2 := sum_classes hperm' hcls2 fun _ => true
      simp only [List.filter_true] at h2
      have e : (scoefs cls).map (fun pk => pk.2 * (V.getD pk.1 0) ^ 2) =
          (List.range cls.length).map fun i => ((cls.getD i []).length : ℤ) *
            (cls.map fun cl => f (cl.headD 0) * f (cl.headD 0)).getD i 0 := by
        rw [scoefs, List.map_map]
        refine List.map_congr_left fun i hi => ?_
        have hi2 := List.mem_range.1 hi
        have hl : i < (cls.map fun cl => f (cl.headD 0)).length := by simpa using hi2
        have hl2 : i < (cls.map fun cl => f (cl.headD 0) * f (cl.headD 0)).length := by
          simpa using hi2
        simp only [Function.comp, hV, sq]
        rw [List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hl2, List.getElem_map,
          List.getElem_map]
      rw [e, h2]
      have hk := FixedSub.compl_eq hco (fun y => f y * f y) fun y hy => by
        rw [hmul t (hfix t htu) y hy]
      rw [hkG] at hk
      exact (ZMod.intCast_eq_intCast_iff' _ _ _).1 hk.symm
    · -- the autocorrelations
      have hg2 := hsh g hg
      simp only [List.contains_iff_mem, bne_iff_ne, ne_eq] at hg2
      obtain ⟨hgF, hg0⟩ := hg2
      obtain ⟨gG2, hgG, htg⟩ := hFfix g hgF
      have hadd : ∀ x ∈ F, add x g ∈ F := by
        intro x hx
        obtain ⟨xG, rfl, htx⟩ := hFfix x hx
        rw [← hgG, ← hadd_eq]
        exact hFmem _ (by rw [smul_add, htx, htg])
      rw [List.map_congr_left fun x hx => by rw [hVpos x hx, hVpos _ (hadd x hx)]]
      have hgne : gG2 ≠ 0 := by
        rintro rfl
        rw [Indexed.equiv_zero] at hgG
        exact hg0 hgG.symm
      have hc := FixedSub.compl_eq hco (fun y => f y * f (add y g)) fun y hy => by
        obtain ⟨x, rfl⟩ := hsurj y hy
        rw [← hnsm x t, ← hgG, ← hadd_eq, ← hadd_eq,
          hfe, hfe, hfe, hfe, show t • x + gG2 = t • (x + gG2) by rw [smul_add, htg],
          hfix t htu, hfix t htu]
      have hcor : ∑ y ∈ Finset.range v, f y * f (add y g) = lam := by
        rw [← hD.2 gG2 hgne, ← sum_equiv (G := Grp ms) fun y => f y * f (add y g)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← hgG, ← hadd_eq, hfe, hfe]
      rw [hcor] at hc
      exact cast_emod hc.symm
    · -- the box
      set Fs := Finset.univ.filter fun x : Grp ms => t • x = x
      have hidx : ∀ x : Grp ms,
          (mulIdx add (Indexed.equiv x) t t == (Indexed.equiv x : ℕ)) = decide (t • x = x) := by
        intro x
        rw [← hnsm x t]
        by_cases h : t • x = x
        · simp [h]
        · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
          exact fun h2 => h (Indexed.equiv.injective (Fin.ext h2))
      have hlist (w : ℕ → ℤ) : (F.map w).sum =
          ∑ x : Grp ms, if t • x = x then w (Indexed.equiv x) else 0 := by
        rw [← List.sum_toFinset _ nodup_fixL]
        have e2 : ∑ x : Grp ms, (if t • x = x then w (Indexed.equiv x) else 0) =
            ∑ y ∈ Finset.range v, if mulIdx add y t t == y then w y else 0 := by
          rw [← sum_equiv (G := Grp ms) fun y => if mulIdx add y t t == y then w y else 0]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hidx]
          simp
        rw [e2, ← Finset.sum_filter]
        congr 1
        ext y
        simp [fixL]
      have hFl : (F.map f).sum = ∑ x ∈ Fs, (D x : ℤ) := by
        rw [hlist f, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hfe]
      have hFc : (F.length : ℤ) = Fs.card := by
        have h1 := hlist fun _ => 1
        simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one] at h1
        rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hFcn : F.length = Fs.card := by exact_mod_cast hFc
      have hcard : Fintype.card (Grp ms) = v := by
        rw [Fintype.card_congr Indexed.equiv, Fintype.card_fin]
      have hbox := box_le hD t qq (by rw [← hFcn, hcard]; exact hFq)
      have hs2 : σ * (s0 : ℤ) = ∑ x, (D x : ℤ) := hσs.symm
      rw [hFsum, hFl, hs2, hFc]
      push_cast
      rw [hmm]
      exact hbox

/-- No SDS on a row meeting `LinkRow`: C9's translate (`exists_translate_fixed_list`) is fixed by
every `u ∈ us` and `false_of_link` applies. -/
theorem not_hasSDS_of_linkRow {ms : List ℕ} {k : ℕ} {lam : ℤ} {t m s0 gG qq : ℕ} {us : List ℕ}
    {cls : List (List ℕ)} {quos : List Quo} {shifts : List ℕ}
    (h : LinkRow ms k lam t m s0 gG qq us cls quos shifts) (inst : Fintype (Grp ms)) :
    ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨a, ha⟩ := exists_translate_fixed_list h.2.1 hD
  exact false_of_link h (hD.translate a) fun u hu x => ha u hu x


/-! ### Rows split by sign and rigid choice -/

/-- The checks before the search. -/
def linkPre (ms : List ℕ) (v : ℕ) (add : ℕ → ℕ → ℕ) (t gG qq : ℕ) (us : List ℕ)
    (cls : List (List ℕ)) (quos : List Quo) (shifts : List ℕ) : Bool :=
  let F := fixL v add t
  complOk v add t gG && cls.all (classOk add us) && cls.flatten.isPerm F &&
    quos.all (fun Q => complOkOn v add t Q.g fun y => (flab ms Q.ds F).contains (qIdx ms Q.ds y)) &&
    shifts.all (fun g => F.contains g && g != 0) && decide (F.length * qq = v)

/-- The rigid choices for the sign `σ`. -/
def choices (ms : List ℕ) (m s0 : ℕ) (us : List ℕ) (quos : List Quo) (σ : ℤ) :
    List (List (ℤ × ℤ × ℕ)) :=
  prodL (quos.map fun Q => rigidOpts ms Q.ds us m (σ * s0))

/-- The search for the sign `σ` and the `j`-th rigid choice. -/
def searchAt (ms : List ℕ) (v : ℕ) (add : ℕ → ℕ → ℕ) (k : ℕ) (lam : ℤ) (t m s0 gG qq : ℕ)
    (us : List ℕ) (cls : List (List ℕ)) (quos : List Quo) (shifts : List ℕ) (σ : ℤ) (j : ℕ) :
    Bool :=
  ldfs (leafOK add (fixL v add t) cls k lam gG (σ * s0) (m * m) qq shifts) []
    (levelsOf cls.length (allTests ms (fixL v add t) cls m gG (σ * s0) quos
      ((choices ms m s0 us quos σ).getD j [])))

/-- `LinkRow` with the search left to the slices. -/
def LinkRowPre (ms : List ℕ) (k : ℕ) (lam : ℤ) (t m s0 gG qq : ℕ) (us : List ℕ)
    (cls : List (List ℕ)) (quos : List Quo) (shifts : List ℕ) : Prop :=
  (∀ x ∈ ms, 0 < x) ∧ C9List ms k lam us ∧ t ∈ us ∧ (m : ℤ) * m = k - lam ∧ 0 < m ∧
    (s0 : ℤ) * s0 = k + lam * ((ms.prod : ℤ) - 1) ∧
    (∀ Q ∈ quos, Dvds Q.ds ms ∧ (∀ d ∈ Q.ds, 0 < d) ∧ 2 ≤ Q.ds.prod ∧ Nat.Coprime Q.ds.prod m ∧
      ∀ p ∈ List.range (m + 1), IsPrimeTD p → m % p = 0 →
        ∃ pi ∈ Q.pe, pi.1 = p ∧ 0 < pi.2 ∧ ∀ d ∈ Q.ds, (p ^ pi.2 + 1) % d = 0) ∧
    onGrp ms (fun v add => linkPre ms v add t gG qq us cls quos shifts) = true

instance (ms : List ℕ) (k : ℕ) (lam : ℤ) (t m s0 gG qq : ℕ) (us : List ℕ)
    (cls : List (List ℕ)) (quos : List Quo) (shifts : List ℕ) :
    Decidable (LinkRowPre ms k lam t m s0 gG qq us cls quos shifts) := by
  unfold LinkRowPre; infer_instance

/-- No SDS on a row whose pre-checks and every slice `(σ, j)` hold. -/
theorem not_hasSDS_of_linkSlices {ms : List ℕ} {k : ℕ} {lam : ℤ} {t m s0 gG qq : ℕ}
    {us : List ℕ} {cls : List (List ℕ)} {quos : List Quo} {shifts : List ℕ}
    (h : LinkRowPre ms k lam t m s0 gG qq us cls quos shifts)
    (hs : ∀ σ ∈ [(1 : ℤ), -1], ∀ j < (choices ms m s0 us quos σ).length,
      onGrp ms (fun v add => searchAt ms v add k lam t m s0 gG qq us cls quos shifts σ j) = true)
    (inst : Fintype (Grp ms)) : ¬ @HasSDS (Grp ms) _ inst k lam := by
  obtain ⟨hms, hc9, htu, hmm, hm0, hs0, hQ, hpre⟩ := h
  refine not_hasSDS_of_linkRow (gG := gG) (qq := qq) (cls := cls) (shifts := shifts)
    ⟨hms, hc9, htu, hmm, hm0, hs0, hQ, ?_⟩ inst
  obtain ⟨hms', hpre⟩ := onGrp_spec hpre
  unfold onGrp
  rw [dite_eq_left_of_eq_true (eq_true hms')]
  change (linkPre ms _ _ t gG qq us cls quos shifts && _) = true
  rw [hpre, Bool.true_and]
  simp only [List.all_eq_true]
  intro σ hσ os hos
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hos
  obtain ⟨hd2, hsl⟩ := onGrp_spec (hs σ hσ j hj)
  simp only [searchAt, choices, List.getD_eq_getElem _ _ hj] at hsl
  exact hsl

end CrossLink

end SignedDifferenceSets
