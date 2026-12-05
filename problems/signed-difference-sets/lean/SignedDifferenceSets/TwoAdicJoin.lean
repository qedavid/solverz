module

public import SignedDifferenceSets.Rigid
public import SignedDifferenceSets.OrbitSearch
public import SignedDifferenceSets.LinearMaps
public import SignedDifferenceSets.CosetSearch

/-!
# Channel joins over a rigid 2-group (the L2 round-2 Angle 2, R83)

`Y : U × ZMod r → ℤ` with autocorrelation `q²·[g = 0] + μ`, `q` prime, `U` a group on which
`q` acts as `−1`, `|U| r` prime to `q`. A translate is fixed by `x ↦ q x` (C9 for integer
vectors), its contraction to `U` is rigid, `b + ε q [h]` (C54, `Rigid.eq_rigid`), with `h = −h`;
centred at `h` and with `q^e ≡ 1 (mod r)`, `q^e ≡ −1` on `U`, the image is symmetric,
`Y (−u, j) = Y (u, j)`, and each `Y (u, ·)` is constant on the classes of `⟨q⟩` in `ZMod r`.
For a real character table `T` of `U` (`tabOK`: `2 T(a) T(b) = T(b − a) + T(b + a)`), the
channels `a_ψ (j) = Σ_u T_ψ(u) Y (u, j)` have autocorrelation `q²·[h = 0] + μ Σ T_ψ`
(`ch_autocorr`), sum `q` (`ψ ≠ 0`) or `|U| b + q` (`ψ = 0`, after the sign `ε`), so their
residues mod `|U|` lie in finite lists computed from the two class values (`vec_mem_optsC`,
`vec_mem_optsW`; for `ψ = 0` only patterns with `r ∤ Σ d − q`, i.e. `r ∤ b`). A test
(coefficients `κ` at channel positions, a set `A`, a modulus `M`) with
`2 Σ κ T(·, i) = M ([i ∈ A] + [−i ∈ A])` shows `M ∣ Σ κ a` (a contraction of `Y`,
`test_dvd`). A depth-first search (`dfs`) that finds no residue vectors passing every test proves
`False` (`false_of_join`); rows `not_hasSDS_of_row` contract an SDS onto `U × ZMod r`.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace TwoAdicJoin

/-! ### Index-level data -/

/-- Entry `T[ψ][i]` of a character table. -/
def tv (T : List (List ℤ)) (ψ i : ℕ) : ℤ := (T.getD ψ []).getD i 0

/-- A test: coefficients at channel positions, a set of points of `U`, a modulus. -/
structure Test where
  coefs : List (ℕ × ℤ)
  pts : List ℕ
  M : ℕ
  deriving DecidableEq

/-- `Σ κ · g p` over the coefficients `(p, κ)`. -/
def wsum : List (ℕ × ℤ) → (ℕ → ℤ) → ℤ
  | [], _ => 0
  | pk :: rest, g => pk.2 * g pk.1 + wsum rest g

/-- The indicator of a list of points. -/
def ind (A : List ℕ) (i : ℕ) : ℤ := if i ∈ A then 1 else 0

/-- `negL` lists the negatives, and every row of `T` is a real character table: value `1` at
`0`, sum `N` (row `0`) or `0`, and `2 T(i) T(k) = T(k − i) + T(k + i)`. -/
def tabOK (N : ℕ) (add : ℕ → ℕ → ℕ) (negL : List ℕ) (T : List (List ℤ)) : Bool :=
  (List.range N).all (fun i => decide (negL.getD i 0 < N) && decide (add i (negL.getD i 0) = 0)) &&
    (List.range N).all fun ψ =>
      decide (tv T ψ 0 = 1) &&
        decide (((List.range N).map (tv T ψ)).sum = if ψ = 0 then (N : ℤ) else 0) &&
        (List.range N).all fun i => (List.range N).all fun k =>
          decide (2 * tv T ψ i * tv T ψ k = tv T ψ (add k (negL.getD i 0)) + tv T ψ (add k i))

/-- A test at position `p`: its positions are at most `p`, `0 < M ∣ N`, and
`2 Σ κ T(ord p, i) = M ([i ∈ A] + [−i ∈ A])` for every point `i`. -/
def testOK (N : ℕ) (negL : List ℕ) (T : List (List ℤ)) (ord : List ℕ) (p : ℕ) (t : Test) :
    Bool :=
  decide (0 < t.M) && decide (t.M ∣ N) && t.coefs.all (fun pk => decide (pk.1 ≤ p)) &&
    (List.range N).all fun i =>
      decide (2 * wsum t.coefs (fun p => tv T (ord.getD p 0) i) =
        (t.M : ℤ) * (ind t.pts i + ind t.pts (negL.getD i 0)))

/-- The residue vectors `V` pass the test at every coordinate `j < r`. -/
def passB (r : ℕ) (V : List (List ℤ)) (t : Test) : Bool :=
  (List.range r).all fun j => decide (wsum t.coefs (fun p => (V.getD p []).getD j 0) % t.M = 0)

/-- The search: `true` when no choice of options, one per level, passes every level's tests. -/
def dfs (r : ℕ) : List (List ℤ) → List (List (List ℤ) × List Test) → Bool
  | _, [] => false
  | acc, lv :: rest => lv.1.all fun o =>
      !(lv.2.all (passB r (acc ++ [o]))) || dfs r (acc ++ [o]) rest

/-! ### Option lists -/

/-- The pattern with values `x`, `y` on the classes `1`, `2` and `0` on class `0`. -/
def dvec (cls : List ℕ) (x y : ℤ) : List ℤ :=
  cls.map fun c => if c = 1 then x else if c = 2 then y else 0

/-- `Σ_j (d j − d (j + h))² = 2 q²` for every `h ≠ 0`. -/
def patOK (r q : ℕ) (d : List ℤ) : Bool :=
  (List.range r).all fun h => decide (h = 0) ||
    decide (((List.range r).map fun j => (d.getD j 0 - d.getD ((j + h) % r) 0) ^ 2).sum =
      2 * (q : ℤ) * q)

/-- The box `[−B, B]²`. -/
def box (B : ℕ) : List (ℤ × ℤ) :=
  (List.range (2 * B + 1)).flatMap fun xi : ℕ =>
    (List.range (2 * B + 1)).map fun yi : ℕ => ((xi : ℤ) - B, (yi : ℤ) - B)

/-- The class values of the box whose pattern passes `patOK`. -/
def pats (r q B : ℕ) (cls : List ℕ) : List (ℤ × ℤ) :=
  (box B).filter fun xy => patOK r q (dvec cls xy.1 xy.2)

/-- Channel options: residues mod `N` of `a₀ + d` with `r a₀ = q − Σ d`. -/
def optsC (r q N B : ℕ) (cls : List ℕ) : List (List ℤ) :=
  (pats r q B cls).filterMap fun xy =>
    let d := dvec cls xy.1 xy.2
    if ((q : ℤ) - d.sum) % r = 0 then some (d.map fun e => (((q : ℤ) - d.sum) / r + e) % N)
    else none

/-- Options of the contraction to `ZMod r`: `r ∤ q − Σ d`, `w₀ ≡ r⁻¹ (q − Σ d) (mod N)`. -/
def optsW (r q N B rinv : ℕ) (cls : List ℕ) : List (List ℤ) :=
  (pats r q B cls).filterMap fun xy =>
    let d := dvec cls xy.1 xy.2
    if ((q : ℤ) - d.sum) % r ≠ 0 then
      some (d.map fun e => ((rinv : ℤ) * ((q : ℤ) - d.sum) + e) % N)
    else none

/-- The classes of `ZMod r` under `x ↦ q x`: `cls[0] = 0` only at `0`; class `1` is the orbit
of `1` and class `2` the orbit of `j₂` (exponents `ex`). -/
def clsOK (r q : ℕ) (cls ex : List ℕ) (j2 : ℕ) : Bool :=
  decide (cls.length = r) && decide (2 ≤ r) && decide (cls.getD 0 0 = 0) &&
    decide (cls.getD 1 0 = 1) && decide (j2 < r) && decide (cls.getD j2 0 = 2) &&
    (List.range r).all fun j =>
      (decide (cls.getD j 0 = 0) && decide (j = 0)) ||
        (decide (cls.getD j 0 = 1) && decide (q ^ ex.getD j 0 % r = j)) ||
        (decide (cls.getD j 0 = 2) && decide (q ^ ex.getD j 0 * j2 % r = j))

/-- The search's levels: the contraction's options first, then the channels'. -/
def levels (P : ℕ) (CL WL : List (List ℤ)) (tests : List (List Test)) :
    List (List (List ℤ) × List Test) :=
  (List.range P).map fun p => (if p = 0 then WL else CL, tests.getD p [])

/-- The levels after the first two. -/
def restLv (P : ℕ) (CL : List (List ℤ)) (tests : List (List Test)) :
    List (List (List ℤ) × List Test) :=
  (List.range' 2 (P - 2)).map fun p => (CL, tests.getD p [])

/-- The search below fixed options `o₀`, `o₁` of the first two levels. -/
def sliceOK (r : ℕ) (lv0 lv1 : List (List ℤ) × List Test)
    (rest : List (List (List ℤ) × List Test)) (o0 o1 : List ℤ) : Bool :=
  !(lv0.2.all (passB r [o0])) || !(lv1.2.all (passB r [o0, o1])) || dfs r [o0, o1] rest

/-- Everything the kernel checks for one shape `(U, q, r)`. -/
def joinCheck (N : ℕ) (add : ℕ → ℕ → ℕ) (r q B rinv j2 : ℕ) (cls ex negL ord : List ℕ)
    (T : List (List ℤ)) (tests : List (List Test)) (CL WL : List (List ℤ)) : Bool :=
  tabOK N add negL T && clsOK r q cls ex j2 && decide (2 * q * q < (B + 1) * (B + 1)) &&
    decide (r * rinv % N = 1) && (optsC r q N B cls).all (fun o => decide (o ∈ CL)) &&
    (optsW r q N B rinv cls).all (fun o => decide (o ∈ WL)) && decide (ord.getD 0 0 = 0) &&
    (List.range ord.length).all (fun p =>
      decide (ord.getD p 0 < N) && (decide (p = 0) || decide (ord.getD p 0 ≠ 0))) &&
    (List.range ord.length).all (fun p => (tests.getD p []).all (testOK N negL T ord p))

/-! ### List lemmas -/

theorem levels_eq {P : ℕ} (hP : 2 ≤ P) (CL WL : List (List ℤ)) (tests : List (List Test)) :
    levels P CL WL tests =
      (WL, tests.getD 0 []) :: (CL, tests.getD 1 []) :: restLv P CL tests := by
  obtain ⟨n, rfl⟩ : ∃ n, P = n + 2 := ⟨P - 2, by omega⟩
  simp only [levels, restLv, List.range_eq_range', List.range'_succ, List.map_cons,
    Nat.add_sub_cancel]
  refine congrArg _ (congrArg _ (List.map_congr_left fun p hp => ?_))
  have := (List.mem_range'_1.1 hp).1
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

theorem dfs_of_slices {r : ℕ} {lv0 lv1 : List (List ℤ) × List Test}
    {rest : List (List (List ℤ) × List Test)}
    (h : ∀ o0 ∈ lv0.1, ∀ o1 ∈ lv1.1, sliceOK r lv0 lv1 rest o0 o1 = true) :
    dfs r [] (lv0 :: lv1 :: rest) = true := by
  simp only [dfs, List.all_eq_true, List.nil_append, List.cons_append]
  intro o0 h0
  cases hp0 : lv0.2.all (passB r [o0])
  · rfl
  · simp only [Bool.not_true, Bool.false_or, List.all_eq_true]
    intro o1 h1
    have := h o0 h0 o1 h1
    simp only [sliceOK, hp0, Bool.not_true, Bool.false_or] at this
    exact this

theorem forall_mem_of_getD {α : Type*} {L : List α} {d : α} {Q : α → Prop}
    (h : ∀ i < L.length, Q (L.getD i d)) : ∀ x ∈ L, Q x := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := h i hi
  rwa [List.getD_eq_getElem _ _ hi] at this

theorem lsum_range (g : ℕ → ℤ) : ∀ n, ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, lsum_range g n,
      Finset.sum_range_succ]
    simp

theorem map_eq_range {α : Type*} (L : List ℤ) (g : ℤ → α) :
    L.map g = (List.range L.length).map fun j => g (L.getD j 0) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using h1)]

theorem sum_eq_range (L : List ℤ) : L.sum = ∑ i ∈ Finset.range L.length, L.getD i 0 := by
  rw [← lsum_range]
  congr 1
  simpa using map_eq_range L id

theorem dvec_getD (cls : List ℕ) (x y : ℤ) (j : ℕ) :
    (dvec cls x y).getD j 0 =
      if cls.getD j 0 = 1 then x else if cls.getD j 0 = 2 then y else 0 := by
  rcases lt_or_ge j cls.length with h | h
  · rw [List.getD_eq_getElem _ _ (by simpa [dvec] using h), List.getD_eq_getElem _ _ h]
    simp [dvec]
  · rw [List.getD_eq_default _ _ (by simpa [dvec] using h), List.getD_eq_default _ _ h]
    simp

theorem wsum_congr {g g' : ℕ → ℤ} : ∀ {coefs : List (ℕ × ℤ)},
    (∀ pk ∈ coefs, g pk.1 = g' pk.1) → wsum coefs g = wsum coefs g'
  | [], _ => rfl
  | pk :: rest, h => by
    simp only [wsum]
    rw [h pk List.mem_cons_self, wsum_congr fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem wsum_sum {β : Type*} [Fintype β] (F : ℕ → β → ℤ) :
    ∀ coefs : List (ℕ × ℤ), wsum coefs (fun p => ∑ b, F p b) = ∑ b, wsum coefs (fun p => F p b)
  | [] => by simp [wsum]
  | pk :: rest => by
    simp only [wsum]
    rw [wsum_sum F rest, Finset.mul_sum, ← Finset.sum_add_distrib]

theorem wsum_mul (g : ℕ → ℤ) (y : ℤ) :
    ∀ coefs : List (ℕ × ℤ), wsum coefs (fun p => g p * y) = wsum coefs g * y
  | [] => by simp [wsum]
  | pk :: rest => by
    simp only [wsum]
    rw [wsum_mul g y rest]
    ring

theorem wsum_modEq {M N : ℤ} (hMN : M ∣ N) (g : ℕ → ℤ) :
    ∀ coefs : List (ℕ × ℤ), wsum coefs (fun p => g p % N) ≡ wsum coefs g [ZMOD M]
  | [] => Int.ModEq.refl _
  | pk :: rest => by
    simp only [wsum]
    refine Int.ModEq.add (Int.ModEq.mul_left _ ?_) (wsum_modEq hMN g rest)
    exact (Int.mod_modEq _ _).of_dvd hMN

/-! ### The search -/

/-- The first `n` values of `v`. -/
def pre (v : ℕ → List ℤ) (n : ℕ) : List (List ℤ) := (List.range n).map v

theorem pre_succ (v : ℕ → List ℤ) (n : ℕ) : pre v (n + 1) = pre v n ++ [v n] := by
  simp [pre, List.range_succ]

theorem length_pre (v : ℕ → List ℤ) (n : ℕ) : (pre v n).length = n := by simp [pre]

theorem getD_pre {v : ℕ → List ℤ} {n p : ℕ} (h : p < n) : (pre v n).getD p [] = v p := by
  rw [List.getD_eq_getElem _ _ (by simpa [pre] using h)]
  simp [pre]

theorem dfs_sound {r : ℕ} (v : ℕ → List ℤ) :
    ∀ (lvs : List (List (List ℤ) × List Test)) (n : ℕ), dfs r (pre v n) lvs = true →
      (∀ i < lvs.length, v (n + i) ∈ (lvs.getD i ([], [])).1 ∧
        ∀ t ∈ (lvs.getD i ([], [])).2, passB r (pre v (n + i + 1)) t = true) → False
  | [], _, h, _ => by simp [dfs] at h
  | lv :: rest, n, h, hv => by
    have h0 := hv 0 (by simp)
    simp only [List.getD_cons_zero, add_zero] at h0
    simp only [dfs, List.all_eq_true] at h
    have h1 := h (v n) h0.1
    have hp : lv.2.all (passB r (pre v (n + 1))) = true := List.all_eq_true.2 h0.2
    rw [← pre_succ, hp] at h1
    simp only [Bool.not_true, Bool.false_or] at h1
    refine dfs_sound v rest (n + 1) h1 fun i hi => ?_
    have := hv (i + 1) (by simp; omega)
    simp only [List.getD_cons_succ] at this
    rw [show n + 1 + i = n + (i + 1) by omega]
    exact this

/-! ### Membership in the option lists -/

/-- Residues mod `N` of `f` on `0, …, r − 1`. -/
def vecOf (N r : ℕ) (f : ZMod r → ℤ) : List ℤ :=
  (List.range r).map fun j : ℕ => f (j : ZMod r) % N

theorem sum_zmod {r : ℕ} [NeZero r] (g : ZMod r → ℤ) :
    ∑ x, g x = ∑ j ∈ Finset.range r, g j := by
  have h := sum_equiv (G := ZMod r) (fun i => g (i : ZMod r))
  have e : ∀ x : ZMod r, (((Indexed.equiv x : Fin (Indexed.size (ZMod r))) : ℕ) : ZMod r) = x :=
    fun x => ZMod.natCast_zmod_val x
  simp only [e] at h
  exact h

theorem iter_fix {r q : ℕ} {f : ZMod r → ℤ} (hf : ∀ j, f ((q : ZMod r) * j) = f j) (j : ZMod r) :
    ∀ e : ℕ, f ((q : ZMod r) ^ e * j) = f j
  | 0 => by simp
  | e + 1 => by rw [pow_succ', mul_assoc, hf, iter_fix hf j e]

theorem mem_box {B : ℕ} {x y : ℤ} (hx1 : -(B : ℤ) ≤ x) (hx2 : x ≤ B) (hy1 : -(B : ℤ) ≤ y)
    (hy2 : y ≤ B) : (x, y) ∈ box B := by
  have hx := Int.toNat_of_nonneg (show 0 ≤ x + B by omega)
  have hy := Int.toNat_of_nonneg (show 0 ≤ y + B by omega)
  refine List.mem_flatMap.2 ⟨(x + B).toNat, List.mem_range.2 ?_,
    List.mem_map.2 ⟨(y + B).toNat, List.mem_range.2 ?_, ?_⟩⟩
  · omega
  · omega
  · simp only [Prod.mk.injEq]
    omega

section Options

variable {r q B j2 N : ℕ} [NeZero r] {cls ex : List ℕ}

omit [NeZero r] in
/-- `f` is `f 0` plus the pattern of its two class values. -/
theorem eq_dvec (hcls : clsOK r q cls ex j2 = true) {f : ZMod r → ℤ}
    (hf : ∀ j, f ((q : ZMod r) * j) = f j) {j : ℕ} (hj : j < r) :
    f j = f 0 + (dvec cls (f 1 - f 0) (f j2 - f 0)).getD j 0 := by
  simp only [clsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at hcls
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, hall⟩ := hcls
  rw [dvec_getD]
  rcases hall j hj with (⟨h0, hj0⟩ | ⟨h1, he⟩) | ⟨h2, he⟩
  · subst hj0
    rw [h0]
    simp
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    have : ((q ^ ex.getD j 0 % r : ℕ) : ZMod r) = (q : ZMod r) ^ ex.getD j 0 * 1 := by
      rw [ZMod.natCast_mod]; push_cast; ring
    rw [he] at this
    rw [this, iter_fix hf]; ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ cls.getD j 0 = 1)),
      ite_eq_left_of_eq_true _ _ (eq_true h2)]
    have : ((q ^ ex.getD j 0 * j2 % r : ℕ) : ZMod r) = (q : ZMod r) ^ ex.getD j 0 * j2 := by
      rw [ZMod.natCast_mod]; push_cast; ring
    rw [he] at this
    rw [this, iter_fix hf]; ring

/-- The common part of the two membership lemmas. -/
theorem pat_facts (hcls : clsOK r q cls ex j2 = true) (hB : 2 * q * q < (B + 1) * (B + 1))
    {f : ZMod r → ℤ} (hf : ∀ j, f ((q : ZMod r) * j) = f j) {κ : ℤ}
    (hac : ∀ h, ∑ j, f j * f (j + h) = (if h = 0 then (q : ℤ) * q else 0) + κ) :
    (f 1 - f 0, f j2 - f 0) ∈ pats r q B cls ∧
      (∑ j, f j = r * f 0 + (dvec cls (f 1 - f 0) (f j2 - f 0)).sum) ∧
      vecOf N r f = (dvec cls (f 1 - f 0) (f j2 - f 0)).map fun e => (f 0 + e) % N := by
  have hc := hcls
  simp only [clsOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hlen, hr2⟩, hc0⟩, hc1⟩, hj2⟩, hcj2⟩, -⟩ := hc
  set d := dvec cls (f 1 - f 0) (f j2 - f 0) with hd
  have hdl : d.length = r := by simp [hd, dvec, hlen]
  have hfj : ∀ j < r, f j = f 0 + d.getD j 0 := fun j hj => eq_dvec hcls hf hj
  -- the differences
  have hdiff : ∀ h : ℕ, 0 < h → h < r →
      ∑ j ∈ Finset.range r, (d.getD j 0 - d.getD ((j + h) % r) 0) ^ 2 = 2 * (q : ℤ) * q := by
    intro h hh0 hhr
    have hne : ((h : ℕ) : ZMod r) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd' => absurd (Nat.le_of_dvd hh0 hd') (by omega)
    have hsh : ∑ j, f (j + h) * f (j + h) = ∑ j, f j * f j :=
      Fintype.sum_equiv (Equiv.addRight (h : ZMod r)) _ _ fun _ => rfl
    have h0 := hac 0
    have hh := hac h
    simp only [add_zero, ite_true] at h0
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne), zero_add] at hh
    have key : ∑ j, (f j - f (j + h)) ^ 2 = 2 * (q : ℤ) * q := by
      have e : ∀ j, (f j - f (j + h)) ^ 2 = f j * f j + f (j + h) * f (j + h) -
          2 * (f j * f (j + h)) := fun j => by ring
      simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsh, h0,
        hh]
      ring
    rw [sum_zmod] at key
    rw [← key]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    rw [hfj j hj', show ((j : ℕ) : ZMod r) + (h : ZMod r) = (((j + h) % r : ℕ) : ZMod r) by
      rw [ZMod.natCast_mod]; push_cast; ring, hfj _ (Nat.mod_lt _ (by omega))]
    ring
  -- bounds
  have hbound : ∀ z : ℤ, z * z ≤ 2 * (q : ℤ) * q → -(B : ℤ) ≤ z ∧ z ≤ B := by
    intro z hz
    have hB' : 2 * (q : ℤ) * q < ((B : ℤ) + 1) * ((B : ℤ) + 1) := by exact_mod_cast hB
    constructor <;> nlinarith
  have hsq : ∀ h : ℕ, 0 < h → h < r → (d.getD h 0) * (d.getD h 0) ≤ 2 * (q : ℤ) * q := by
    intro h hh0 hhr
    rw [← hdiff h hh0 hhr]
    have := Finset.single_le_sum (f := fun j => (d.getD j 0 - d.getD ((j + h) % r) 0) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_range.2 (by omega : 0 < r))
    have hd0 : d.getD 0 0 = 0 := by rw [hd, dvec_getD, hc0]; simp
    simp only [zero_add, Nat.mod_eq_of_lt hhr, hd0] at this
    nlinarith
  have hx : d.getD 1 0 = f 1 - f 0 := by rw [hd, dvec_getD, hc1]; simp
  have hy : d.getD j2 0 = f j2 - f 0 := by rw [hd, dvec_getD, hcj2]; simp
  have hj20 : 0 < j2 := by
    rcases Nat.eq_zero_or_pos j2 with h | h
    · rw [h, hc0] at hcj2; simp at hcj2
    · exact h
  have hsx := hsq 1 one_pos (by omega)
  have hsy := hsq j2 hj20 hj2
  rw [hx] at hsx
  rw [hy] at hsy
  obtain ⟨hx1, hx2⟩ := hbound _ hsx
  obtain ⟨hy1, hy2⟩ := hbound _ hsy
  refine ⟨?_, ?_, ?_⟩
  · simp only [pats, List.mem_filter]
    refine ⟨?_, ?_⟩
    · exact mem_box hx1 hx2 hy1 hy2
    · simp only [patOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
      intro h hh
      rcases Nat.eq_zero_or_pos h with h0 | h0
      · exact Or.inl h0
      · right
        rw [lsum_range]
        exact hdiff h h0 hh
  · rw [sum_zmod, sum_eq_range, hdl, Finset.sum_congr rfl fun j hj => hfj j
      (Finset.mem_range.1 hj), Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  · rw [map_eq_range, hdl, vecOf]
    refine List.map_congr_left fun j hj => ?_
    rw [hfj j (List.mem_range.1 hj)]

/-- A channel (`Σ f = q`) has its residues among the channel options. -/
theorem vec_mem_optsC (hcls : clsOK r q cls ex j2 = true)
    (hB : 2 * q * q < (B + 1) * (B + 1)) {f : ZMod r → ℤ}
    (hf : ∀ j, f ((q : ZMod r) * j) = f j) {κ : ℤ}
    (hac : ∀ h, ∑ j, f j * f (j + h) = (if h = 0 then (q : ℤ) * q else 0) + κ)
    (hs : ∑ j, f j = q) : vecOf N r f ∈ optsC r q N B cls := by
  obtain ⟨hp, hsum, hvec⟩ := pat_facts (N := N) hcls hB hf hac
  have hr0 : (r : ℤ) ≠ 0 := by have := NeZero.ne r; exact_mod_cast this
  simp only [optsC, List.mem_filterMap]
  refine ⟨_, hp, ?_⟩
  dsimp only
  generalize dvec cls (f 1 - f 0) (f j2 - f 0) = d at hsum hvec ⊢
  have hq : (q : ℤ) - d.sum = r * f 0 := by rw [← hs, hsum]; ring
  rw [hq, ite_eq_left_of_eq_true _ _ (eq_true (Int.mul_emod_right _ _)),
    Int.mul_ediv_cancel_left _ hr0, hvec]

/-- The contraction to `ZMod r` (`Σ f = N b + q`, `r ∤ b`) has its residues among the
contraction's options. -/
theorem vec_mem_optsW {rinv : ℕ} (hcls : clsOK r q cls ex j2 = true)
    (hB : 2 * q * q < (B + 1) * (B + 1)) (hN : 2 ≤ N) (hrinv : r * rinv % N = 1)
    (hrN : IsCoprime (r : ℤ) N) {f : ZMod r → ℤ}
    (hf : ∀ j, f ((q : ZMod r) * j) = f j) {κ : ℤ}
    (hac : ∀ h, ∑ j, f j * f (j + h) = (if h = 0 then (q : ℤ) * q else 0) + κ) {b : ℤ}
    (hs : ∑ j, f j = N * b + q) (hb : ¬ (r : ℤ) ∣ b) : vecOf N r f ∈ optsW r q N B rinv cls := by
  obtain ⟨hp, hsum, hvec⟩ := pat_facts (N := N) hcls hB hf hac
  simp only [optsW, List.mem_filterMap]
  refine ⟨_, hp, ?_⟩
  dsimp only
  generalize dvec cls (f 1 - f 0) (f j2 - f 0) = d at hsum hvec ⊢
  have hq : (q : ℤ) - d.sum = r * f 0 - N * b := by rw [hsum] at hs; linarith
  have hnd : ((q : ℤ) - d.sum) % r ≠ 0 := by
    intro h0
    apply hb
    refine hrN.dvd_of_dvd_mul_left ?_
    have h1 := Int.dvd_of_emod_eq_zero h0
    rw [hq] at h1
    have h2 := dvd_sub (dvd_mul_right (r : ℤ) (f 0)) h1
    simpa using h2
  have hm : (r : ℤ) * rinv % N = 1 % N := by
    have h1 : ((r * rinv % N : ℕ) : ℤ) = ((1 % N : ℕ) : ℤ) := by
      rw [hrinv, Nat.one_mod_eq_one.mpr (by omega)]
    push_cast at h1
    exact h1
  rw [ite_eq_left_of_eq_true _ _ (eq_true hnd), hvec]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  rw [hq]
  have hm' : (r : ℤ) * rinv ≡ 1 [ZMOD N] := hm
  have : (rinv : ℤ) * (r * f 0 - N * b) + e ≡ f 0 + e [ZMOD N] :=
    calc (rinv : ℤ) * (r * f 0 - N * b) + e
        = (r * rinv) * f 0 + e - N * (rinv * b) := by ring
      _ ≡ 1 * f 0 + e - 0 [ZMOD N] := by
          refine Int.ModEq.sub (Int.ModEq.add (Int.ModEq.mul_right _ hm') rfl) ?_
          exact Int.modEq_zero_iff_dvd.2 (dvd_mul_right _ _)
      _ = f 0 + e := by ring
  exact this

end Options

/-! ### Channels on `U × ZMod r` -/

section Group

variable {U : Type*} [AddCommGroup U] [Indexed U] {r : ℕ}

/-- The number of a point of `U`. -/
def ix (u : U) : ℕ := (Indexed.equiv u : ℕ)

theorem ix_lt (u : U) : ix u < Indexed.size U := (Indexed.equiv u).isLt

theorem card_eq_size [Fintype U] : Fintype.card U = Indexed.size U := by
  rw [Fintype.card_congr Indexed.equiv, Fintype.card_fin]

/-- The channel `a_ψ (j) = Σ_u T_ψ(u) Y (u, j)`. -/
def ch [Fintype U] (T : List (List ℤ)) (Y : U × ZMod r → ℤ) (ψ : ℕ) (j : ZMod r) : ℤ :=
  ∑ u, tv T ψ (ix u) * Y (u, j)

variable {negL : List ℕ} {T : List (List ℤ)}

theorem tab_parts (h : tabOK (Indexed.size U) (Indexed.addIdx U) negL T = true) :
    (∀ i < Indexed.size U, negL.getD i 0 < Indexed.size U ∧
      Indexed.addIdx U i (negL.getD i 0) = 0) ∧
    ∀ ψ < Indexed.size U, tv T ψ 0 = 1 ∧
      ((List.range (Indexed.size U)).map (tv T ψ)).sum =
        (if ψ = 0 then (Indexed.size U : ℤ) else 0) ∧
      ∀ i < Indexed.size U, ∀ k < Indexed.size U, 2 * tv T ψ i * tv T ψ k =
        tv T ψ (Indexed.addIdx U k (negL.getD i 0)) + tv T ψ (Indexed.addIdx U k i) := by
  simp only [tabOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact ⟨h.1, fun ψ hψ => ⟨(h.2 ψ hψ).1.1, (h.2 ψ hψ).1.2, (h.2 ψ hψ).2⟩⟩

theorem ix_neg (h : tabOK (Indexed.size U) (Indexed.addIdx U) negL T = true) (u : U) :
    ix (-u) = negL.getD (ix u) 0 := by
  obtain ⟨hlt, hadd⟩ := (tab_parts h).1 (ix u) (ix_lt u)
  set w : U := Indexed.equiv.symm ⟨_, hlt⟩
  have hw : ix w = negL.getD (ix u) 0 := by simp [w, ix]
  have h0 : u + w = 0 := by
    apply Indexed.equiv.injective
    apply Fin.ext
    rw [Indexed.equiv_add, Indexed.equiv_zero]
    change Indexed.addIdx U (ix u) (ix w) = 0
    rw [hw, hadd]
  rw [← hw, ← neg_eq_of_add_eq_zero_right h0]

theorem tab_mul (h : tabOK (Indexed.size U) (Indexed.addIdx U) negL T = true) {ψ : ℕ}
    (hψ : ψ < Indexed.size U) (a b : U) :
    2 * tv T ψ (ix a) * tv T ψ (ix b) = tv T ψ (ix (b + -a)) + tv T ψ (ix (b + a)) := by
  have e1 : ix (b + -a) = Indexed.addIdx U (ix b) (ix (-a)) := Indexed.equiv_add b (-a)
  have e2 : ix (b + a) = Indexed.addIdx U (ix b) (ix a) := Indexed.equiv_add b a
  rw [ix_neg h] at e1
  rw [e1, e2]
  exact ((tab_parts h).2 ψ hψ).2.2 (ix a) (ix_lt a) (ix b) (ix_lt b)

theorem tab_sum [Fintype U] (h : tabOK (Indexed.size U) (Indexed.addIdx U) negL T = true) {ψ : ℕ}
    (hψ : ψ < Indexed.size U) :
    ∑ u : U, tv T ψ (ix u) = if ψ = 0 then (Indexed.size U : ℤ) else 0 := by
  rw [← ((tab_parts h).2 ψ hψ).2.1, lsum_range]
  exact sum_equiv (G := U) (tv T ψ)

theorem tab_zero (h : tabOK (Indexed.size U) (Indexed.addIdx U) negL T = true) {ψ : ℕ}
    (hψ : ψ < Indexed.size U) : tv T ψ (ix (0 : U)) = 1 := by
  rw [ix, Indexed.equiv_zero]
  exact ((tab_parts h).2 ψ hψ).1

/-- Autocorrelation of a channel. -/
theorem ch_autocorr [Fintype U] [DecidableEq U] [NeZero r]
    (htab : tabOK (Indexed.size U) (Indexed.addIdx U) negL T = true) {ψ : ℕ}
    (hψ : ψ < Indexed.size U) {Y : U × ZMod r → ℤ} {n μ : ℤ}
    (hac : ∀ g, ∑ x, Y x * Y (x + g) = (if g = 0 then n else 0) + μ)
    (hsym : ∀ u j, Y (-u, j) = Y (u, j)) (h : ZMod r) :
    ∑ j, ch T Y ψ j * ch T Y ψ (j + h) =
      (if h = 0 then n else 0) + μ * (if ψ = 0 then (Indexed.size U : ℤ) else 0) := by
  set c : U → ℤ := fun u => tv T ψ (ix u) with hc
  set S : U → U → ℤ := fun u u' => ∑ j, Y (u, j) * Y (u', j + h) with hS
  have step1 : ∑ j, ch T Y ψ j * ch T Y ψ (j + h) = ∑ u, ∑ u', c u * c u' * S u u' := by
    calc ∑ j, ch T Y ψ j * ch T Y ψ (j + h)
        = ∑ j, ∑ u, ∑ u', c u * c u' * (Y (u, j) * Y (u', j + h)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [ch, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
          simp only [hc]; ring
      _ = ∑ u, ∑ u', ∑ j, c u * c u' * (Y (u, j) * Y (u', j + h)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ u, ∑ u', c u * c u' * S u u' := by simp only [hS, Finset.mul_sum]
  have hSneg : ∀ u u', S (-u) u' = S u u' := fun u u' => by
    simp only [hS, hsym]
  have step2 : 2 * ∑ u, ∑ u', c u * c u' * S u u' =
      2 * ∑ u, ∑ u', c (u' + -u) * S u u' := by
    have e1 : 2 * ∑ u, ∑ u', c u * c u' * S u u' =
        ∑ u, ∑ u', c (u' + -u) * S u u' + ∑ u, ∑ u', c (u' + u) * S u u' := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u' _ => ?_
      have := tab_mul htab hψ u u'
      simp only [hc]
      rw [← add_mul, ← this]; ring
    have e2 : ∑ u, ∑ u', c (u' + u) * S u u' = ∑ u, ∑ u', c (u' + -u) * S u u' := by
      refine Fintype.sum_equiv (Equiv.neg U) _ _ fun u => ?_
      simp only [Equiv.neg_apply, neg_neg, hSneg]
    rw [e1, e2]; ring
  have step3 : ∑ u, ∑ u', c (u' + -u) * S u u' =
      (if h = 0 then n else 0) + μ * (if ψ = 0 then (Indexed.size U : ℤ) else 0) := by
    calc ∑ u, ∑ u', c (u' + -u) * S u u' = ∑ u, ∑ w, c w * S u (u + w) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          refine (Fintype.sum_equiv (Equiv.addLeft u) _ _ fun w => ?_).symm
          simp only [Equiv.coe_addLeft]
          rw [add_comm u w, add_neg_cancel_right]
      _ = ∑ w, c w * ∑ u, S u (u + w) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun w _ => by rw [Finset.mul_sum]
      _ = ∑ w, c w * ((if w = 0 ∧ h = 0 then n else 0) + μ) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          congr 1
          have := hac (w, h)
          rw [Fintype.sum_prod_type] at this
          simp only [Prod.mk_add_mk, Prod.mk_eq_zero] at this
          simp only [hS]
          exact this
      _ = _ := by
          have hcs : ∑ w, c w = if ψ = 0 then (Indexed.size U : ℤ) else 0 := tab_sum htab hψ
          have hc0 : c 0 = 1 := tab_zero htab hψ
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hcs]
          by_cases hh : h = 0
          · simp only [hh, and_true, ite_true, mul_ite, mul_zero, Finset.sum_ite_eq',
              Finset.mem_univ, hc0]
            split_ifs <;> ring
          · simp only [hh, and_false, ite_false, mul_zero, Finset.sum_const_zero]
            split_ifs <;> ring
  rw [step1]
  have := step2
  rw [step3] at this
  linarith

/-- The sum of a channel. -/
theorem ch_sum [Fintype U] [DecidableEq U] [NeZero r]
    (htab : tabOK (Indexed.size U) (Indexed.addIdx U) negL T = true) {ψ : ℕ}
    (hψ : ψ < Indexed.size U) {Y : U × ZMod r → ℤ} {β n : ℤ}
    (hrig : ∀ u, ∑ j, Y (u, j) = β + if u = 0 then n else 0) :
    ∑ j, ch T Y ψ j = β * (if ψ = 0 then (Indexed.size U : ℤ) else 0) + n := by
  simp only [ch]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hrig, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    tab_sum htab hψ, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    tab_zero htab hψ]
  split_ifs <;> ring

/-- A channel is constant on the classes of `⟨q⟩`. -/
theorem ch_cls [Fintype U] {q : ℕ} {Y : U × ZMod r → ℤ}
    (hY : ∀ u j, Y (u, (q : ZMod r) * j) = Y (u, j))
    (ψ : ℕ) (j : ZMod r) : ch T Y ψ ((q : ZMod r) * j) = ch T Y ψ j := by
  simp only [ch, hY]

/-- A valid test divides its combination of channels. -/
theorem test_dvd [Fintype U] (htab : tabOK (Indexed.size U) (Indexed.addIdx U) negL T = true)
    {ord : List ℕ}
    {p : ℕ} {t : Test} (hok : testOK (Indexed.size U) negL T ord p t = true)
    {Y : U × ZMod r → ℤ} (hsym : ∀ u j, Y (-u, j) = Y (u, j)) (j : ZMod r) :
    (t.M : ℤ) ∣ wsum t.coefs (fun p => ch T Y (ord.getD p 0) j) := by
  simp only [testOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hok
  obtain ⟨⟨⟨hM, -⟩, -⟩, hid⟩ := hok
  have e : wsum t.coefs (fun p => ch T Y (ord.getD p 0) j) =
      ∑ u, wsum t.coefs (fun p => tv T (ord.getD p 0) (ix u)) * Y (u, j) := by
    simp only [ch]
    rw [wsum_sum (fun p u => tv T (ord.getD p 0) (ix u) * Y (u, j))]
    exact Finset.sum_congr rfl fun u _ => wsum_mul _ _ _
  have hZ : ∑ u, ind t.pts (negL.getD (ix u) 0) * Y (u, j) =
      ∑ u, ind t.pts (ix u) * Y (u, j) :=
    Fintype.sum_equiv (Equiv.neg U) _ _ fun u => by
      simp only [Equiv.neg_apply, ix_neg htab, hsym]
  have h2 : 2 * ∑ u, wsum t.coefs (fun p => tv T (ord.getD p 0) (ix u)) * Y (u, j) =
      2 * ((t.M : ℤ) * ∑ u, ind t.pts (ix u) * Y (u, j)) := by
    rw [Finset.mul_sum]
    calc ∑ u, 2 * (wsum t.coefs (fun p => tv T (ord.getD p 0) (ix u)) * Y (u, j))
        = ∑ u, (t.M : ℤ) * (ind t.pts (ix u) * Y (u, j) +
            ind t.pts (negL.getD (ix u) 0) * Y (u, j)) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← mul_assoc, hid (ix u) (ix_lt u)]; ring
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, hZ]; ring
  rw [e]
  exact ⟨_, by linarith⟩

end Group

/-! ### The join -/

section Join

theorem getD_vecOf {N r : ℕ} {f : ZMod r → ℤ} {j : ℕ} (hj : j < r) :
    (vecOf N r f).getD j 0 = f j % N := by
  rw [List.getD_eq_getElem _ _ (by simpa [vecOf] using hj)]
  simp [vecOf]

theorem autocorr_translate {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {Y : G → ℤ}
    {n μ : ℤ} (hac : ∀ g, ∑ x, Y x * Y (x + g) = (if g = 0 then n else 0) + μ) (c : G) (g : G) :
    ∑ x, Y (x + c) * Y (x + g + c) = (if g = 0 then n else 0) + μ := by
  rw [← hac g]
  exact Fintype.sum_equiv (Equiv.addRight c) _ _ fun x => by
    simp only [Equiv.coe_addRight]; rw [add_right_comm]

theorem sum_translate {G : Type*} [AddCommGroup G] [Fintype G] (Y : G → ℤ) (c : G) :
    ∑ x, Y (x + c) = ∑ x, Y x :=
  Fintype.sum_equiv (Equiv.addRight c) _ _ fun _ => rfl

theorem iter_smul_fix {G : Type*} [AddCommMonoid G] {f : G → ℤ} {q : ℕ}
    (hf : ∀ x, f (q • x) = f x) : ∀ (e : ℕ) (x : G), f (q ^ e • x) = f x
  | 0, x => by simp
  | e + 1, x => by rw [pow_succ, mul_smul, iter_smul_fix hf e, hf]

variable {U : Type*} [AddCommGroup U] [Fintype U] [DecidableEq U] {r : ℕ} [NeZero r]

/-- The contraction to `U` has autocorrelation `n [w = 0] + r μ`. -/
theorem contractU_autocorr {Y : U × ZMod r → ℤ} {n μ : ℤ}
    (hac : ∀ g, ∑ x, Y x * Y (x + g) = (if g = 0 then n else 0) + μ) (w : U) :
    ∑ u, (∑ j, Y (u, j)) * (∑ j, Y (u + w, j)) = (if w = 0 then n else 0) + r * μ := by
  calc ∑ u, (∑ j, Y (u, j)) * (∑ j, Y (u + w, j))
      = ∑ u, ∑ j, ∑ h, Y (u, j) * Y (u + w, j + h) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact (Fintype.sum_equiv (Equiv.addLeft j) _ _ fun h => rfl).symm
    _ = ∑ h, ∑ u, ∑ j, Y (u, j) * Y (u + w, j + h) :=
        (Finset.sum_congr rfl fun u _ => Finset.sum_comm).trans Finset.sum_comm
    _ = ∑ h : ZMod r, ((if w = 0 ∧ h = 0 then n else 0) + μ) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        have := hac (w, h)
        rw [Fintype.sum_prod_type] at this
        simp only [Prod.mk_add_mk, Prod.mk_eq_zero] at this
        exact this
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        by_cases hw : w = 0 <;> simp [hw]

omit [Fintype U] [DecidableEq U] in
/-- The contraction to `U` of a `q`-fixed `Y` is `q`-fixed. -/
theorem contractU_fix {Y : U × ZMod r → ℤ} {q : ℕ} (hqr : Nat.Coprime q r)
    (hY : ∀ x, Y (q • x) = Y x) (u : U) : ∑ j, Y (q • u, j) = ∑ j, Y (u, j) := by
  calc ∑ j, Y (q • u, j) = ∑ j, Y (q • u, (q : ZMod r) * j) :=
        (Fintype.sum_equiv (Units.mulLeft (ZMod.unitOfCoprime q hqr)) _ _ fun j => by
          simp [ZMod.coe_unitOfCoprime]).symm
    _ = ∑ j, Y (u, j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hY (u, j), Prod.smul_mk, nsmul_eq_mul]

/-- The normal form: a translate of `±Y`, symmetric, constant on the classes of `⟨q⟩`, with
contraction `β + q [u = 0]` to `U` and `r ∤ β`. -/
theorem exists_normal [Indexed U] {q e : ℕ} (hq : q.Prime)
    (hcop : Nat.Coprime (Indexed.size U * r) q) (hN : 2 ≤ Indexed.size U)
    (hsc : ∀ x : U, q • x = -x) (he : ∀ x : U, q ^ e • x = -x) (her : q ^ e % r = 1)
    {Y : U × ZMod r → ℤ} {μ : ℤ}
    (hac : ∀ g, ∑ x, Y x * Y (x + g) = (if g = 0 then (q : ℤ) * q else 0) + μ)
    (hb : ∀ b ε : ℤ, (ε = 1 ∨ ε = -1) → ∑ x, Y x = Indexed.size U * b + ε * q →
      ¬ (r : ℤ) ∣ b) :
    ∃ Z : U × ZMod r → ℤ, ∃ β : ℤ,
      (∀ g, ∑ x, Z x * Z (x + g) = (if g = 0 then (q : ℤ) * q else 0) + μ) ∧
      (∀ u j, Z (-u, j) = Z (u, j)) ∧ (∀ u j, Z (u, (q : ZMod r) * j) = Z (u, j)) ∧
      (∀ u, ∑ j, Z (u, j) = β + if u = 0 then (q : ℤ) else 0) ∧ ¬ (r : ℤ) ∣ β := by
  have hcardQ : Fintype.card (U × ZMod r) = Indexed.size U * r := by
    rw [Fintype.card_prod, card_eq_size, ZMod.card]
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hqr : Nat.Coprime q r :=
    (Nat.Coprime.coprime_dvd_left (dvd_mul_left r _) hcop).symm
  have hqN : Nat.Coprime (Indexed.size U) q :=
    Nat.Coprime.coprime_dvd_left (dvd_mul_right _ r) hcop
  have hpq : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (q : ℤ) * q → p = q := fun p hp hpq => by
    have h1 : p ∣ q * q := Int.natCast_dvd_natCast.1 (by push_cast; exact hpq)
    rcases (Nat.Prime.dvd_mul hp).1 h1 with h | h <;>
      exact (Nat.prime_dvd_prime_iff_eq hp hq).1 h
  -- C9 for integer vectors: a translate fixed by `x ↦ q x`
  obtain ⟨c, hc⟩ := exists_translate_fixed_of_autocorr' hac (mul_ne_zero hq0 hq0) (by
    rw [hcardQ]
    have := Nat.isCoprime_iff_coprime.2 (Nat.Coprime.mul_right hcop hcop)
    push_cast at this ⊢
    exact this)
  have hfix1 : ∀ x, Y (q • x + c) = Y (x + c) :=
    hc q (by rw [hcardQ]; exact hcop.symm) fun p hp hpd => ⟨1, fun x => by
      rw [hpq p hp hpd, pow_one]⟩
  have hac1 := autocorr_translate hac c
  -- the contraction to `U` is rigid
  have hP := contractU_autocorr (Y := fun x => Y (x + c)) hac1
  have hPfix := contractU_fix (Y := fun x => Y (x + c)) hqr hfix1
  have hcong := Rigid.congr_mod_of_selfConj (a := fun u => ∑ j, Y ((u, j) + c)) hq0 hP
    (fun p hp hpd => by
      have h1 : p ∣ q := Int.natCast_dvd_natCast.1 hpd
      rw [(Nat.prime_dvd_prime_iff_eq hp hq).1 h1]
      exact ⟨1, one_pos, fun x => by rw [pow_one, hsc]⟩)
    (by rw [card_eq_size]; exact Nat.isCoprime_iff_coprime.2 hqN)
    (Fintype.exists_ne_of_one_lt_card (by rw [card_eq_size]; omega) 0)
  obtain ⟨b, h, ε, hε, hPb⟩ := Rigid.eq_rigid hq0 hP hcong (by rw [card_eq_size]; exact hN)
  have hεq : ε * q ≠ 0 := mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num) hq0
  -- the spike is `2`-torsion
  have hhh : -h = h := by
    by_contra hne
    have e1 : ∑ j, Y ((-h, j) + c) = b := by have := hPb (-h); simpa [hne] using this
    have e2 : ∑ j, Y ((h, j) + c) = b + ε * q := by have := hPb h; simpa using this
    have e3 : ∑ j, Y ((-h, j) + c) = ∑ j, Y ((h, j) + c) := by
      have := hPfix h; rwa [hsc] at this
    exact hεq (by linarith)
  -- centre at `h`
  set Y2 : U × ZMod r → ℤ := fun x => Y (x + ((h, 0) : U × ZMod r) + c) with hY2
  have hac2 : ∀ g, ∑ x, Y2 x * Y2 (x + g) = (if g = 0 then (q : ℤ) * q else 0) + μ := by
    intro g
    rw [← autocorr_translate (Y := fun x => Y (x + c)) hac1 ((h, 0) : U × ZMod r) g]
  have hfix2 : ∀ x, Y2 (q • x) = Y2 x := fun x => by
    have h0 : q • ((h, 0) : U × ZMod r) = (h, 0) := by
      rw [Prod.smul_mk, hsc, hhh, smul_zero]
    have : q • (x + ((h, 0) : U × ZMod r)) = q • x + ((h, 0) : U × ZMod r) := by
      rw [smul_add, h0]
    simp only [hY2]
    rw [← this, hfix1]
  have hsym : ∀ u j, Y2 (-u, j) = Y2 (u, j) := fun u j => by
    have h1 : ((q ^ e : ℕ) : ZMod r) = 1 := by rw [← ZMod.natCast_mod, her, Nat.cast_one]
    have : q ^ e • ((u, j) : U × ZMod r) = (-u, j) := by
      rw [Prod.smul_mk, he, nsmul_eq_mul, h1, one_mul]
    rw [← this, iter_smul_fix hfix2]
  have hcls : ∀ u j, Y2 (u, (q : ZMod r) * j) = Y2 (u, j) := fun u j => by
    have : q • ((-u, j) : U × ZMod r) = (u, (q : ZMod r) * j) := by
      rw [Prod.smul_mk, smul_neg, hsc, neg_neg, nsmul_eq_mul]
    rw [← this, hfix2, hsym]
  have hrig : ∀ u, ∑ j, Y2 (u, j) = b + if u = 0 then ε * q else 0 := fun u => by
    have := hPb (u + h)
    simp only [add_eq_right] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hY2, Prod.mk_add_mk, add_zero]
  -- the total sum
  have htot : ∑ x, Y x = Indexed.size U * b + ε * q := by
    have h1 : ∑ x, Y2 x = ∑ x, Y x := by
      simp only [hY2]
      rw [sum_translate (fun x => Y (x + c)), sum_translate]
    rw [← h1, Fintype.sum_prod_type]
    simp only [hrig, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_eq_size,
      nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hrb := hb b ε hε htot
  -- normalise the sign
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨fun x => ε * Y2 x, ε * b, fun g => ?_, fun u j => by simp only [hsym],
    fun u j => by simp only [hcls], fun u => ?_, ?_⟩
  · rw [← hac2 g]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show ε * Y2 x * (ε * Y2 (x + g)) = (ε * ε) * (Y2 x * Y2 (x + g)) by ring, hεε,
      one_mul]
  · rw [← Finset.mul_sum, hrig]
    split_ifs
    · rw [mul_add, ← mul_assoc, hεε, one_mul]
    · ring
  · intro hd
    apply hrb
    rcases hε with rfl | rfl
    · simpa using hd
    · simpa using hd

/-- The join: a `Y` with these properties on `U × ZMod r` does not exist when the kernel's
search over the channels' residues is empty. -/
theorem false_of_join [Indexed U] {q e B rinv j2 : ℕ} {cls ex negL ord : List ℕ}
    {T : List (List ℤ)} {tests : List (List Test)} {CL WL : List (List ℤ)}
    (hchk : joinCheck (Indexed.size U) (Indexed.addIdx U) r q B rinv j2 cls ex negL ord T tests
      CL WL = true)
    (hq : q.Prime) (hcop : Nat.Coprime (Indexed.size U * r) q)
    (hrN : Nat.Coprime r (Indexed.size U)) (hN : 2 ≤ Indexed.size U)
    (hsc : ∀ x : U, q • x = -x) (he : ∀ x : U, q ^ e • x = -x) (her : q ^ e % r = 1)
    (hdfs : dfs r [] (levels ord.length CL WL tests) = true)
    {Y : U × ZMod r → ℤ} {μ : ℤ}
    (hac : ∀ g, ∑ x, Y x * Y (x + g) = (if g = 0 then (q : ℤ) * q else 0) + μ)
    (hb : ∀ b ε : ℤ, (ε = 1 ∨ ε = -1) → ∑ x, Y x = Indexed.size U * b + ε * q →
      ¬ (r : ℤ) ∣ b) : False := by
  obtain ⟨Z, β, hZac, hZsym, hZcls, hZrig, hβ⟩ :=
    exists_normal hq hcop hN hsc he her hac hb
  simp only [joinCheck, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨htab, hclsOK⟩, hB⟩, hrinv⟩, hCL⟩, hWL⟩, hord0⟩, hordN⟩, htests⟩ := hchk
  simp only [List.all_eq_true, decide_eq_true_eq, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true] at hCL hWL hordN htests
  have hrN' : IsCoprime (r : ℤ) (Indexed.size U) := Nat.isCoprime_iff_coprime.2 hrN
  let V : ℕ → List ℤ := fun p => vecOf (Indexed.size U) r (ch T Z (ord.getD p 0))
  refine dfs_sound V (levels ord.length CL WL tests) 0 hdfs fun i hi => ?_
  have hil : i < ord.length := by simpa [levels] using hi
  have hlv : (levels ord.length CL WL tests).getD i ([], []) =
      (if i = 0 then WL else CL, tests.getD i []) := by
    rw [List.getD_eq_getElem _ _ hi]
    simp [levels]
  rw [hlv, zero_add]
  obtain ⟨hψN, hψ0⟩ := hordN i hil
  refine ⟨?_, fun t ht => ?_⟩
  · by_cases hi0 : i = 0
    · subst hi0
      simp only [ite_true]
      have hs : ∑ j, ch T Z (ord.getD 0 0) j = Indexed.size U * β + q := by
        rw [ch_sum htab hψN hZrig]
        simp only [hord0, ite_true]
        ring
      exact hWL _ (vec_mem_optsW hclsOK hB hN hrinv hrN' (ch_cls hZcls _)
        (ch_autocorr htab hψN hZac hZsym) hs hβ)
    · simp only [hi0, ite_false]
      have hs : ∑ j, ch T Z (ord.getD i 0) j = q := by
        rw [ch_sum htab hψN hZrig, ite_eq_right_of_eq_false _ _ (eq_false (hψ0.resolve_left hi0))]
        ring
      exact hCL _ (vec_mem_optsC hclsOK hB (ch_cls hZcls _)
        (ch_autocorr htab hψN hZac hZsym) hs)
  · have hok := htests i hil t ht
    have hok' := hok
    simp only [testOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok'
    obtain ⟨⟨⟨-, hMN⟩, hpos⟩, -⟩ := hok'
    simp only [passB, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro j hj
    have hd := test_dvd htab hok hZsym (j : ZMod r)
    have hc : wsum t.coefs (fun p => ((pre V (i + 1)).getD p []).getD j 0) =
        wsum t.coefs (fun p => ch T Z (ord.getD p 0) (j : ZMod r) % Indexed.size U) :=
      wsum_congr fun pk hpk => by
        rw [getD_pre (by have := hpos pk hpk; omega)]
        exact getD_vecOf hj
    rw [hc]
    have hm := wsum_modEq (Int.natCast_dvd_natCast.2 hMN)
      (fun p => ch T Z (ord.getD p 0) (j : ZMod r)) t.coefs
    exact (Int.ModEq.eq hm).trans (Int.emod_eq_zero_of_dvd hd)

end Join

/-! ### Rows -/

/-- Preimages `P` of the unit vectors of `Grp us` (sent to `0` in `ZMod r`) and `p₀` of
`(0, 1)` under `(linMap ms us A, form r a)`. -/
def SurjCert2 (ms us : List ℕ) (A : List (List ℕ)) (a : List ℕ) (r : ℕ) (P : List (List ℕ))
    (p0 : List ℕ) : Prop :=
  SurjCert ms us A P ∧ (∀ t ∈ List.range us.length, dotL ms a (P.getD t []) % r = 0) ∧
    ModEqs us (evalMap ms p0 us A) [] ∧ dotL ms a p0 % r = 1 % r

instance (ms us : List ℕ) (A : List (List ℕ)) (a : List ℕ) (r : ℕ) (P : List (List ℕ))
    (p0 : List ℕ) : Decidable (SurjCert2 ms us A a r P p0) := by
  unfold SurjCert2; infer_instance

theorem surj2 {ms us : List ℕ} {A : List (List ℕ)} {a : List ℕ} {r : ℕ} [NeZero r]
    {P : List (List ℕ)} {p0 : List ℕ} (hA : MapOk ms us A) (ha : FormOk r a ms)
    (h : SurjCert2 ms us A a r P p0) :
    Function.Surjective ((linMap ms us A hA).prod (form r a ms ha)) := by
  obtain ⟨hP, hP0, hp0, hp1⟩ := h
  set φ := (linMap ms us A hA).prod (form r a ms ha) with hφ
  have h1 : ∀ y : Grp us, (y, (0 : ZMod r)) ∈ φ.range := fun y =>
    Grp.mem_of_unitL_mem us (φ.range.comap (AddMonoidHom.inl (Grp us) (ZMod r)))
      (fun t ht => ⟨Grp.ofList ms (P.getD t []), by
        rw [hφ, AddMonoidHom.prod_apply, linMap_ofList, form_ofList, AddMonoidHom.inl_apply]
        refine Prod.ext (Grp.ofList_eq_of_modEqs _ _ _ (hP t (List.mem_range.2 ht))) ?_
        exact (ZMod.natCast_eq_zero_iff _ _).2
          (Nat.dvd_of_mod_eq_zero (hP0 t (List.mem_range.2 ht)))⟩) y
  have h2 : ((0 : Grp us), (1 : ZMod r)) ∈ φ.range := ⟨Grp.ofList ms p0, by
    rw [hφ, AddMonoidHom.prod_apply, linMap_ofList, form_ofList]
    refine Prod.ext ((Grp.ofList_eq_of_modEqs _ _ _ hp0).trans (Grp.ofList_nil us)) ?_
    change ((dotL ms a p0 : ℕ) : ZMod r) = 1
    rw [← Nat.cast_one]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 hp1⟩
  rintro ⟨y, z⟩
  have hz : ((y, z) : Grp us × ZMod r) = (y, 0) + z.val • ((0 : Grp us), (1 : ZMod r)) := by
    refine Prod.ext ?_ ?_
    · simp
    · simp [nsmul_eq_mul]
  rw [hz]
  exact φ.range.add_mem (h1 y) (φ.range.nsmul_mem h2 _)

/-- A row: `q` prime with `q² = k − λ`, `|U| r` prime to `q`, `q ≡ −1` and `q^e ≡ −1` on `U`,
`q^e ≡ 1 (mod r)`, `|U| r ∣ v`, `s₀² = k + λ (v − 1)`, and for every sign `σ` of the sum and
`ε` of the spike, `|U| ∤ σ s₀ − ε q` or `r ∤ (σ s₀ − ε q) / |U|`. -/
def JoinRow (ms us : List ℕ) (r q e k : ℕ) (lam s0 : ℤ) : Prop :=
  IsPrimeTD q ∧ (q : ℤ) * q = k - lam ∧ Nat.Coprime (us.prod * r) q ∧ Nat.Coprime r us.prod ∧
    2 ≤ us.prod ∧ 0 < r ∧ (∀ m ∈ us, (q + 1) % m = 0) ∧ (∀ m ∈ us, (q ^ e + 1) % m = 0) ∧
    q ^ e % r = 1 ∧ us.prod * r ∣ ms.prod ∧ 0 ≤ s0 ∧
    s0 * s0 = k + lam * ((ms.prod : ℤ) - 1) ∧
    ∀ σ ∈ [(1 : ℤ), -1], ∀ ε ∈ [(1 : ℤ), -1],
      ¬ ((σ * s0 - ε * q) % us.prod = 0 ∧ ((σ * s0 - ε * q) / us.prod) % r = 0)

instance (ms us : List ℕ) (r q e k : ℕ) (lam s0 : ℤ) : Decidable (JoinRow ms us r q e k lam s0) :=
  by unfold JoinRow; infer_instance

theorem neg_of_succ_dvd {us : List ℕ} {a : ℕ} (h : ∀ m ∈ us, (a + 1) % m = 0) (x : Grp us) :
    a • x = -x := by
  have h0 : (a + 1) • x = 0 :=
    Grp.nsmul_eq_zero us (fun m hm => Nat.dvd_of_mod_eq_zero (h m hm)) x
  rw [succ_nsmul] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- No SDS on a row whose contraction onto `U × ZMod r` admits no channel join. -/
theorem not_hasSDS_of_row {ms us : List ℕ} {r q e B rinv j2 k : ℕ} {lam s0 : ℤ}
    {A : List (List ℕ)} {a : List ℕ} {P : List (List ℕ)} {p0 : List ℕ}
    {cls ex negL ord : List ℕ} {T : List (List ℤ)} {tests : List (List Test)}
    {CL WL : List (List ℤ)} (hA : MapOk ms us A) (ha : FormOk r a ms)
    (hs : SurjCert2 ms us A a r P p0) (hrow : JoinRow ms us r q e k lam s0)
    (hchk : onGrp us (fun N add => joinCheck N add r q B rinv j2 cls ex negL ord T tests CL WL) =
      true)
    (hdfs : dfs r [] (levels ord.length CL WL tests) = true) (inst : Fintype (Grp ms)) :
    ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨hqp, hqq, hcop, hrN, hN, hr0, hsc, he, her, hdv, hs0, hs0sq, hsig⟩ := hrow
  obtain ⟨hus, hchk⟩ := onGrp_spec hchk
  let _ : Indexed (Grp us) := Grp.indexed us hus
  let _ : Fintype (Grp us) := Grp.fintype us hus
  have : NeZero r := ⟨by omega⟩
  have hsize : Indexed.size (Grp us) = us.prod := by rw [← card_eq_size, Grp.card_eq]
  set φ := (linMap ms us A hA).prod (form r a ms ha) with hφdef
  have hφ : Function.Surjective φ := surj2 hA ha hs
  obtain ⟨c, hc⟩ := hdv
  have hcard : Fintype.card (Grp ms) = c * Fintype.card (Grp us × ZMod r) := by
    rw [Grp.card_eq, hc, Fintype.card_prod, Grp.card_eq, ZMod.card]; ring
  have hY : ∀ g, ∑ h, contract φ D h * contract φ D (h + g) =
      (if g = 0 then (q : ℤ) * q else 0) + lam * c := by
    intro g
    by_cases hg : g = 0
    · subst hg
      simp only [add_zero, ite_true]
      rw [hD.contract_sq φ, card_fibre_eq hφ hcard, Nat.cast_sub (one_le_of_card hcard),
        Nat.cast_one, hqq]
      ring
    · rw [hD.contract_autocorr φ g hg, card_fibre_eq hφ hcard, ite_eq_right_of_eq_false _ _
        (eq_false hg), zero_add]
  refine false_of_join (r := r) (Y := contract φ D) hchk hqp.prime (by rw [hsize]; exact hcop)
    (by rw [hsize]; exact hrN) (by rw [hsize]; exact hN) (neg_of_succ_dvd hsc)
    (neg_of_succ_dvd he) her hdfs hY fun b ε hε hsum => ?_
  intro hrb
  have hsumD : ∑ h, contract φ D h = ∑ x, (D x : ℤ) := sum_fibre φ _
  have hsq := hD.sum_sq
  rw [Grp.card_eq] at hsq
  rw [hsumD, hsize] at hsum
  have hss : (∑ x, (D x : ℤ)) * (∑ x, (D x : ℤ)) = s0 * s0 := by rw [hs0sq, ← hsq]; ring
  obtain ⟨σ, hσ, hσs⟩ : ∃ σ ∈ [(1 : ℤ), -1], ∑ x, (D x : ℤ) = σ * s0 := by
    rcases mul_self_eq_mul_self_iff.1 hss with h | h
    · exact ⟨1, by simp, by rw [h]; ring⟩
    · exact ⟨-1, by simp, by rw [h]; ring⟩
  have hε' : ε ∈ [(1 : ℤ), -1] := by rcases hε with rfl | rfl <;> simp
  apply hsig σ hσ ε hε'
  have hNb : σ * s0 - ε * q = (us.prod : ℤ) * b := by rw [← hσs, hsum]; ring
  have hN0 : (us.prod : ℤ) ≠ 0 := by have : 0 < us.prod := by omega
                                     exact_mod_cast this.ne'
  rw [hNb, Int.mul_emod_right, Int.mul_ediv_cancel_left _ hN0]
  exact ⟨rfl, Int.emod_eq_zero_of_dvd hrb⟩

end TwoAdicJoin

end SignedDifferenceSets
