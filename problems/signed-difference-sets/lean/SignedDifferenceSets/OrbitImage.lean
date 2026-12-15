module

public import SignedDifferenceSets.OrbitFibres

/-!
# Orbit fibres on an enumerated image (R81, rule F2)

Let `D` be an SDS on `G = Grp ms` with `n = k − λ` prime to `v`, and `t` a multiplier of C9
(`t ≡ p^f` on every factor for each prime `p ∣ n`, `MultOk`); C9
(`IsSDS.exists_translate_fixed'`) gives a translate `D'` with `D'(t x) = D'(x)` and `Σ D' = s ≥ 0`
(else `−D`). For a coordinate quotient `H = Grp ds` (fibres of size `c`) the coset sums `Y` and
weights `w` of `D'` are `t`-invariant, `Σ Y = s`, `Σ Y² = n + λ c`, the correlations are `λ c`
(C3) and `Σ w = k`. F1: the `t`-cycles of `G` cut the coset over `h` into pieces on which `D'`
is constant, so `(Y h, w h)` is a signed and unsigned sum of piece sizes (`fTab`, a bit set).

`fSearch` is C10's coset search (`CosetSearch.valSearch`) on the `t`-cycles of `H` with, per
class, its F1 table (as the values `u` with their weights, `opts`), a weight knapsack along the
search (bits of `acc`, kept in
`[k − c · rest, k]`) and checks against a fixed image `Z` of a coarser quotient (`chks`: the
fibre sums over a coarse point, once their classes are set). A surviving leaf calls `next`.
`chainRun` runs the levels `ds₀, ds₁, …` (each a quotient of the next): the image of each surviving
leaf is the `Z` of the next level; a leaf of the last level that survives fails the check.
`not_hasSDS_of_f2Row` closes a row; the data is checked by `decide +kernel`.
Mechanism for `λ = 0`: Arasu–Gordon–Zhang 2021 (arXiv 1908.08447, §2); Gordon 2023
(arXiv 2212.10630, §5).
-/

@[expose] public section

namespace SignedDifferenceSets

namespace OrbitImage

open CosetSearch OrbitSearch OrbitFibres LiftSearch

/-! ### The search -/

/-- A class of `H`: its root and size, its F1 table (bit `(y + C)(C + 1) + w`) and the checks
`(h', [(root, count)])` against the coarse image. -/
structure FCls where
  root : ℕ
  size : ℕ
  tab : ℕ
  opts : List (ℕ × List ℕ)
  chks : List (ℕ × List (ℕ × ℕ))

/-- The root and size. -/
def FCls.rz (cl : FCls) : ℕ × ℕ := (cl.root, cl.size)

/-- `Σ count · (u − C)` over a check's roots, `u` looked up in `pre`. -/
def chkSum (C : ℕ) (pre : List (ℕ × ℕ)) (cf : List (ℕ × ℕ)) : ℤ :=
  (cf.map fun p => (p.2 : ℤ) * ((((pre.lookup p.1).getD 0 : ℕ) : ℤ) - C)).sum

/-- A check passes unless all its roots are set and its sum misses `Z h'`. -/
def chkOK (C : ℕ) (Z : List ℤ) (pre : List (ℕ × ℕ)) (ch : ℕ × List (ℕ × ℕ)) : Bool :=
  !(ch.2.all fun p => (pre.lookup p.1).isSome) || chkSum C pre ch.2 == Z.getD ch.1 0

/-- The row of value `u` of a table. -/
def tabRow (C tab u : ℕ) : ℕ := (tab >>> (u * (C + 1))) % 2 ^ (C + 1)

/-- The values `u ≤ 2C` of a table with their weights, those with some weight. -/
def optsOf (C tab : ℕ) : List (ℕ × List ℕ) :=
  ((List.range (2 * C + 1)).map fun u =>
    (u, (List.range (C + 1)).filter fun w => (tabRow C tab u).testBit w)).filter
    fun p => !p.2.isEmpty

/-- The knapsack after a class of size `z` with weights `ws`, kept in `[k − C R, k]`. -/
def accL (k C R z : ℕ) (ws : List ℕ) (acc : ℕ) : ℕ :=
  ((ws.foldl (fun r w => r ||| acc <<< (z * w)) 0 % 2 ^ (k + 1)) >>> (k - C * R)) <<< (k - C * R)

/-- Every choice of shifted values on the classes `cls` after `pre` (pairs root, value; latest
first) with sums `su`, `sq` and knapsack `acc` that meets the demands, the tables and the checks
is killed at a shift of `Ws` or passes `next`. -/
def fSearch (Ws : List (List (List ℕ))) (C QN k ST : ℕ) (T : ℤ) (Z : List ℤ)
    (next : List (ℕ × ℕ) → Bool) : List FCls → ℕ → List (ℕ × ℕ) → ℕ → ℕ → ℕ → Bool
  | [], _, pre, su, sq, acc =>
    !(Nat.beq su ST && Nat.beq sq QN && acc.testBit k) ||
      leafKilledN Ws T C (pre.reverse.map Prod.snd) || next pre
  | cl :: cls, rem, pre, su, sq, acc =>
    cl.opts.all fun p => !keepN C QN ST cl.size rem su sq p.1 ||
        Nat.beq (accL k C (Nat.sub rem cl.size) cl.size p.2 acc) 0 ||
        !(cl.chks.all (chkOK C Z ((cl.root, p.1) :: pre))) ||
        fSearch Ws C QN k ST T Z next cls (Nat.sub rem cl.size) ((cl.root, p.1) :: pre)
          (Nat.add su (Nat.mul cl.size p.1))
          (Nat.add sq (Nat.mul cl.size (Nat.mul (ndist C p.1) (ndist C p.1))))
          (accL k C (Nat.sub rem cl.size) cl.size p.2 acc)

theorem fSearch_cons (Ws : List (List (List ℕ))) (C QN k ST : ℕ) (T : ℤ) (Z : List ℤ)
    (next : List (ℕ × ℕ) → Bool) (cl : FCls) (cls : List FCls) (rem : ℕ) (pre : List (ℕ × ℕ))
    (su sq acc : ℕ) :
    fSearch Ws C QN k ST T Z next (cl :: cls) rem pre su sq acc =
      cl.opts.all fun p => !keepN C QN ST cl.size rem su sq p.1 ||
        (accL k C (rem - cl.size) cl.size p.2 acc == 0) ||
        !(cl.chks.all (chkOK C Z ((cl.root, p.1) :: pre))) ||
        fSearch Ws C QN k ST T Z next cls (rem - cl.size) ((cl.root, p.1) :: pre)
          (su + cl.size * p.1) (sq + cl.size * (ndist C p.1 * ndist C p.1))
          (accL k C (rem - cl.size) cl.size p.2 acc) := by
  simp only [fSearch]
  rfl

/-! ### Soundness of the search -/

theorem testBit_accL {k C R z acc B w : ℕ} {ws : List ℕ} (hB : acc.testBit B = true)
    (hw : w ∈ ws) (hle : B + z * w ≤ k) (hlo : k - C * R ≤ B + z * w) :
    (accL k C R z ws acc).testBit (B + z * w) = true := by
  have key : ∀ (l : List ℕ) (r : ℕ), (r.testBit (B + z * w) = true ∨ w ∈ l) →
      (l.foldl (fun r w => r ||| acc <<< (z * w)) r).testBit (B + z * w) = true := by
    intro l
    induction l with
    | nil => intro r h; simpa using h
    | cons a l ih =>
      intro r h
      refine ih _ ?_
      rcases h with h | h
      · left; rw [Nat.testBit_lor, h, Bool.true_or]
      · rcases List.mem_cons.1 h with rfl | h
        · left
          rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.add_sub_cancel, hB]
          simp
        · exact Or.inr h
  have h2 := key ws 0 (Or.inr hw)
  unfold accL
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
    Nat.add_sub_cancel' hlo, h2]
  simp only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem lookup_spec {τ : ℕ → ℤ} {C : ℕ} :
    ∀ {pre : List (ℕ × ℕ)}, (∀ p ∈ pre, p.2 = shiftVal C (τ p.1)) →
      ∀ {r u : ℕ}, pre.lookup r = some u → u = shiftVal C (τ r)
  | [], _, r, u, h => by simp at h
  | p :: pre, hp, r, u, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i hb
      rw [beq_iff_eq] at hb
      cases h
      rw [hp p List.mem_cons_self, hb]
    · exact lookup_spec (fun q hq => hp q (List.mem_cons_of_mem _ hq)) h

theorem chkSum_eq {τ : ℕ → ℤ} {C : ℕ} {pre : List (ℕ × ℕ)}
    (hpre : ∀ p ∈ pre, p.2 = shiftVal C (τ p.1)) (hb : ∀ r, |τ r| ≤ C) :
    ∀ (cf : List (ℕ × ℕ)), (cf.all fun p => (pre.lookup p.1).isSome) = true →
      chkSum C pre cf = (cf.map fun p => (p.2 : ℤ) * τ p.1).sum
  | [], _ => rfl
  | p :: cf, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := chkSum_eq hpre hb cf h.2
    simp only [chkSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h.1
    have hu' := lookup_spec hpre hu
    rw [hu, Option.getD_some, hu', natCast_shiftVal (hb p.1)]
    ring

@[simp] theorem FCls.rz_fst (cl : FCls) : cl.rz.1 = cl.root := rfl

@[simp] theorem FCls.rz_snd (cl : FCls) : cl.rz.2 = cl.size := rfl

theorem wsumN_cons' (F : ℕ → ℕ) (p : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    wsumN F (p :: l) = p.2 * F p.1 + wsumN F l := rfl

theorem wsumN_le_mul {F : ℕ → ℕ} {C : ℕ} :
    ∀ cls : List (ℕ × ℕ), (∀ cz ∈ cls, F cz.1 ≤ C) → wsumN F cls ≤ C * wsumN (fun _ => 1) cls
  | [], _ => le_rfl
  | (r, z) :: cls, h => by
    simp only [List.mem_cons, forall_eq_or_imp] at h
    have ih := wsumN_le_mul cls h.2
    simp only [wsumN, mul_one, Nat.mul_add]
    have : z * F r ≤ C * z := by rw [mul_comm]; exact Nat.mul_le_mul_right z h.1
    omega

theorem testBit_tabRow {C tab u w : ℕ} (h : tab.testBit (u * (C + 1) + w) = true) (hw : w ≤ C) :
    (tabRow C tab u).testBit w = true := by
  unfold tabRow
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, h]
  simp only [Bool.and_true, decide_eq_true_eq]
  omega

theorem mem_optsOf {C tab u w : ℕ} (h : tab.testBit (u * (C + 1) + w) = true) (hw : w ≤ C)
    (hu : u ≤ 2 * C) : ∃ ws, (u, ws) ∈ optsOf C tab ∧ w ∈ ws := by
  have hw' : w ∈ (List.range (C + 1)).filter fun w => (tabRow C tab u).testBit w :=
    List.mem_filter.2 ⟨List.mem_range.2 (by omega), testBit_tabRow h hw⟩
  refine ⟨_, List.mem_filter.2 ⟨List.mem_map.2 ⟨u, List.mem_range.2 (by omega), rfl⟩, ?_⟩, hw'⟩
  simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff]
  exact List.ne_nil_of_mem hw'

/-- `fSearch` is sound: a choice `τ` (weights `ω`) on the classes that meets the demands, the
tables and the checks is killed at some shift or passes `next`. -/
theorem fSearch_sound {Ws : List (List (List ℕ))} {C QN k ST : ℕ} {T : ℤ} {Z : List ℤ}
    {next : List (ℕ × ℕ) → Bool} (τ : ℕ → ℤ) (ω : ℕ → ℕ) (hτ : ∀ r, |τ r| ≤ C) :
    ∀ (cls : List FCls) (rem : ℕ) (pre : List (ℕ × ℕ)) (su sq acc B : ℕ),
      fSearch Ws C QN k ST T Z next cls rem pre su sq acc = true →
      rem = wsumN (fun _ => 1) (cls.map FCls.rz) →
      (∀ cl ∈ cls, cl.tab.testBit (shiftVal C (τ cl.root) * (C + 1) + ω cl.root) = true ∧
        ω cl.root ≤ C ∧ cl.opts = optsOf C cl.tab) →
      (∀ cl ∈ cls, ∀ ch ∈ cl.chks, (ch.2.map fun p => (p.2 : ℤ) * τ p.1).sum = Z.getD ch.1 0) →
      (∀ p ∈ pre, p.2 = shiftVal C (τ p.1)) →
      su + wsumN (fun r => shiftVal C (τ r)) (cls.map FCls.rz) = ST →
      sq + wsumN (fun r => (τ r).natAbs * (τ r).natAbs) (cls.map FCls.rz) = QN →
      acc.testBit B = true → B + wsumN ω (cls.map FCls.rz) = k →
      leafKilledN Ws T C ((pre.reverse ++ cls.map fun cl => (cl.root, shiftVal C (τ cl.root))).map
          Prod.snd) = true ∨
        next ((cls.map fun cl => (cl.root, shiftVal C (τ cl.root))).reverse ++ pre) = true
  | [], _, pre, su, sq, acc, B, h, _, _, _, _, hs, hq, hacc, hB => by
    simp only [List.map_nil, wsumN, add_zero] at hs hq hB
    subst hs hq hB
    simp only [fSearch, Nat.beq_refl, Bool.true_and, hacc, Bool.not_true, Bool.false_or,
      Bool.or_eq_true] at h
    simpa using h
  | cl :: cls, rem, pre, su, sq, acc, B, h, hr, htab, hchk, hpre, hs, hq, hacc, hB => by
    simp only [List.mem_cons, forall_eq_or_imp] at htab hchk
    simp only [List.map_cons, wsumN_cons', FCls.rz_fst, FCls.rz_snd, mul_one] at hr hs hq hB
    simp only [fSearch_cons, List.all_eq_true] at h
    set r := cl.root
    set z := cl.size
    have hc : ∀ cz ∈ cls.map FCls.rz, |τ cz.1| ≤ C := fun cz _ => hτ _
    have hnd := ndist_shiftVal (hτ r)
    have hu2 := shiftVal_le (hτ r)
    have hW := wsumN_shift_le τ _ hc
    have hcs := rest_cs τ _ hc
    have hR : rem - z = wsumN (fun _ => 1) (cls.map FCls.rz) := by omega
    have e1 : ST - (su + z * shiftVal C (τ r)) =
        wsumN (fun r => shiftVal C (τ r)) (cls.map FCls.rz) := by omega
    have e2 : QN - (sq + z * ((τ r).natAbs * (τ r).natAbs)) =
        wsumN (fun r => (τ r).natAbs * (τ r).natAbs) (cls.map FCls.rz) := by omega
    have hkeep : keepN C QN ST z rem su sq (shiftVal C (τ r)) = true := by
      simp only [keepN_eq, Bool.and_eq_true, Nat.ble_eq, hnd, hR, e1, e2]
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, hcs⟩
    obtain ⟨ws, hws, hwm⟩ := mem_optsOf htab.1.1 htab.1.2.1 hu2
    rw [← htab.1.2.2] at hws
    -- the knapsack keeps the true weight
    have hrest : wsumN ω (cls.map FCls.rz) ≤ C * wsumN (fun _ => 1) (cls.map FCls.rz) :=
      wsumN_le_mul _ fun cz hcz => by
        obtain ⟨cl', hcl', rfl⟩ := List.mem_map.1 hcz
        exact (htab.2 cl' hcl').2.1
    have hacc' : (accL k C (rem - z) z ws acc).testBit (B + z * ω r) = true :=
      testBit_accL hacc hwm (by omega) (by rw [hR]; omega)
    have hne : (accL k C (rem - z) z ws acc == 0) = false := by
      rw [beq_eq_false_iff_ne]
      rintro h0
      rw [h0, Nat.zero_testBit] at hacc'
      exact absurd hacc' (by simp)
    have hpre' : ∀ p ∈ (r, shiftVal C (τ r)) :: pre, p.2 = shiftVal C (τ p.1) := by
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · rfl
      · exact hpre p hp
    have hchkOK : (cl.chks.all (chkOK C Z ((r, shiftVal C (τ r)) :: pre))) = true := by
      rw [List.all_eq_true]
      intro ch hch
      unfold chkOK
      by_cases hall : (ch.2.all fun p => (((r, shiftVal C (τ r)) :: pre).lookup p.1).isSome) = true
      · rw [chkSum_eq hpre' hτ _ hall, htab.1 |> fun _ => hchk.1 ch hch]
        simp
      · simp [hall]
    have hx := h _ hws
    simp only at hx
    rw [hkeep, hne, hchkOK] at hx
    simp only [Bool.not_true, Bool.false_or] at hx
    have ih := fSearch_sound τ ω hτ cls _ _ _ _ _ _ hx hR htab.2 hchk.2 hpre' (by omega)
      (by rw [hnd]; omega) hacc' (by omega)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.map_cons,
      List.map_reverse, List.reverse_append, List.cons_append, List.nil_append] using ih

/-! ### F1 tables -/

/-- One piece more, of size `b`: value `d ∈ {−1, 0, 1}` moves the index by `d b W + |d| b`. -/
def tabStep (W G b : ℕ) : ℕ :=
  G ||| shiftZ G ((b * W + b : ℕ) : ℤ) ||| shiftZ G (-((b * W : ℕ) : ℤ) + (b : ℤ))

/-- The points `< v` over `r`. -/
def coset (v : ℕ) (kI : ℕ → ℕ) (r : ℕ) : List ℕ := (List.range v).filter fun i => kI i == r

/-- The labels of the `t`-cycles of `G` meeting the coset over `r`. -/
def pieceLabs (v : ℕ) (labG kI : ℕ → ℕ) (r : ℕ) : List ℕ := ((coset v kI r).map labG).dedup

/-- The size of the piece with label `l`. -/
def pieceSize (v : ℕ) (labG kI : ℕ → ℕ) (r l : ℕ) : ℕ :=
  ((coset v kI r).filter fun i => labG i == l).length

/-- The F1 table of the coset over `r` (fibres of size `C`): bit `(y + C)(C + 1) + w` for every
signed sum `y` and matching unsigned sum `w` of piece sizes. -/
def fTab (v C : ℕ) (labG kI : ℕ → ℕ) (r : ℕ) : ℕ :=
  ((pieceLabs v labG kI r).map (pieceSize v labG kI r)).foldl (tabStep (C + 1))
    (1 <<< (C * (C + 1)))

theorem bitAt_tabStep {W G b : ℕ} {z d : ℤ} (h : BitAt G z) (hd : d = -1 ∨ d = 0 ∨ d = 1)
    (h0 : 0 ≤ z + d * (b * W : ℕ) + (d.natAbs * b : ℕ)) :
    BitAt (tabStep W G b) (z + d * (b * W : ℕ) + (d.natAbs * b : ℕ)) := by
  unfold tabStep
  rcases hd with rfl | rfl | rfl
  · refine bitAt_or_right ?_
    have := bitAt_shiftZ h (δ := -((b * W : ℕ) : ℤ) + (b : ℤ)) (by push_cast at h0 ⊢; linarith)
    convert this using 1
    push_cast
    ring
  · simpa using bitAt_or_left (b := shiftZ G (-((b * W : ℕ) : ℤ) + (b : ℤ)))
      (bitAt_or_left (b := shiftZ G ((b * W + b : ℕ) : ℤ)) h)
  · refine bitAt_or_left (bitAt_or_right ?_)
    have := bitAt_shiftZ h (δ := ((b * W + b : ℕ) : ℤ)) (by push_cast at h0 ⊢; linarith)
    convert this using 1
    push_cast
    ring

theorem bitAt_tab_aux (W : ℕ) (d : ℕ → ℤ) (cnt : ℕ → ℕ) (O : ℤ) :
    ∀ (kp : List ℕ) (G : ℕ) (y0 : ℤ) (w0 : ℕ), (∀ l ∈ kp, d l = -1 ∨ d l = 0 ∨ d l = 1) →
      BitAt G ((y0 + O) * W + w0) → (((kp.map cnt).sum : ℕ) : ℤ) ≤ y0 + O →
      BitAt ((kp.map cnt).foldl (tabStep W) G)
        ((y0 + (kp.map fun l => d l * (cnt l : ℤ)).sum + O) * W +
          ((w0 + (kp.map fun l => (d l).natAbs * cnt l).sum : ℕ) : ℤ))
  | [], G, y0, w0, _, h, _ => by simpa using h
  | l :: kp, G, y0, w0, hd, h, hO => by
    simp only [List.map_cons, List.sum_cons, Nat.cast_add] at hO ⊢
    have hrest : (0 : ℤ) ≤ (((kp.map cnt).sum : ℕ) : ℤ) := by positivity
    have hdl := hd l List.mem_cons_self
    have hc0 : (0 : ℤ) ≤ (cnt l : ℤ) := by positivity
    have hy1 : (((kp.map cnt).sum : ℕ) : ℤ) ≤ y0 + d l * cnt l + O := by
      rcases hdl with h1 | h1 | h1 <;> rw [h1] <;> linarith
    have hW : (0 : ℤ) ≤ W := by positivity
    have hnn : 0 ≤ (y0 + d l * cnt l + O) * W + (((w0 + (d l).natAbs * cnt l) : ℕ) : ℤ) :=
      add_nonneg (mul_nonneg (by linarith) hW) (by positivity)
    have h1 := bitAt_tabStep (W := W) (b := cnt l) h hdl (by
      convert hnn using 1
      push_cast
      ring)
    have h1' : BitAt (tabStep W G (cnt l))
        ((y0 + d l * cnt l + O) * W + (((w0 + (d l).natAbs * cnt l) : ℕ) : ℤ)) := by
      convert h1 using 1
      push_cast
      ring
    have ih := bitAt_tab_aux W d cnt O kp _ _ _
      (fun l' hl' => hd l' (List.mem_cons_of_mem _ hl')) h1' hy1
    simp only [List.foldl_cons]
    convert ih using 1
    push_cast
    ring

theorem sum_coset {M : Type} [AddCommMonoid M] (v : ℕ) (kI : ℕ → ℕ) (r : ℕ) (f : ℕ → M) :
    ∑ i ∈ (Finset.range v).filter (fun i => kI i = r), f i = ((coset v kI r).map f).sum := by
  have hnd : (coset v kI r).Nodup := List.nodup_range.filter _
  rw [← List.sum_toFinset _ hnd]
  congr 1
  ext i
  simp [coset]

theorem sum_pieces {M : Type} [AddCommMonoid M] {v : ℕ} {labG kI : ℕ → ℕ} {r : ℕ} {f : ℕ → M}
    (hf : ∀ i < v, f i = f (labG i)) :
    ((coset v kI r).map f).sum =
      ((pieceLabs v labG kI r).map fun l => pieceSize v labG kI r l • f l).sum := by
  rw [← sum_split labG f (List.nodup_dedup _) (L := coset v kI r) fun x hx =>
    List.mem_dedup.2 (List.mem_map_of_mem hx)]
  refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
  rw [sum_map_const (c := f l) fun i hi => by
    obtain ⟨hi, hl⟩ := List.mem_filter.1 hi
    have hiv : i < v := List.mem_range.1 (List.mem_filter.1 hi).1
    rw [hf i hiv, (beq_iff_eq.1 hl)]]
  rfl

/-- F1: for `F` constant on the labelled cycles, the coset sum and weight over `r` (`C` points)
give a set bit of the table. -/
theorem testBit_fTab {v C : ℕ} {labG kI : ℕ → ℕ} {F : ℕ → ℤ} {r : ℕ}
    (hF : ∀ i < v, F i = -1 ∨ F i = 0 ∨ F i = 1) (hlab : ∀ i < v, F i = F (labG i))
    (hlabv : ∀ i < v, labG i < v)
    (hc : ((Finset.range v).filter (fun i => kI i = r)).card = C) :
    (fTab v C labG kI r).testBit (shiftVal C (Yi v kI F r) * (C + 1) + Wi v kI F r) = true ∧
      Wi v kI F r ≤ C ∧ |Yi v kI F r| ≤ C := by
  set kp := pieceLabs v labG kI r
  set cnt := pieceSize v labG kI r
  have hY : Yi v kI F r = (kp.map fun l => F l * (cnt l : ℤ)).sum := by
    rw [Yi, sum_coset, sum_pieces hlab]
    exact congrArg List.sum (List.map_congr_left fun l _ => by rw [nsmul_eq_mul, mul_comm])
  have hW : Wi v kI F r = (kp.map fun l => (F l).natAbs * cnt l).sum := by
    rw [Wi, sum_coset, sum_pieces (labG := labG) (kI := kI) (r := r) (f := fun i => (F i).natAbs)
      fun i hi => by rw [hlab i hi]]
    exact congrArg List.sum (List.map_congr_left fun l _ => by rw [smul_eq_mul, mul_comm])
  have hC : (kp.map cnt).sum = C := by
    have h1 := sum_pieces (v := v) (labG := labG) (kI := kI) (r := r) (f := fun _ => (1 : ℕ))
      fun _ _ => rfl
    rw [← sum_coset (f := fun _ => (1 : ℕ)), Finset.sum_const, smul_eq_mul, mul_one, hc] at h1
    rw [h1]
    exact congrArg List.sum (List.map_congr_left fun l _ => by rw [smul_eq_mul, mul_one])
  have hd : ∀ l ∈ kp, F l = -1 ∨ F l = 0 ∨ F l = 1 := by
    intro l hl
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hl)
    have hiv : i < v := List.mem_range.1 (List.mem_filter.1 hi).1
    exact hF _ (hlabv i hiv)
  have hbd : ∀ (l : List ℕ), (∀ x ∈ l, F x = -1 ∨ F x = 0 ∨ F x = 1) →
      |(l.map fun x => F x * (cnt x : ℤ)).sum| ≤ (((l.map cnt).sum : ℕ) : ℤ) ∧
        (l.map fun x => (F x).natAbs * cnt x).sum ≤ (l.map cnt).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro h
      obtain ⟨ih1, ih2⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      have hx : |F x * (cnt x : ℤ)| ≤ cnt x ∧ (F x).natAbs * cnt x ≤ cnt x := by
        rcases h x List.mem_cons_self with e | e | e <;> simp [e]
      exact ⟨(abs_add_le _ _).trans (by linarith [hx.1]), by have := hx.2; omega⟩
  obtain ⟨hb1, hb2⟩ := hbd kp hd
  rw [hC] at hb1 hb2
  rw [← hY] at hb1
  rw [← hW] at hb2
  refine ⟨?_, hb2, hb1⟩
  have h0 : BitAt (1 <<< (C * (C + 1))) ((0 + (C : ℤ)) * ((C + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ)) := by
    have := bitAt_one_shift (C * (C + 1))
    convert this using 1
    push_cast
    ring
  have h1 := bitAt_tab_aux (C + 1) F cnt C kp _ 0 0 hd h0 (by rw [hC]; simp)
  rw [zero_add, zero_add, ← hY, ← hW] at h1
  have e : (Yi v kI F r + C) * ((C + 1 : ℕ) : ℤ) + ((Wi v kI F r : ℕ) : ℤ) =
      ((shiftVal C (Yi v kI F r) * (C + 1) + Wi v kI F r : ℕ) : ℤ) := by
    push_cast
    rw [natCast_shiftVal hb1]
  rw [e] at h1
  have h2 := h1.2
  rw [Int.toNat_natCast] at h2
  exact h2


/-! ### One level -/

/-- The roots of the fibre over the coarse point `h'`, with their counts (zeros dropped). -/
def coefs (NH : ℕ) (labH kP : ℕ → ℕ) (roots : List ℕ) (h' : ℕ) : List (ℕ × ℕ) :=
  (roots.map fun r => (r, countTo (fun h => kP h == h' && labH h == r) NH)).filter (·.2 != 0)

/-- The last root of a check (the class after which it is decided). -/
def lastRoot (cf : List (ℕ × ℕ)) : ℕ := (cf.getLast?.map Prod.fst).getD 0

/-- The classes with their tables and the checks they decide. -/
def mkCls (v C : ℕ) (labG kI : ℕ → ℕ) (chs : List (ℕ × List (ℕ × ℕ))) (cls : List (ℕ × ℕ)) :
    List FCls :=
  cls.map fun cz => ⟨cz.1, cz.2, fTab v C labG kI cz.1, optsOf C (fTab v C labG kI cz.1),
    chs.filter fun ch => lastRoot ch.2 == cz.1⟩

/-- The classes of level `H` (`NH` points, `t`-cycles), over `G` (`v` points, cycle labels
`labG`, projection `kI`) and the coarse level (`NP` points, projection `kP`). -/
def lvlCls (v C : ℕ) (labG kI : ℕ → ℕ) (NH : ℕ) (addH : ℕ → ℕ → ℕ) (t : ℕ) (kP : ℕ → ℕ)
    (NP : ℕ) : List FCls :=
  mkCls v C labG kI ((List.range NP).map fun h' =>
    (h', coefs NH (cycLab NH addH t) kP ((sortedCls NH addH t).map Prod.fst) h'))
    (sortedCls NH addH t)

/-- The image a leaf hands to the next level: `u − C` at the root of each point's class. -/
def vecOf (NH C : ℕ) (labH : ℕ → ℕ) (pre : List (ℕ × ℕ)) : List ℤ :=
  (List.range NH).map fun h => (((pre.lookup (labH h)).getD 0 : ℕ) : ℤ) - C

theorem mkCls_rz (v C : ℕ) (labG kI : ℕ → ℕ) (chs : List (ℕ × List (ℕ × ℕ)))
    (cls : List (ℕ × ℕ)) : (mkCls v C labG kI chs cls).map FCls.rz = cls := by
  simp [mkCls, FCls.rz, Function.comp_def]

theorem sum_filter_ne_zero {g : ℕ × ℕ → ℤ} (hg : ∀ p, p.2 = 0 → g p = 0) :
    ∀ l : List (ℕ × ℕ), ((l.filter (·.2 != 0)).map g).sum = (l.map g).sum
  | [] => rfl
  | p :: l => by
    by_cases hp : p.2 = 0
    · simp [hp, hg p hp, sum_filter_ne_zero hg l]
    · simp [hp, sum_filter_ne_zero hg l]

/-- A check's sum is the fibre sum over the coarse point. -/
theorem sum_coefs {NH : ℕ} {labH kP : ℕ → ℕ} {roots : List ℕ} (hnd : roots.Nodup)
    (hr : ∀ h < NH, labH h ∈ roots) {f : ℕ → ℤ} (hf : ∀ h < NH, f h = f (labH h)) (h' : ℕ) :
    ((coefs NH labH kP roots h').map fun p => (p.2 : ℤ) * f p.1).sum =
      ∑ h ∈ (Finset.range NH).filter (fun h => kP h = h'), f h := by
  rw [coefs, sum_filter_ne_zero (fun p hp => by simp [hp]), List.map_map, ← List.sum_toFinset _ hnd]
  have hmaps : ∀ h ∈ (Finset.range NH).filter (fun h => kP h = h'), labH h ∈ roots.toFinset :=
    fun h hh => List.mem_toFinset.2 (hr h (Finset.mem_range.1 (Finset.mem_filter.1 hh).1))
  rw [Finset.sum_congr rfl fun h hh => hf h (Finset.mem_range.1 (Finset.mem_filter.1 hh).1),
    ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Function.comp_apply]
  rw [Finset.sum_congr rfl fun h hh => by rw [(Finset.mem_filter.1 hh).2], Finset.sum_const,
    nsmul_eq_mul, countTo_eq, Finset.filter_filter]
  congr 3


theorem lookup_isSome_of_mem {β : Type} {r : ℕ} :
    ∀ {pre : List (ℕ × β)}, r ∈ pre.map Prod.fst → (pre.lookup r).isSome = true
  | [], h => by simp at h
  | p :: pre, h => by
    rw [List.lookup_cons]
    split
    · rfl
    · rename_i hb
      rcases List.mem_cons.1 h with e | h
      · simp [e] at hb
      · exact lookup_isSome_of_mem h

/-- One level on the numbers: if `fSearch` holds on the classes of `H`, the true coset sums `Yi`
and weights `Wi` of `F` (constant on the labelled cycles of `G`) pass `next` at their leaf, and
the image handed on is `Yi`. -/
theorem lvl_sound {v C QN k ST NH NP t : ℕ} {T : ℤ} {labG kI kP : ℕ → ℕ}
    {addH : ℕ → ℕ → ℕ} {Z : List ℤ} {next : List (ℕ × ℕ) → Bool} {F : ℕ → ℤ}
    (hl : cycLabelsOK NH addH t = true)
    (hs : fSearch (shiftWs NH addH t) C QN k ST T Z next (lvlCls v C labG kI NH addH t kP NP) NH
      [] 0 0 1 = true)
    (hF : ∀ i < v, F i = -1 ∨ F i = 0 ∨ F i = 1) (hlabG : ∀ i < v, F i = F (labG i))
    (hlabGv : ∀ i < v, labG i < v)
    (hc : ∀ h < NH, ((Finset.range v).filter (fun i => kI i = h)).card = C)
    (hkI : ∀ i < v, kI i < NH)
    (hinv : ∀ h < NH, Yi v kI F (mulIdx addH h t t) = Yi v kI F h)
    (hinvW : ∀ h < NH, Wi v kI F (mulIdx addH h t t) = Wi v kI F h)
    (hsum : ∑ h ∈ Finset.range NH, Yi v kI F h + C * NH = ST)
    (hsq : ∑ h ∈ Finset.range NH, Yi v kI F h * Yi v kI F h = QN)
    (hk : ∑ h ∈ Finset.range NH, Wi v kI F h = k)
    (hadd : ∀ y g, y < NH → g < NH → addH y g < NH)
    (hcorr : ∀ g, 0 < g → g < NH →
      ∑ y ∈ Finset.range NH, Yi v kI F y * Yi v kI F (addH y g) = T)
    (hZ : ∀ h' < NP, Z.getD h' 0 =
      ∑ h ∈ (Finset.range NH).filter (fun h => kP h = h'), Yi v kI F h) :
    next (((lvlCls v C labG kI NH addH t kP NP).map fun cl =>
      (cl.root, shiftVal C (Yi v kI F cl.root))).reverse) = true ∧
    ∀ h < NH, (vecOf NH C (cycLab NH addH t) (((lvlCls v C labG kI NH addH t kP NP).map fun cl =>
      (cl.root, shiftVal C (Yi v kI F cl.root))).reverse)).getD h 0 = Yi v kI F h := by
  set f := Yi v kI F with hfdef
  set ω := Wi v kI F with hωdef
  have hlab := labelsOK_spec (f := f) hl hinv
  have hlabW := labelsOK_spec (f := fun h => (ω h : ℤ)) hl fun h hh => by
    simp only [hinvW h hh]
  have hperm : (sortedCls NH addH t).Perm (classes NH (cycLab NH addH t) (cycDist NH addH t)) :=
    perm_sortBySize _
  have hw (F' : ℕ → ℤ) (hF' : ∀ y < NH, F' y = F' (cycLab NH addH t y)) :
      wsum F' (sortedCls NH addH t) = ∑ y ∈ Finset.range NH, F' y := by
    rw [wsum_perm _ hperm]
    exact (sum_range_eq_wsum (f := F') (fun y hy => ⟨(hlab y hy).1,
      (hlab y hy).2.1, hF' y hy⟩) fun x => x).symm
  have hkeys : (classes NH (cycLab NH addH t) (cycDist NH addH t)).map Prod.fst =
      roots NH (cycDist NH addH t) := by
    simp [classes, List.map_map, Function.comp_def]
  have hrs : ((sortedCls NH addH t).map Prod.fst).Perm (roots NH (cycDist NH addH t)) := by
    rw [← hkeys]
    exact hperm.map Prod.fst
  have hnodup : ((sortedCls NH addH t).map Prod.fst).Nodup :=
    hrs.nodup_iff.2 (List.nodup_range.filter _)
  have hroot : ∀ y < NH, cycLab NH addH t y ∈ (sortedCls NH addH t).map Prod.fst := fun y hy =>
    hrs.mem_iff.2 (by
      simp only [roots, List.mem_filter, List.mem_range, beq_iff_eq]
      exact ⟨(hlab y hy).1, (hlab y hy).2.1⟩)
  have hlt : ∀ cz ∈ sortedCls NH addH t, cz.1 < NH := fun cz hcz => by
    have h := hrs.mem_iff.1 (List.mem_map_of_mem (f := Prod.fst) hcz)
    simp only [roots, List.mem_filter, List.mem_range] at h
    exact h.1
  -- F1 at every point of `H`, and `0` beyond
  have hzero : ∀ h, NH ≤ h → f h = 0 := by
    intro h hh
    have e : (Finset.range v).filter (fun i => kI i = h) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun i hi => by
        have := hkI i (Finset.mem_range.1 hi)
        omega
    simp [hfdef, Yi, e]
  have hF1 : ∀ h < NH, (fTab v C labG kI h).testBit (shiftVal C (f h) * (C + 1) + ω h) = true ∧
      ω h ≤ C ∧ |f h| ≤ C := fun h hh => testBit_fTab hF hlabG hlabGv (hc h hh)
  have hτ : ∀ r, |f r| ≤ C := fun r => by
    rcases lt_or_ge r NH with hr | hr
    · exact (hF1 r hr).2.2
    · rw [hzero r hr]
      simp
  -- the class list
  set cls := lvlCls v C labG kI NH addH t kP NP with hcls
  have hrz : cls.map FCls.rz = sortedCls NH addH t := mkCls_rz _ _ _ _ _ _
  have hmem : ∀ cl ∈ cls, cl.root < NH ∧ cl.tab = fTab v C labG kI cl.root ∧
      cl.opts = optsOf C cl.tab ∧
      ∀ ch ∈ cl.chks, ch.1 < NP ∧ ch.2 = coefs NH (cycLab NH addH t) kP
        ((sortedCls NH addH t).map Prod.fst) ch.1 := by
    intro cl hcl
    obtain ⟨cz, hcz, rfl⟩ := List.mem_map.1 hcl
    refine ⟨hlt cz hcz, rfl, rfl, fun ch hch => ?_⟩
    obtain ⟨h', hh', rfl⟩ := List.mem_map.1 (List.mem_filter.1 hch).1
    exact ⟨List.mem_range.1 hh', rfl⟩
  have hv1 : wsum (fun _ => 1) (sortedCls NH addH t) = NH := by
    rw [hw (fun _ => 1) fun _ _ => rfl]
    simp
  have hrem : NH = wsumN (fun _ => 1) (cls.map FCls.rz) := by
    rw [hrz]
    exact_mod_cast ((natCast_wsumN_one _).trans hv1).symm
  have hb' : ∀ cz ∈ sortedCls NH addH t, |f cz.1| ≤ C := fun cz _ => hτ _
  have hsu : 0 + wsumN (fun r => shiftVal C (f r)) (cls.map FCls.rz) = ST := by
    rw [zero_add, hrz]
    have e : (wsumN (fun r => shiftVal C (f r)) (sortedCls NH addH t) : ℤ) = ST := by
      rw [natCast_wsumN_shift f _ hb', hv1, ← hsum, hw f fun y hy => (hlab y hy).2.2]
    exact_mod_cast e
  have hsqN : 0 + wsumN (fun r => (f r).natAbs * (f r).natAbs) (cls.map FCls.rz) = QN := by
    rw [zero_add, hrz]
    have e : (wsumN (fun r => (f r).natAbs * (f r).natAbs) (sortedCls NH addH t) : ℤ) = QN := by
      rw [natCast_wsumN_sq, ← hsq]
      exact hw (fun x => f x * f x) fun y hy => by rw [← (hlab y hy).2.2]
    exact_mod_cast e
  have hkN : 0 + wsumN ω (cls.map FCls.rz) = k := by
    rw [zero_add, hrz]
    have e : (wsumN ω (sortedCls NH addH t) : ℤ) = k := by
      rw [natCast_wsumN, hw (fun x => (ω x : ℤ)) fun y hy => (hlabW y hy).2.2]
      exact_mod_cast hk
    exact_mod_cast e
  have hchk : ∀ cl ∈ cls, ∀ ch ∈ cl.chks,
      (ch.2.map fun p => (p.2 : ℤ) * f p.1).sum = Z.getD ch.1 0 := by
    intro cl hcl ch hch
    obtain ⟨-, -, -, hch'⟩ := hmem cl hcl
    obtain ⟨hlt', he⟩ := hch' ch hch
    rw [he, sum_coefs hnodup hroot (fun h hh => (hlab h hh).2.2), hZ _ hlt']
  have key := fSearch_sound (Ws := shiftWs NH addH t) (T := T) (Z := Z) (next := next) f ω hτ
    cls NH [] 0 0 1 0 hs hrem (fun cl hcl => by
      obtain ⟨hr, ht, ho, -⟩ := hmem cl hcl
      rw [ht] at ho ⊢
      exact ⟨(hF1 _ hr).1, (hF1 _ hr).2.1, ho⟩) hchk (by simp) hsu hsqN (by decide) hkN
  simp only [List.append_nil, List.reverse_nil, List.nil_append] at key
  -- the true pre lists every root with its value
  have hpre : ∀ p ∈ ((cls.map fun cl => (cl.root, shiftVal C (f cl.root))).reverse),
      p.2 = shiftVal C (f p.1) := by
    intro p hp
    obtain ⟨cl, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
    rfl
  have hvec : ∀ h < NH, (vecOf NH C (cycLab NH addH t)
      ((cls.map fun cl => (cl.root, shiftVal C (f cl.root))).reverse)).getD h 0 = f h := by
    intro h hh
    have hin : cycLab NH addH t h ∈
        ((cls.map fun cl => (cl.root, shiftVal C (f cl.root))).reverse).map Prod.fst := by
      rw [List.map_reverse, List.map_map, List.mem_reverse]
      have : (cls.map (Prod.fst ∘ fun cl => (cl.root, shiftVal C (f cl.root)))) =
          (sortedCls NH addH t).map Prod.fst := by
        rw [← hrz, List.map_map]
        rfl
      rw [this]
      exact hroot h hh
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (lookup_isSome_of_mem hin)
    rw [vecOf, List.getD_eq_getElem _ _ (by simpa using hh), List.getElem_map, List.getElem_range,
      hu, Option.getD_some, lookup_spec hpre hu, natCast_shiftVal (hτ _), ← (hlab h hh).2.2]
    ring
  refine ⟨?_, hvec⟩
  rcases key with hk' | hk'
  · exfalso
    have hk2 := leafKilled_of_leafKilledN hk'
    have hsl : unshift C ((cls.map fun cl => (cl.root, shiftVal C (f cl.root))).map Prod.snd) =
        ((sortedCls NH addH t).map Prod.fst).map f := by
      rw [← hrz]
      simp only [unshift, List.map_map]
      refine List.map_congr_left fun cl _ => ?_
      simp only [Function.comp_apply, FCls.rz_fst]
      rw [natCast_shiftVal (hτ _)]
      ring
    rw [hsl] at hk2
    simp only [leafKilled, shiftWs, List.any_eq_true, List.mem_map, bne_iff_ne, ne_eq] at hk2
    obtain ⟨_, ⟨g, hgm, rfl⟩, hne⟩ := hk2
    have hgv : g < NH ∧ g ≠ 0 := by
      simp only [roots, List.mem_filter, List.mem_range, bne_iff_ne, ne_eq] at hgm
      exact ⟨hgm.1.1, hgm.2⟩
    apply hne
    rw [corrW_weights hnodup hroot (fun y hy => hroot _ (hadd y g hy hgv.1)) f,
      ← hcorr g (Nat.pos_of_ne_zero hgv.2) hgv.1]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_range] at hy
    rw [← (hlab y hy).2.2, ← (hlab _ (hadd y g hy hgv.1)).2.2]
  · exact hk'

/-! ### On the groups -/

section Group

variable {G H P : Type} [AddCommGroup G] [Fintype G] [Indexed G] [AddCommGroup H] [Fintype H]
  [Indexed H] [AddCommGroup P] [Indexed P]

/-- `D` on `Indexed`'s numbers (`0` beyond). -/
def idxF (D : G → SignType) (i : ℕ) : ℤ :=
  if hi : i < Indexed.size G then (D (Indexed.equiv.symm ⟨i, hi⟩) : ℤ) else 0

omit [Fintype G] in
theorem idxF_equiv (D : G → SignType) (x : G) : idxF D (Indexed.equiv x) = D x := by
  simp [idxF]

omit [Fintype H] in
theorem sum_filter_idx [DecidableEq H] {M : Type} [AddCommMonoid M] {kI : ℕ → ℕ} (ρ : G →+ H)
    (hkI : ∀ x : G, kI (Indexed.equiv x) = (Indexed.equiv (ρ x) : ℕ)) (f : ℕ → M) (y : H) :
    ∑ i ∈ (Finset.range (Indexed.size G)).filter (fun i => kI i = Indexed.equiv y), f i =
      ∑ x ∈ Finset.univ.filter (fun x => ρ x = y), f (Indexed.equiv x) := by
  classical
  rw [Finset.sum_filter, ← sum_univ_equiv (G := G)
    (fun i => if kI i = Indexed.equiv y then f i else 0), Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [hkI, val_equiv_inj]

/-- The facts one level needs, for an SDS `D` fixed by `t` with `Σ D = s`, along `ρ : G → H`
(fibres of size `C`) and `κ : H → P`, on the numbers (`kI`, `kP`, `kQ` the maps `ρ`, `κ`,
`κ ∘ ρ`). -/
theorem level_facts {k : ℕ} {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D) {t : ℕ}
    (hfix : ∀ x, D (t • x) = D x) (htG : Function.Bijective fun x : G => t • x)
    (htH : Function.Injective fun x : H => t • x) (ρ : G →+ H) (hρ : Function.Surjective ρ)
    (κ : H →+ P) {kI kP kQ : ℕ → ℕ}
    (hkI : ∀ x : G, kI (Indexed.equiv x) = (Indexed.equiv (ρ x) : ℕ))
    (hkP : ∀ h : H, kP (Indexed.equiv h) = (Indexed.equiv (κ h) : ℕ))
    (hkQ : ∀ x : G, kQ (Indexed.equiv x) = (Indexed.equiv (κ (ρ x)) : ℕ)) {C : ℕ}
    (hcard : Fintype.card G = C * Fintype.card H) :
    (∀ h < Indexed.size H,
      ((Finset.range (Indexed.size G)).filter (fun i => kI i = h)).card = C) ∧
    (∀ i < Indexed.size G, kI i < Indexed.size H) ∧
    (∀ h < Indexed.size H, Yi (Indexed.size G) kI (idxF D) (mulIdx (Indexed.addIdx H) h t t) =
      Yi (Indexed.size G) kI (idxF D) h) ∧
    (∀ h < Indexed.size H, Wi (Indexed.size G) kI (idxF D) (mulIdx (Indexed.addIdx H) h t t) =
      Wi (Indexed.size G) kI (idxF D) h) ∧
    (∑ h ∈ Finset.range (Indexed.size H), Yi (Indexed.size G) kI (idxF D) h = ∑ x, (D x : ℤ)) ∧
    (∑ h ∈ Finset.range (Indexed.size H),
      Yi (Indexed.size G) kI (idxF D) h * Yi (Indexed.size G) kI (idxF D) h =
        k + lam * ((C : ℤ) - 1)) ∧
    (∑ h ∈ Finset.range (Indexed.size H), Wi (Indexed.size G) kI (idxF D) h = k) ∧
    (∀ y g, y < Indexed.size H → g < Indexed.size H → Indexed.addIdx H y g < Indexed.size H) ∧
    (∀ g, 0 < g → g < Indexed.size H → ∑ y ∈ Finset.range (Indexed.size H),
      Yi (Indexed.size G) kI (idxF D) y *
        Yi (Indexed.size G) kI (idxF D) (Indexed.addIdx H y g) = lam * C) ∧
    (∀ h' < Indexed.size P, Yi (Indexed.size G) kQ (idxF D) h' =
      ∑ h ∈ (Finset.range (Indexed.size H)).filter (fun h => kP h = h'),
        Yi (Indexed.size G) kI (idxF D) h) := by
  classical
  have hYi : ∀ y : H, Yi (Indexed.size G) kI (idxF D) (Indexed.equiv y) = contract ρ D y := by
    intro y
    rw [Yi, sum_filter_idx ρ hkI]
    simp only [idxF_equiv, contract]
  have hWi : ∀ y : H, Wi (Indexed.size G) kI (idxF D) (Indexed.equiv y) =
      ∑ x ∈ Finset.univ.filter (fun x => ρ x = y), (D x : ℤ).natAbs := by
    intro y
    rw [Wi, sum_filter_idx ρ hkI]
    simp only [idxF_equiv]
  have hsH (f : ℕ → ℤ) : ∑ h ∈ Finset.range (Indexed.size H), f h = ∑ y : H, f (Indexed.equiv y) :=
    (sum_univ_equiv (G := H) f).symm
  have hsHN (f : ℕ → ℕ) : ∑ h ∈ Finset.range (Indexed.size H), f h =
      ∑ y : H, f (Indexed.equiv y) := (sum_univ_equiv (G := H) f).symm
  have hfib := card_fibre_eq hρ hcard
  have hc1 : 1 ≤ C := one_le_of_card hcard
  have hinvY : ∀ y, contract ρ D (t • y) = contract ρ D y := fun y =>
    sum_fibre_nsmul ρ htG htH (fun x => (D x : ℤ)) (fun x => by rw [hfix]) y
  have hinvW : ∀ y, ∑ x ∈ Finset.univ.filter (fun x => ρ x = t • y), (D x : ℤ).natAbs =
      ∑ x ∈ Finset.univ.filter (fun x => ρ x = y), (D x : ℤ).natAbs := fun y =>
    sum_fibre_nsmul ρ htG htH (fun x => (D x : ℤ).natAbs) (fun x => by rw [hfix]) y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h hh
    obtain ⟨y, rfl⟩ := exists_equiv (G := H) hh
    rw [Finset.card_eq_sum_ones, sum_filter_idx ρ hkI, ← Finset.card_eq_sum_ones]
    exact hfib y
  · intro i hi
    obtain ⟨x, rfl⟩ := exists_equiv (G := G) hi
    rw [hkI]
    exact (Indexed.equiv _).isLt
  · intro h hh
    obtain ⟨y, rfl⟩ := exists_equiv (G := H) hh
    rw [← Indexed.equiv_nsmul y t t le_rfl, hYi, hYi, hinvY]
  · intro h hh
    obtain ⟨y, rfl⟩ := exists_equiv (G := H) hh
    rw [← Indexed.equiv_nsmul y t t le_rfl, hWi, hWi, hinvW]
  · rw [hsH]
    simp only [hYi]
    exact sum_fibre ρ fun x => (D x : ℤ)
  · rw [hsH]
    simp only [hYi]
    rw [hD.contract_sq ρ, hfib 0, Nat.cast_sub hc1, Nat.cast_one]
  · rw [hsHN]
    simp only [hWi]
    have h1 := hD.sum_abs
    have h2 : ∑ y : H, ∑ x ∈ Finset.univ.filter (fun x => ρ x = y), (D x : ℤ).natAbs =
        ∑ x, (D x : ℤ).natAbs := Finset.sum_fiberwise _ _ _
    rw [h2]
    have h3 : ((∑ x, (D x : ℤ).natAbs : ℕ) : ℤ) = k := by
      rw [Nat.cast_sum]
      simp only [Int.natCast_natAbs]
      exact h1
    exact_mod_cast h3
  · intro y g hy hg
    obtain ⟨y, rfl⟩ := exists_equiv (G := H) hy
    obtain ⟨g, rfl⟩ := exists_equiv (G := H) hg
    rw [← Indexed.equiv_add]
    exact (Indexed.equiv _).isLt
  · intro g hg0 hg
    obtain ⟨g, rfl⟩ := exists_equiv (G := H) hg
    have hne : g ≠ 0 := by
      rintro rfl
      rw [Indexed.equiv_zero] at hg0
      omega
    rw [hsH]
    simp only [← Indexed.equiv_add, hYi]
    rw [hD.contract_autocorr ρ g hne, hfib]
  · intro h' hh'
    obtain ⟨l, rfl⟩ := exists_equiv (G := P) hh'
    have hQ : Yi (Indexed.size G) kQ (idxF D) (Indexed.equiv l) =
        ∑ x ∈ Finset.univ.filter (fun x => κ (ρ x) = l), (D x : ℤ) := by
      rw [Yi, sum_filter_idx (kI := kQ) (κ.comp ρ) (fun x => by rw [hkQ]; rfl)]
      simp only [idxF_equiv, AddMonoidHom.coe_comp, Function.comp_apply]
    rw [hQ, sum_filter_idx κ hkP]
    simp only [hYi, contract]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun x => κ (ρ x) = l))
      (t := Finset.univ.filter (fun h => κ h = l)) (g := ρ) (fun x hx => by simpa using hx)]
    refine Finset.sum_congr rfl fun h hh => Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    constructor
    · exact fun hx => hx.2
    · intro hx
      exact ⟨by rw [hx]; exact hh, hx⟩

end Group

/-! ### The chain of levels and the rows -/

/-- The levels `ds :: rest` after the coarse level `dp` with image `Z`, on `G` (`v` points,
cycle labels `labG`): each a coordinate quotient of `G` above `dp` (checked on the numbers);
each surviving leaf runs the next level on its image; a survivor of the last level fails. -/
def chainRun (v : ℕ) (labG : ℕ → ℕ) (ms : List ℕ) (k : ℕ) (lam s : ℤ) (t : ℕ) :
    List (List ℕ) → List ℕ → List ℤ → Bool
  | [], _, _ => false
  | ds :: rest, dp, Z => onGrp ds fun NH addH =>
    decide (Dvds ds ms) && decide (Dvds dp ds) && cycLabelsOK NH addH t &&
      (List.range v).all (fun i => qIdx ds dp (qIdx ms ds i) == qIdx ms dp i) &&
      fSearch (shiftWs NH addH t) (v / NH) (k + lam * (((v / NH : ℕ) : ℤ) - 1)).toNat k
        (s + ((v / NH * NH : ℕ) : ℤ)).toNat (lam * (v / NH : ℕ)) Z
        (fun pre => chainRun v labG ms k lam s t rest ds (vecOf NH (v / NH) (cycLab NH addH t) pre))
        (lvlCls v (v / NH) labG (qIdx ms ds) NH addH t (qIdx ds dp) dp.prod) NH [] 0 0 1

/-- The row check: the cycles of `t` on `G = Grp ms`, then the levels `dss` from the trivial
quotient (image `[s]`). -/
def f2Check (ms : List ℕ) (k : ℕ) (lam s : ℤ) (t : ℕ) (dss : List (List ℕ)) : Bool :=
  onGrp ms fun v addG => cycLabelsOK v addG t &&
    chainRun v (cycLab v addG t) ms k lam s t dss (ms.map fun _ => 1) [s]

/-- A row for rule F2: `n = k − λ > 0` prime to `v`; `qs` primes with every prime of `n` among
them; `t` a multiplier (`MultOk`); `s ≥ 0` with `s² = k + λ (v − 1)`. -/
def F2Row (ms : List ℕ) (k : ℕ) (lam s : ℤ) (qs : List ℕ) (t : ℕ) (fs : List ℕ) : Prop :=
  0 < (k : ℤ) - lam ∧ Nat.Coprime ms.prod ((k : ℤ) - lam).toNat ∧ (∀ p ∈ qs, IsPrimeTD p) ∧
    qs.prod ^ ((k : ℤ) - lam).toNat % ((k : ℤ) - lam).toNat = 0 ∧
    MultOk ms.prod ms qs t fs = true ∧ 0 ≤ s ∧ s * s = k + lam * ((ms.prod : ℤ) - 1)

instance (ms : List ℕ) (k : ℕ) (lam s : ℤ) (qs : List ℕ) (t : ℕ) (fs : List ℕ) :
    Decidable (F2Row ms k lam s qs t fs) := by
  unfold F2Row; infer_instance

theorem dvds_ones : ∀ ms : List ℕ, Dvds (ms.map fun _ => 1) ms
  | [] => trivial
  | _ :: ms => ⟨one_dvd _, dvds_ones ms⟩

theorem prod_ones : ∀ ms : List ℕ, (ms.map fun _ => 1).prod = 1
  | [] => rfl
  | _ :: ms => by simp

/-- Rule F2 (R81): a row meeting `F2Row` whose `f2Check` holds has no SDS. -/
theorem not_hasSDS_of_f2Row {ms : List ℕ} {k : ℕ} {lam s : ℤ} {qs : List ℕ} {t : ℕ}
    {fs : List ℕ} {dss : List (List ℕ)} (h : F2Row ms k lam s qs t fs)
    (hc : f2Check ms k lam s t dss = true) (inst : Fintype (Grp ms)) :
    ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D₀, hD₀⟩
  obtain ⟨hn, hcopv, hqs, hrad, hmult, hs0, hss⟩ := h
  obtain ⟨hms, hc1⟩ := onGrp_spec hc
  simp only [Bool.and_eq_true] at hc1
  obtain ⟨hlG, hchain⟩ := hc1
  let iG : Indexed (Grp ms) := Grp.indexed ms hms
  have hvG : Indexed.size (Grp ms) = ms.prod := size_grp ms hms
  have hcG : Fintype.card (Grp ms) = ms.prod := Grp.card_eq ms
  set n := ((k : ℤ) - lam).toNat with hndef
  have hnz : (k : ℤ) - lam = (n : ℤ) := (Int.toNat_of_nonneg hn.le).symm
  have hmult' : MultOk (Indexed.size (Grp ms)) ms qs t fs = true := by rw [hvG]; exact hmult
  obtain ⟨htv, hpf⟩ := multOk_spec hqs hrad hmult'
  have hbij : ∀ (L : List ℕ) [Fintype (Grp L)], L.prod ∣ ms.prod →
      Function.Bijective fun x : Grp L => t • x := by
    intro L _ hL
    refine Finite.injective_iff_bijective.1 ?_
    simpa only [natCast_zsmul] using zsmul_injective_of_isCoprime (G := Grp L) (z := t)
      (Nat.isCoprime_iff_coprime.2 (by
        rw [Grp.card_eq]
        exact Nat.Coprime.coprime_dvd_right hL (hvG ▸ htv)))
  have key : ∀ D : Grp ms → SignType, IsSDS k lam D → ∑ x, (D x : ℤ) = s → False := by
    intro D hD hsum
    have hn0 : (k : ℤ) - lam ≠ 0 := hn.ne'
    have hcopn : IsCoprime (Fintype.card (Grp ms) : ℤ) ((k : ℤ) - lam) := by
      rw [hnz, hcG]
      exact Nat.isCoprime_iff_coprime.2 hcopv
    obtain ⟨a, ha⟩ := hD.exists_translate_fixed' hn0 hcopn
    set D' : Grp ms → SignType := fun x => D (x + a) with hD'def
    have hD' : IsSDS k lam D' := hD.translate a
    have hfix : ∀ x, D' (t • x) = D' x := by
      intro x
      refine ha t (by rw [hcG, ← hvG]; exact htv) (fun p hp hpn => ?_) x
      rw [hnz, Int.natCast_dvd_natCast] at hpn
      obtain ⟨e, he⟩ := hpf p hp hpn
      exact ⟨e, Grp.nsmul_eq_of_mod ms he⟩
    have hsum' : ∑ x, (D' x : ℤ) = s := by
      rw [← hsum]
      exact Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl
    set F := idxF D' with hFdef
    have hFinv : ∀ i < Indexed.size (Grp ms),
        F (mulIdx (Indexed.addIdx (Grp ms)) i t t) = F i := by
      intro i hi
      obtain ⟨x, rfl⟩ := exists_equiv (G := Grp ms) hi
      rw [← Indexed.equiv_nsmul x t t le_rfl, hFdef, idxF_equiv, idxF_equiv, hfix]
    have hlabG := labelsOK_spec (f := F) hlG hFinv
    have hF : ∀ i < Indexed.size (Grp ms), F i = -1 ∨ F i = 0 ∨ F i = 1 := by
      intro i hi
      obtain ⟨x, rfl⟩ := exists_equiv (G := Grp ms) hi
      rw [hFdef, idxF_equiv]
      cases D' x <;> simp
    -- the chain
    have chain : ∀ (dss : List (List ℕ)) (dp : List ℕ) (Z : List ℤ) (hdp : ∀ d ∈ dp, 0 < d),
        (∀ h' < dp.prod, Z.getD h' 0 = Yi (Indexed.size (Grp ms)) (qIdx ms dp) F h') →
        chainRun (Indexed.size (Grp ms)) (cycLab (Indexed.size (Grp ms))
          (Indexed.addIdx (Grp ms)) t) ms k lam s t dss dp Z = true → False := by
      intro dss
      induction dss with
      | nil => intro dp Z _ _ h; simp [chainRun] at h
      | cons ds rest ih =>
        intro dp Z hdp hZ h
        rw [chainRun] at h
        obtain ⟨hds, h1⟩ := onGrp_spec h
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
          beq_iff_eq] at h1
        obtain ⟨⟨⟨⟨hdv, hdpv⟩, hlH⟩, htab⟩, hsearch⟩ := h1
        let fH : Fintype (Grp ds) := Grp.fintype ds hds
        let iH : Indexed (Grp ds) := Grp.indexed ds hds
        let iP : Indexed (Grp dp) := Grp.indexed dp hdp
        have hvH : Indexed.size (Grp ds) = ds.prod := size_grp ds hds
        have hvP : Indexed.size (Grp dp) = dp.prod := size_grp dp hdp
        have hdvdH : ds.prod ∣ ms.prod := Dvds.prod_dvd _ _ hdv
        set NH := Indexed.size (Grp ds) with hNH
        set v := Indexed.size (Grp ms) with hv
        have hcard : Fintype.card (Grp ms) = v / NH * Fintype.card (Grp ds) := by
          rw [hcG, Grp.card_eq, hvG, hvH, Nat.div_mul_cancel hdvdH]
        have hkQ : ∀ x : Grp ms, qIdx ms dp (Indexed.equiv x) =
            (Indexed.equiv (quot ds dp hdpv (quot ms ds hdv x)) : ℕ) := by
          intro x
          rw [← htab _ (Indexed.equiv x).isLt, qIdx_spec ms ds hdv hms hds,
            qIdx_spec ds dp hdpv hds hdp]
        obtain ⟨hc, hkI, hinv, hinvW, hsumY, hsq, hk, hadd, hcorr, hfib⟩ :=
          level_facts (G := Grp ms) (H := Grp ds) (P := Grp dp) hD' hfix (hbij ms dvd_rfl)
            (hbij ds hdvdH).1 (quot ms ds hdv) (quot_surjective ms ds hdv) (quot ds dp hdpv)
            (qIdx_spec ms ds hdv hms hds) (qIdx_spec ds dp hdpv hds hdp) hkQ hcard
        have hC1 : 1 ≤ v / NH := one_le_of_card hcard
        have hsq0 : 0 ≤ (k : ℤ) + lam * (((v / NH : ℕ) : ℤ) - 1) := by
          rw [← hsq]
          exact Finset.sum_nonneg fun h _ => mul_self_nonneg _
        have hst0 : 0 ≤ s + ((v / NH * NH : ℕ) : ℤ) := by positivity
        have hlvl := lvl_sound hlH hsearch (fun i hi => hF i hi) (fun i hi => (hlabG i hi).2.2)
          (fun i hi => (hlabG i hi).1) hc hkI hinv hinvW
          (by rw [hsumY, hsum', Int.toNat_of_nonneg hst0]; push_cast; ring)
          (by rw [hsq, Int.toNat_of_nonneg hsq0])
          hk hadd (fun g hg0 hg => by rw [hcorr g hg0 hg]) (fun h' hh' => by
            rw [hZ h' hh', hfib h' (by rw [hvP]; exact hh')])
        exact ih ds _ hds (fun h hh => hlvl.2 h (by rw [hvH]; exact hh)) hlvl.1
    refine chain dss (ms.map fun _ => 1) [s] (fun d hd => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hd; exact Nat.one_pos) (fun h' hh' => ?_) hchain
    rw [prod_ones] at hh'
    obtain rfl : h' = 0 := by omega
    have hz : ∀ i < Indexed.size (Grp ms), qIdx ms (ms.map fun _ => 1) i = 0 := by
      intro i hi
      obtain ⟨x, rfl⟩ := exists_equiv (G := Grp ms) hi
      have hpos : ∀ d ∈ ms.map (fun _ => 1), 0 < d := fun d hd => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hd; exact Nat.one_pos
      rw [qIdx_spec ms _ (dvds_ones ms) hms hpos]
      have := (@Indexed.equiv (Grp (ms.map fun _ => 1)) _ (Grp.indexed _ hpos)
        (quot ms _ (dvds_ones ms) x)).isLt
      have h2 : @Indexed.size (Grp (ms.map fun _ => 1)) _ (Grp.indexed _ hpos) = 1 := by
        rw [size_grp _ hpos, prod_ones]
      omega
    have e : (Finset.range (Indexed.size (Grp ms))).filter
        (fun i => qIdx ms (ms.map fun _ => 1) i = 0) = Finset.range (Indexed.size (Grp ms)) :=
      Finset.filter_true_of_mem fun i hi => hz i (Finset.mem_range.1 hi)
    rw [Yi, e, ← sum_univ_equiv (G := Grp ms) F]
    simp only [hFdef, idxF_equiv, hsum']
    rfl
  -- the sign of `Σ D`
  have hsq := hD₀.sum_sq
  rw [hcG] at hsq
  have hss' : (∑ x, (D₀ x : ℤ)) * (∑ x, (D₀ x : ℤ)) = s * s := by rw [← sq, hsq, hss]
  rcases mul_self_eq_mul_self_iff.1 hss' with h1 | h1
  · exact key D₀ hD₀ h1
  · refine key (fun x => -D₀ x) hD₀.neg ?_
    simp only [SignType.coe_neg, Finset.sum_neg_distrib, h1, neg_neg]

end OrbitImage

end SignedDifferenceSets
