module

public import SignedDifferenceSets.RuleQSignBits
public import SignedDifferenceSets.Contraction

/-!
# Rule Q2, the two-level count (C91, review R88 Finding 7)

On top of Rule Q with signs (`Cert`): a surjection `φ : G → ZMod r` with `P ≤ ker φ` sends each
coset of `P` into one block `φ⁻¹ j`. The certificate groups the coset orbits by blocks `β`
(lists of labels partitioning `range r`); every member of an orbit of group `β` lies in a block
of `β`, as many in each. Then `Z = contract φ D` (C3 with fibres of size `c = v / r`) is constant
on each `β`, say `z_β`, and the orbits of `β` have `∑ μ (a − b) = |β| z_β`
(`len_mul_contract`). So `(z_β)` is in `zEnum` (`|z| ≤ c`, `∑ |β| z = s`,
`∑ |β| z² = k + λ (c − 1)`) and passes `corrOK` (C3 at every shift), and the bit DP run group by
group, keeping after each the bits with `a − b = ∑ |β| z_β` so far (`q2Run`), sets the bit of
`(A, B, n + m λ)`. `Q2Row` checks a row by `decide +kernel` (`φ`: the last factor mod `r`).
-/

@[expose] public section

namespace SignedDifferenceSets

namespace RuleQ

open Finset OrbitSearch IndexQ

/-! ### The candidates for `Z` -/

/-- `∑ L z` over paired lists. -/
def wsum : List ℕ → List ℤ → ℤ
  | L :: Ls, z :: zs => L * z + wsum Ls zs
  | _, _ => 0

/-- `∑ L z²` over paired lists, in `ℕ`. -/
def wsq : List ℕ → List ℤ → ℕ
  | L :: Ls, z :: zs => L * z.natAbs * z.natAbs + wsq Ls zs
  | _, _ => 0

/-- `d, d + 1, …` (at most `fuel` of them) while `L d² ≤ rq`. -/
def zc (L rq : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, d => if L * d * d ≤ rq then d :: zc L rq fuel (d + 1) else []

theorem mem_zc {L rq d : ℕ} (hq : L * d * d ≤ rq) :
    ∀ fuel start, start ≤ d → d < start + fuel → d ∈ zc L rq fuel start
  | 0, _, _, h => by omega
  | fuel + 1, start, h1, h2 => by
    have hs : L * start * start ≤ rq :=
      le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left L h1) h1) hq
    simp only [zc, hs, ↓reduceIte, List.mem_cons]
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · exact Or.inl h.symm
    · exact Or.inr (mem_zc hq fuel (start + 1) h (by omega))

/-- One group's candidates `±d`, `d ≤ c` with `L d² ≤ rq` (in `ℕ`, stopping at the first `d`
too large). -/
def zCands (c L rq : ℕ) : List ℤ :=
  (zc L rq (c + 1) 0).flatMap fun d : ℕ => if d = 0 then [0] else [(d : ℤ), -(d : ℤ)]

/-- The tuples `zs`, one per group of size `L`, with `|z| ≤ c`, `∑ L z = rs`, `∑ L z² = rq`
(pruned by Cauchy-Schwarz, `rs² ≤ (∑ L) rq`; the last value solved). -/
def zEnum (c : ℕ) : List ℕ → ℤ → ℕ → List (List ℤ)
  | [], rs, rq => if rs = 0 ∧ rq = 0 then [[]] else []
  | [L], rs, rq =>
    if 0 < L ∧ rs % L = 0 ∧ (rs / L).natAbs ≤ c ∧ L * (rs / L).natAbs * (rs / L).natAbs = rq
    then [[rs / L]] else []
  | L :: L' :: Ls, rs, rq =>
    if rs.natAbs * rs.natAbs ≤ (L :: L' :: Ls).sum * rq then
      (zCands c L rq).flatMap fun z =>
        (zEnum c (L' :: Ls) (rs - L * z) (rq - L * z.natAbs * z.natAbs)).map (z :: ·)
    else []

theorem mem_zCands {c L rq : ℕ} {z : ℤ} (hz : z.natAbs ≤ c)
    (hq : L * z.natAbs * z.natAbs ≤ rq) : z ∈ zCands c L rq := by
  refine List.mem_flatMap.2 ⟨z.natAbs, mem_zc hq (c + 1) 0 (Nat.zero_le _) (by omega), ?_⟩
  split_ifs with h0
  · simp [Int.natAbs_eq_zero.1 h0]
  · rcases Int.natAbs_eq z with h | h
    · exact List.mem_cons.2 (Or.inl h)
    · exact List.mem_cons.2 (Or.inr (List.mem_singleton.2 h))

theorem wsq_cast (L : ℕ) (Ls : List ℕ) (z : ℤ) (zs : List ℤ) :
    (wsq (L :: Ls) (z :: zs) : ℤ) = L * z * z + wsq Ls zs := by
  simp only [wsq, Nat.cast_add, Nat.cast_mul, Int.natCast_natAbs, mul_assoc, abs_mul_abs_self]

theorem wsq_sub_nonneg : ∀ (Ls : List ℕ) (zs : List ℤ) (t : ℤ),
    0 ≤ (wsq Ls zs : ℤ) - 2 * t * wsum Ls zs + Ls.sum * t * t
  | [], _, t => by simp [wsq, wsum]
  | L :: Ls, [], t => by
    simp only [wsq, wsum, Nat.cast_zero, mul_zero, sub_zero, zero_add]
    have h : (0 : ℤ) ≤ t * t := mul_self_nonneg t
    have h' : (0 : ℤ) ≤ ((L :: Ls).sum : ℤ) := Nat.cast_nonneg _
    nlinarith
  | L :: Ls, z :: zs, t => by
    have ih := wsq_sub_nonneg Ls zs t
    have h1 : (0 : ℤ) ≤ L * ((z - t) * (z - t)) := mul_nonneg (by positivity) (mul_self_nonneg _)
    rw [wsq_cast, wsum, List.sum_cons, Nat.cast_add]
    nlinarith

/-- Cauchy-Schwarz: `(∑ L z)² ≤ (∑ L) ∑ L z²`. -/
theorem wsum_sq_le : ∀ (Ls : List ℕ) (zs : List ℤ),
    wsum Ls zs * wsum Ls zs ≤ Ls.sum * (wsq Ls zs : ℤ)
  | [], _ => by simp [wsq, wsum]
  | L :: Ls, [] => by simp [wsq, wsum]
  | L :: Ls, z :: zs => by
    have ih := wsum_sq_le Ls zs
    have h1 := mul_nonneg (Nat.cast_nonneg L) (wsq_sub_nonneg Ls zs z)
    rw [wsq_cast, wsum, List.sum_cons, Nat.cast_add]
    nlinarith

/-- Completeness of `zEnum`. -/
theorem mem_zEnum (c : ℕ) : ∀ (Ls : List ℕ) (zs : List ℤ), zs.length = Ls.length →
    (∀ L ∈ Ls, 0 < L) → (∀ z ∈ zs, z.natAbs ≤ c) → zs ∈ zEnum c Ls (wsum Ls zs) (wsq Ls zs)
  | [], [], _, _, _ => by simp [zEnum, wsum, wsq]
  | [L], [z], _, hL, hz => by
    have hL0 : 0 < L := hL L (by simp)
    have hd : (L * z : ℤ) / L = z := by
      rw [mul_comm]; exact Int.mul_ediv_cancel z (by exact_mod_cast hL0.ne')
    simp only [zEnum, wsum, wsq, add_zero]
    split_ifs with h
    · simp [hd]
    · exact absurd ⟨hL0, by simp, by rw [hd]; exact hz z (by simp), by rw [hd]⟩ h
  | L :: L' :: Ls, z :: z' :: zs, hlen, hL, hz => by
    simp only [List.length_cons, add_left_inj] at hlen
    have ih := mem_zEnum c (L' :: Ls) (z' :: zs) (by simpa using hlen)
      (fun L hm => hL L (List.mem_cons_of_mem _ hm)) (fun z hm => hz z (List.mem_cons_of_mem _ hm))
    have hcs : (wsum (L :: L' :: Ls) (z :: z' :: zs)).natAbs *
        (wsum (L :: L' :: Ls) (z :: z' :: zs)).natAbs ≤
        (L :: L' :: Ls).sum * wsq (L :: L' :: Ls) (z :: z' :: zs) := by
      have := wsum_sq_le (L :: L' :: Ls) (z :: z' :: zs)
      have e : (((wsum (L :: L' :: Ls) (z :: z' :: zs)).natAbs *
          (wsum (L :: L' :: Ls) (z :: z' :: zs)).natAbs : ℕ) : ℤ) =
          wsum (L :: L' :: Ls) (z :: z' :: zs) * wsum (L :: L' :: Ls) (z :: z' :: zs) := by
        push_cast; rw [abs_mul_abs_self]
      exact_mod_cast (e ▸ this : _)
    simp only [zEnum, hcs, ↓reduceIte, List.mem_flatMap, List.mem_map]
    refine ⟨z, mem_zCands (hz z (by simp)) ?_, z' :: zs, ?_, rfl⟩
    · simp only [wsq]
      omega
    · simp only [wsum, wsq] at ih ⊢
      simpa using ih
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | [_], _ :: _ :: _, h, _, _ => by simp at h
  | _ :: _ :: _, [_], h, _, _ => by simp at h

/-- The value of the first group holding label `j`. -/
def zAt : List (List ℕ) → List ℤ → ℕ → ℤ
  | b :: bs, z :: zs, j => if b.contains j then z else zAt bs zs j
  | _, _, _ => 0

theorem zAt_eq {F : ℕ → ℤ} : ∀ {bs : List (List ℕ)} {zs : List ℤ},
    List.Forall₂ (fun b z => ∀ j ∈ b, F j = z) bs zs → ∀ j ∈ bs.flatten, zAt bs zs j = F j
  | _, _, List.Forall₂.nil, j, h => by simp at h
  | b :: bs, z :: zs, List.Forall₂.cons hbz h, j, hj => by
    simp only [zAt]
    split_ifs with hb
    · exact (hbz j (List.contains_iff_mem.1 hb)).symm
    · have hj' : j ∈ bs.flatten := by
        rcases List.mem_append.1 (List.flatten_cons ▸ hj) with h1 | h1
        · exact absurd (List.contains_iff_mem.2 h1) hb
        · exact h1
      exact zAt_eq h j hj'

/-- C3 on the vector of the `zs`: correlation `cl` at every shift `h ≠ 0` of `ZMod r`. -/
def corrOK (r : ℕ) (cl : ℤ) (bs : List (List ℕ)) (zs : List ℤ) : Bool :=
  (List.range r).all fun h => h == 0 ||
    ((List.range r).map fun j => zAt bs zs j * zAt bs zs ((j + h) % r)).sum == cl

theorem sum_zmod_eq (r : ℕ) [NeZero r] (f : ZMod r → ℤ) :
    ∑ x, f x = ((List.range r).map fun j : ℕ => f (j : ZMod r)).sum := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_nbij' (fun x => x.val) (fun j => (j : ZMod r))
    (fun x _ => mem_range.2 (ZMod.val_lt x)) (fun _ _ => mem_univ _)
    (fun x _ => ZMod.natCast_zmod_val x) (fun j hj => ZMod.val_cast_of_lt (mem_range.1 hj))
    (fun x _ => by rw [ZMod.natCast_zmod_val])

/-! ### The masked DP -/

/-- The bits of `(a, b, t) ≤ (A, B, T)` with `a − b = c`. -/
def maskBits (A B T Wb Wt : ℕ) (c : ℤ) : ℕ :=
  if 0 ≤ c then rep (2 ^ (T + 1) - 1) ((Wb + 1) * Wt) (B + 1) <<< (c.toNat * Wb * Wt)
  else rep (2 ^ (T + 1) - 1) ((Wb + 1) * Wt) (A + 1) <<< ((-c).toNat * Wt)

theorem testBit_maskBits {A B T Wb Wt a b t : ℕ} {c : ℤ} (ha : a ≤ A) (hb : b ≤ B) (ht : t ≤ T)
    (hc : (a : ℤ) - b = c) : (maskBits A B T Wb Wt c).testBit (enc Wb Wt a b t) = true := by
  have h1 : (2 ^ (T + 1) - 1).testBit t = true := by
    rw [Nat.testBit_two_pow_sub_one]
    simp only [decide_eq_true_eq]
    omega
  unfold maskBits
  split_ifs with h0
  · have hc' : a = b + c.toNat := by omega
    have h2 := testBit_rep (W := (Wb + 1) * Wt) h1 (B + 1) b (by omega)
    have he : enc Wb Wt a b t = b * ((Wb + 1) * Wt) + t + c.toNat * Wb * Wt := by
      rw [hc']; unfold enc; ring
    rw [Nat.testBit_shiftLeft, he, Nat.add_sub_cancel]
    simp only [ge_iff_le, Nat.le_add_left, decide_true, h2, Bool.and_self]
  · have hc' : b = a + (-c).toNat := by omega
    have h2 := testBit_rep (W := (Wb + 1) * Wt) h1 (A + 1) a (by omega)
    have he : enc Wb Wt a b t = a * ((Wb + 1) * Wt) + t + (-c).toNat * Wt := by
      rw [hc']; unfold enc; ring
    rw [Nat.testBit_shiftLeft, he, Nat.add_sub_cancel]
    simp only [ge_iff_le, Nat.le_add_left, decide_true, h2, Bool.and_self]

/-- The DP group by group `(L, its DP groups)` with values `zs`: after each group keep the bits
with `a − b = c`, the running `∑ L z`. -/
def q2Run (A B T Wb Wt : ℕ) : List (ℕ × List (ℕ × List (ℕ × ℕ))) → List ℤ → ℤ → ℕ → ℕ
  | gr :: grs, z :: zs, c, S =>
    q2Run A B T Wb Wt grs zs (c + gr.1 * z)
      (dpRun A B T Wb Wt gr.2 S &&& maskBits A B T Wb Wt (c + gr.1 * z))
  | _, _, _, S => S

/-- `dpRun` sets the bit of every reachable triple inside the box. -/
theorem testBit_dpRun_le {α : Type*} {A B T Wb Wt : ℕ} (F : α → ℕ × List (ℕ × ℕ))
    (ch : α → ℕ × ℕ) :
    ∀ os : List α, (∀ o ∈ os, ch o ∈ (F o).2) → ∀ S a b t, S.testBit (enc Wb Wt a b t) = true →
      a + (os.map fun o => (F o).1 * (ch o).1).sum ≤ A →
      b + (os.map fun o => (F o).1 * (ch o).2).sum ≤ B →
      t + (os.map fun o => (F o).1 * sqd (ch o).1 (ch o).2).sum ≤ T →
      (dpRun A B T Wb Wt (os.map F) S).testBit (enc Wb Wt
        (a + (os.map fun o => (F o).1 * (ch o).1).sum)
        (b + (os.map fun o => (F o).1 * (ch o).2).sum)
        (t + (os.map fun o => (F o).1 * sqd (ch o).1 (ch o).2).sum)) = true
  | [], _, S, a, b, t, hS, _, _, _ => by simpa [dpRun] using hS
  | o :: os, hch, S, a, b, t, hS, ha, hb, ht => by
    simp only [List.map_cons, List.sum_cons] at ha hb ht ⊢
    rw [dpRun]
    have := testBit_dpRun_le (A := A) (B := B) (T := T) (Wb := Wb) (Wt := Wt) F ch os
      (fun o' ho' => hch o' (List.mem_cons_of_mem _ ho')) _
      (a + (F o).1 * (ch o).1) (b + (F o).1 * (ch o).2) (t + (F o).1 * sqd (ch o).1 (ch o).2)
      (testBit_dpStep (A := A) (B := B) (T := T) (μ := (F o).1) (opts := (F o).2) hS
        (hch o List.mem_cons_self) (by omega) (by omega) (by omega))
      (by omega) (by omega) (by omega)
    simpa only [add_assoc] using this

theorem cast_sum_mul {α : Type*} (l : List α) (f g : α → ℕ) :
    (((l.map fun o => f o * g o).sum : ℕ) : ℤ) = (l.map fun o => (f o : ℤ) * g o).sum := by
  rw [Nat.cast_list_sum, List.map_map]
  simp only [Function.comp_def, Nat.cast_mul]

/-- Completeness of `q2Run`: choices per orbit whose groups have `∑ μ (a − b) = L z` and which
reach `(A, B, T)` set its bit. -/
theorem testBit_q2Run {α : Type*} {A B T Wb Wt : ℕ} (F : α → ℕ × List (ℕ × ℕ))
    (ch : α → ℕ × ℕ) : ∀ {gs : List (ℕ × List α)} {zs : List ℤ},
    List.Forall₂ (fun gr z =>
      (gr.2.map fun o => ((F o).1 : ℤ) * ((ch o).1 - (ch o).2)).sum = (gr.1 : ℤ) * z) gs zs →
    (∀ gr ∈ gs, ∀ o ∈ gr.2, ch o ∈ (F o).2) →
    ∀ (S a b t : ℕ) (c : ℤ), S.testBit (enc Wb Wt a b t) = true → (a : ℤ) - b = c →
      a + ((gs.flatMap (·.2)).map fun o => (F o).1 * (ch o).1).sum = A →
      b + ((gs.flatMap (·.2)).map fun o => (F o).1 * (ch o).2).sum = B →
      t + ((gs.flatMap (·.2)).map fun o => (F o).1 * sqd (ch o).1 (ch o).2).sum = T →
      (q2Run A B T Wb Wt (gs.map fun gr => (gr.1, gr.2.map F)) zs c S).testBit
        (enc Wb Wt A B T) = true
  | _, _, List.Forall₂.nil, _, S, a, b, t, c, hS, _, ha, hb, ht => by
    simp only [List.flatMap_nil, List.map_nil, List.sum_nil, add_zero] at ha hb ht
    subst ha hb ht
    simpa [q2Run] using hS
  | gr :: gs, z :: zs, List.Forall₂.cons hz h, hch, S, a, b, t, c, hS, hc, ha, hb, ht => by
    simp only [List.flatMap_cons, List.map_append, List.sum_append] at ha hb ht
    simp only [List.map_cons, q2Run]
    have hd := testBit_dpRun_le (A := A) (B := B) (T := T) (Wb := Wb) (Wt := Wt) F ch gr.2
      (hch gr List.mem_cons_self) S a b t hS (by omega) (by omega) (by omega)
    have hdiff : ((a + (gr.2.map fun o => (F o).1 * (ch o).1).sum : ℕ) : ℤ) -
        ((b + (gr.2.map fun o => (F o).1 * (ch o).2).sum : ℕ) : ℤ) = c + (gr.1 : ℤ) * z := by
      rw [← hz, Nat.cast_add, Nat.cast_add, cast_sum_mul, cast_sum_mul, ← hc]
      have : ∀ l : List α, (l.map fun o => ((F o).1 : ℤ) * ((ch o).1 - (ch o).2)).sum =
          (l.map fun o => ((F o).1 : ℤ) * (ch o).1).sum -
            (l.map fun o => ((F o).1 : ℤ) * (ch o).2).sum := fun l => by
        rw [← list_sum_map_sub]
        congr 1
        exact List.map_congr_left fun o _ => by ring
      rw [this]
      ring
    refine testBit_q2Run F ch h (fun gr' hg' => hch gr' (List.mem_cons_of_mem _ hg')) _
      (a + (gr.2.map fun o => (F o).1 * (ch o).1).sum)
      (b + (gr.2.map fun o => (F o).1 * (ch o).2).sum)
      (t + (gr.2.map fun o => (F o).1 * sqd (ch o).1 (ch o).2).sum) _
      ?_ hdiff (by omega) (by omega) (by omega)
    rw [Nat.testBit_and, hd, testBit_maskBits (by omega) (by omega) (by omega) hdiff,
      Bool.and_self]

/-! ### Cosets and blocks -/

section Coset

variable {G : Type*} [AddCommGroup G] {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- `a − b` on the coset of `c`. -/
def diffOf (D : G → SignType) (g : G) (m : ℕ) (c : G) : ℤ :=
  (signCount D g m c 1 : ℤ) - signCount D g m c (-1)

/-- `∑ μ (a − b)` over the orbits `os`. -/
def wOf (D : G → SignType) (e : ℕ → G) (g : G) (m : ℕ) (os : List Orbit) : ℤ :=
  (os.map fun o => (o.2.2.length : ℤ) * diffOf D g m (e o.1)).sum

theorem sum_map_ite {β : Type*} (q : β → Bool) (d : ℤ) :
    ∀ l : List β, (l.map fun y => if q y then d else 0).sum = (l.countP q : ℤ) * d
  | [] => by simp
  | y :: l => by
    rw [List.map_cons, List.sum_cons, sum_map_ite q d l, List.countP_cons]
    split_ifs <;> push_cast <;> ring

/-- The sum of `D` over the `x` with `p (φ x)`, through the certificate: each member counts its
representative's `a − b`. -/
theorem sum_ite_eq_cert [Fintype G] {r : ℕ} (φ : G →+ ZMod r) {us : List ℕ}
    (hfix : ∀ u ∈ us, ∀ x, D (u • x) = D x) {e : ℕ → G} {g : G} {m : ℕ} (hm : m • g = 0)
    {os : List Orbit} (hc : Cert us e g m os) (hφg : φ g = 0) (p : ZMod r → Bool) :
    ∑ x, (if p (φ x) then (D x : ℤ) else 0) =
      (os.map fun o => ((o.2.2.countP fun y => p (φ (e y.1))) : ℤ) *
        diffOf D g m (e o.1)).sum := by
  classical
  set R := os.flatMap fun o => o.2.2.map fun r => e r.1 with hR
  have hcovR : ∀ x, ∃ c ∈ R, ∃ i ∈ List.range m, c + i • g = x := fun x => by
    obtain ⟨o, ho, r, hr, i, hi, h⟩ := hc.cov x
    exact ⟨e r.1, List.mem_flatMap.2 ⟨o, ho, List.mem_map.2 ⟨r, hr, rfl⟩⟩, i, hi, h⟩
  have hlenR : R.length * m = Fintype.card G := by
    rw [hR, List.length_flatMap, ← hc.len]
    simp only [List.length_map]
  rw [← sum_transversal hcovR hlenR]
  have hcos (c : G) : ((List.range m).map fun i =>
      if p (φ (c + i • g)) then (D (c + i • g) : ℤ) else 0).sum =
      if p (φ c) then diffOf D g m c else 0 := by
    have hφ (i : ℕ) : φ (c + i • g) = φ c := by rw [map_add, map_nsmul, hφg, nsmul_zero, add_zero]
    simp only [hφ]
    split_ifs
    · exact sum_coset_eq g m c
    · simp
  simp only [hcos, hR, list_sum_flatMap, List.map_map]
  congr 1
  refine List.map_congr_left fun o ho => ?_
  simp only [Function.comp_def]
  have hmem (r) (hr : r ∈ o.2.2) : diffOf D g m (e r.1) = diffOf D g m (e o.1) := by
    obtain ⟨hu, h1, h2, h3⟩ := hc.mem o ho r hr
    simp only [diffOf, signCount_eq_of_member hm (hfix _ hu) h1 h2 h3]
  rw [List.map_congr_left (g := fun r => if p (φ (e r.1)) then diffOf D g m (e o.1) else 0)
    fun r hr => by rw [hmem r hr], sum_map_ite]

theorem disjoint_of_nodup {β : Type*} {pre post : List (List ℕ × β)} {gr : List ℕ × β}
    (h : ((pre ++ gr :: post).map (·.1)).flatten.Nodup) {gr' : List ℕ × β}
    (hg' : gr' ∈ pre ∨ gr' ∈ post) {j : ℕ} (hj : j ∈ gr.1) : j ∉ gr'.1 := by
  rw [List.nodup_flatten, List.map_append, List.map_cons, List.pairwise_append,
    List.pairwise_cons] at h
  obtain ⟨-, ⟨h1, -⟩, h3⟩ := h.2
  rcases hg' with hg' | hg'
  · exact fun hj' => h3 _ (List.mem_map_of_mem hg') _ List.mem_cons_self hj' hj
  · exact fun hj' => h1 _ (List.mem_map_of_mem hg') hj hj'

/-- On a block `j ∈ β` of group `gr`: `|β| Z j = ∑ μ (a − b)` over the group's orbits. -/
theorem len_mul_contract [Fintype G] {r : ℕ} [NeZero r] (φ : G →+ ZMod r) {us : List ℕ}
    (hfix : ∀ u ∈ us, ∀ x, D (u • x) = D x) {e : ℕ → G} {g : G} {m : ℕ} (hm : m • g = 0)
    {gs : List (List ℕ × List Orbit)} (hc : Cert us e g m (gs.flatMap (·.2))) (hφg : φ g = 0)
    (hnd : (gs.map (·.1)).flatten.Nodup) (hr : ∀ j ∈ (gs.map (·.1)).flatten, j < r)
    (hlab : ∀ gr ∈ gs, ∀ o ∈ gr.2, ∀ y ∈ o.2.2, (φ (e y.1)).val ∈ gr.1)
    (hcnt : ∀ gr ∈ gs, ∀ o ∈ gr.2, ∀ j ∈ gr.1,
      gr.1.length * o.2.2.countP (fun y => (φ (e y.1)).val == j) = o.2.2.length)
    {gr : List ℕ × List Orbit} (hg : gr ∈ gs) {j : ℕ} (hj : j ∈ gr.1) :
    (gr.1.length : ℤ) * contract φ D (j : ZMod r) = wOf D e g m gr.2 := by
  classical
  have hjr : j < r := hr j (List.mem_flatten.2 ⟨gr.1, List.mem_map_of_mem hg, hj⟩)
  have hval (y : G) : (φ y = (j : ZMod r)) ↔ (φ y).val = j := by
    constructor
    · intro h; rw [h, ZMod.val_cast_of_lt hjr]
    · intro h; rw [← h, ZMod.natCast_zmod_val]
  have hZ : contract φ D (j : ZMod r) =
      ∑ x, (if decide (φ x = (j : ZMod r)) then (D x : ℤ) else 0) := by
    rw [contract, Finset.sum_filter]
    simp only [decide_eq_true_eq]
  have hs := sum_ite_eq_cert φ hfix hm hc hφg (fun h => decide (h = (j : ZMod r)))
  rw [hZ, hs]
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have hzero (gr' : List ℕ × List Orbit) (hg' : gr' ∈ pre ∨ gr' ∈ post) (o : Orbit)
      (ho : o ∈ gr'.2) :
      ((o.2.2.countP fun y => decide (φ (e y.1) = (j : ZMod r))) : ℤ) *
        diffOf D g m (e o.1) = 0 := by
    have hmem : gr' ∈ pre ++ gr :: post := by
      rcases hg' with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    rw [List.countP_eq_zero.2 fun y hy => ?_]
    · simp
    · have h1 := hlab gr' hmem o ho y hy
      have h2 := disjoint_of_nodup hnd hg' hj
      simp only [decide_eq_true_eq, hval]
      exact fun h => h2 (h ▸ h1)
  rw [List.flatMap_append, List.flatMap_cons, List.map_append, List.map_append, List.sum_append,
    List.sum_append, List.sum_eq_zero, List.sum_eq_zero (l := List.map _ (List.flatMap _ post)),
    zero_add, add_zero, wOf, ← List.sum_map_mul_left]
  · congr 1
    refine List.map_congr_left fun o ho => ?_
    have h := hcnt gr (List.mem_append_right _ List.mem_cons_self) o ho j hj
    have hc' : o.2.2.countP (fun y => decide (φ (e y.1) = (j : ZMod r))) =
        o.2.2.countP (fun y => (φ (e y.1)).val == j) :=
      List.countP_congr fun y _ => by simp [hval]
    rw [hc', ← mul_assoc, ← Nat.cast_mul, h]
  · intro x hx
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
    obtain ⟨gr', hg', ho'⟩ := List.mem_flatMap.1 ho
    exact hzero gr' (Or.inr hg') o ho'
  · intro x hx
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
    obtain ⟨gr', hg', ho'⟩ := List.mem_flatMap.1 ho
    exact hzero gr' (Or.inl hg') o ho'

theorem sum_flatten_eq_wsum (F : ℕ → ℤ) : ∀ gs : List (List ℕ × List Orbit),
    (∀ gr ∈ gs, ∀ j ∈ gr.1, F j = F (gr.1.headD 0)) →
    (((gs.map (·.1)).flatten.map F).sum =
        wsum (gs.map fun gr => gr.1.length) (gs.map fun gr => F (gr.1.headD 0)) ∧
      ((gs.map (·.1)).flatten.map fun j => F j * F j).sum =
        (wsq (gs.map fun gr => gr.1.length) (gs.map fun gr => F (gr.1.headD 0)) : ℤ))
  | [], _ => by simp [wsum, wsq]
  | gr :: gs, h => by
    obtain ⟨ih1, ih2⟩ := sum_flatten_eq_wsum F gs fun gr' hg' =>
      h gr' (List.mem_cons_of_mem _ hg')
    have hc : ∀ j ∈ gr.1, F j = F (gr.1.headD 0) := h gr List.mem_cons_self
    have e1 : (gr.1.map F).sum = gr.1.length * F (gr.1.headD 0) := by
      rw [List.map_congr_left hc, List.map_const', List.sum_replicate, nsmul_eq_mul]
    have e2 : (gr.1.map fun j => F j * F j).sum =
        gr.1.length * F (gr.1.headD 0) * F (gr.1.headD 0) := by
      rw [List.map_congr_left (g := fun _ => F (gr.1.headD 0) * F (gr.1.headD 0))
        fun j hj => by rw [hc j hj], List.map_const', List.sum_replicate, nsmul_eq_mul, mul_assoc]
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append, wsum, wsq]
    rw [e1, e2, ih1, ih2]
    refine ⟨rfl, ?_⟩
    push_cast
    simp only [mul_assoc, abs_mul_abs_self]

/-- What an SDS fixed by `us` with sign sum `s` gives: its `Z` is in `zEnum`, passes `corrOK`,
and the masked DP sets the bit of `(A, B, T)`. -/
theorem exists_zEnum_of_q2 [Fintype G] (hD : IsSDS k lam D) {us : List ℕ}
    (hfix : ∀ u ∈ us, ∀ x, D (u • x) = D x) {e : ℕ → G} {g : G} {m : ℕ} (hm : m • g = 0)
    (hm0 : 0 < m) (hord : ∀ i, 0 < i → i < m → i • g ≠ 0)
    {gs : List (List ℕ × List Orbit)} (hc : Cert us e g m (gs.flatMap (·.2))) {s : ℤ}
    (hsum : ∑ x, (D x : ℤ) = s) {A B T Wb Wt : ℕ} (hAB : (A : ℤ) + B = k)
    (hAB' : (A : ℤ) - B = s) (hT : (T : ℤ) = (k - lam) + m * lam)
    {r c : ℕ} [NeZero r] (φ : G →+ ZMod r) (hφ : Function.Surjective φ) (hφg : φ g = 0)
    (hcard : Fintype.card G = c * r)
    (hperm : (gs.map (·.1)).flatten.Perm (List.range r)) (hne : ∀ gr ∈ gs, gr.1 ≠ [])
    (hlab : ∀ gr ∈ gs, ∀ o ∈ gr.2, ∀ y ∈ o.2.2, (φ (e y.1)).val ∈ gr.1)
    (hcnt : ∀ gr ∈ gs, ∀ o ∈ gr.2, ∀ j ∈ gr.1,
      gr.1.length * o.2.2.countP (fun y => (φ (e y.1)).val == j) = o.2.2.length) :
    ∃ zs ∈ zEnum c (gs.map fun gr => gr.1.length) s (k + lam * ((c : ℤ) - 1)).toNat,
      corrOK r (lam * c) (gs.map (·.1)) zs = true ∧
      (q2Run A B T Wb Wt (gs.map fun gr => (gr.1.length, groupsB gr.2)) zs 0 1).testBit
        (enc Wb Wt A B T) = true := by
  classical
  set Z := contract φ D with hZdef
  have hnd : (gs.map (·.1)).flatten.Nodup := hperm.nodup_iff.2 List.nodup_range
  have hr : ∀ j ∈ (gs.map (·.1)).flatten, j < r :=
    fun j hj => List.mem_range.1 (hperm.subset hj)
  have hlen (gr) (hg : gr ∈ gs) (j) (hj : j ∈ gr.1) :=
    len_mul_contract φ hfix hm hc hφg hnd hr hlab hcnt hg hj
  have hhead (gr) (hg : gr ∈ gs) : gr.1.headD 0 ∈ gr.1 := by
    have := hne gr hg
    cases h : gr.1 with
    | nil => exact absurd h this
    | cons a l => simp
  have hconst : ∀ gr ∈ gs, ∀ j ∈ gr.1, Z (j : ZMod r) = Z ((gr.1.headD 0 : ℕ) : ZMod r) := by
    intro gr hg j hj
    have hpos : (0 : ℤ) < gr.1.length := by
      have := List.length_pos_iff.2 (hne gr hg)
      exact_mod_cast this
    exact mul_left_cancel₀ hpos.ne' ((hlen gr hg j hj).trans (hlen gr hg _ (hhead gr hg)).symm)
  set F : ℕ → ℤ := fun j => Z (j : ZMod r) with hF
  set zs := gs.map fun gr => F (gr.1.headD 0) with hzs
  have hfib : ∀ h, (fibre φ h).card = c := card_fibre_eq hφ (by rw [hcard, ZMod.card])
  have hc1 : 1 ≤ c := by
    have := (Fintype.card_pos : 0 < Fintype.card G)
    rw [hcard] at this
    exact Nat.pos_of_mul_pos_right this
  obtain ⟨hw1, hw2⟩ := sum_flatten_eq_wsum F gs hconst
  have hsumF : ((gs.map (·.1)).flatten.map F).sum = s := by
    rw [(hperm.map F).sum_eq, ← sum_zmod_eq r Z, ← hsum, ← sum_fibre φ]
    rfl
  have hsqF : ((gs.map (·.1)).flatten.map fun j => F j * F j).sum =
      k + lam * ((c : ℤ) - 1) := by
    rw [(hperm.map _).sum_eq, ← sum_zmod_eq r (fun h => Z h * Z h), hD.contract_sq φ, hfib 0,
      Nat.cast_sub hc1, Nat.cast_one]
  have hmemZ :
      zs ∈ zEnum c (gs.map fun gr => gr.1.length) s (k + lam * ((c : ℤ) - 1)).toNat := by
    have hq : (k + lam * ((c : ℤ) - 1)).toNat =
        wsq (gs.map fun gr => gr.1.length) (gs.map fun gr => F (gr.1.headD 0)) := by
      rw [← hsqF, hw2, Int.toNat_natCast]
    rw [← hsumF, hw1, hq]
    refine mem_zEnum c _ _ (by simp) (fun L hL => ?_) (fun z hz => ?_)
    · obtain ⟨gr, hg, rfl⟩ := List.mem_map.1 hL
      exact List.length_pos_iff.2 (hne gr hg)
    · obtain ⟨gr, -, rfl⟩ := List.mem_map.1 hz
      have := abs_contract_le φ D ((gr.1.headD 0 : ℕ) : ZMod r)
      rw [hfib] at this
      have h2 : ((F (gr.1.headD 0)).natAbs : ℤ) ≤ c := by rw [Int.natCast_natAbs]; exact this
      exact_mod_cast h2
  have hF2 : List.Forall₂ (fun b z => ∀ j ∈ b, F j = z) (gs.map (·.1)) zs := by
    rw [hzs, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun gr hg j hj => hconst gr hg j hj
  refine ⟨zs, hmemZ, ?_, ?_⟩
  · simp only [corrOK, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
    intro h hh
    by_cases h0 : h = 0
    · exact Or.inl h0
    right
    have hhr := List.mem_range.1 hh
    have hz (j : ℕ) (hj : j < r) : zAt (gs.map (·.1)) zs j = F j :=
      zAt_eq hF2 j (hperm.mem_iff.2 (List.mem_range.2 hj))
    rw [List.map_congr_left (g := fun j : ℕ => Z (j : ZMod r) * Z ((j : ZMod r) + (h : ZMod r)))
      fun j hj => by
        rw [hz j (List.mem_range.1 hj), hz _ (Nat.mod_lt _ (NeZero.pos r)), hF]
        simp only [ZMod.natCast_mod, Nat.cast_add]]
    rw [← sum_zmod_eq r (fun x => Z x * Z (x + (h : ZMod r)))]
    have hh0 : (h : ZMod r) ≠ 0 := by
      intro h1
      have := congrArg ZMod.val h1
      rw [ZMod.val_cast_of_lt hhr, ZMod.val_zero] at this
      exact h0 this
    rw [hD.contract_autocorr φ _ hh0, hfib]
  · set F' : Orbit → ℕ × List (ℕ × ℕ) := fun o =>
      (o.2.2.length, allowedB (o.2.1.map List.length))
    set gs' : List (ℕ × List Orbit) := gs.map fun gr => (gr.1.length, gr.2) with hgs'
    have hlist : (gs.map fun gr => (gr.1.length, groupsB gr.2)) =
        gs'.map fun gr => (gr.1, gr.2.map F') := by
      simp only [hgs', List.map_map]
      rfl
    have hflat : gs'.flatMap (·.2) = gs.flatMap (·.2) := by
      simp only [hgs', List.flatMap_map]
    obtain ⟨hA, hB, hT'⟩ := counts_of_cert hD hfix hm hm0 hord hc hsum hAB hAB' hT
    rw [hlist]
    refine testBit_q2Run F' (fun o => (signCount D g m (e o.1) 1, signCount D g m (e o.1) (-1)))
      ?_ ?_ 1 0 0 0 0 (by simp [enc]) (by simp) ?_ ?_ ?_
    · rw [hgs', hzs, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro gr hg
      exact (hlen gr hg _ (hhead gr hg)).symm
    · intro gr hg o ho
      obtain ⟨gr0, hg0, rfl⟩ := List.mem_map.1 hg
      exact signCount_mem_allowedB hfix hc (List.mem_flatMap.2 ⟨gr0, hg0, ho⟩)
    · rw [hflat, zero_add]; exact hA
    · rw [hflat, zero_add]; exact hB
    · rw [hflat, zero_add]; exact hT'

end Coset

/-! ### The check on numbered elements -/

/-- The blocks: the groups' labels partition `range r`; each orbit's members `y < v` have labels
`y % r` in its group, as many on each. -/
def blockCheck (v r : ℕ) (gs : List (List ℕ × List Orbit)) : Bool :=
  (gs.map (·.1)).flatten.isPerm (List.range r) &&
  gs.all fun gr => !gr.1.isEmpty && gr.2.all fun o =>
    o.2.2.all (fun y => y.1 < v && gr.1.contains (y.1 % r)) &&
    gr.1.all fun j => gr.1.length * o.2.2.countP (fun y => y.1 % r == j) == o.2.2.length

/-- Every `Z` of `zEnum` that passes `corrOK` makes the masked DP miss `(A, B, T)`. -/
def zCheck (c r k : ℕ) (lam : ℤ) (gs : List (List ℕ × List Orbit)) (s : ℤ)
    (A B T Wb Wt : ℕ) : Bool :=
  (zEnum c (gs.map fun gr => gr.1.length) s (k + lam * ((c : ℤ) - 1)).toNat).all fun zs =>
    !corrOK r (lam * c) (gs.map (·.1)) zs ||
    !(q2Run A B T Wb Wt (gs.map fun gr => (gr.1.length, groupsB gr.2)) zs 0 1).testBit
      (enc Wb Wt A B T)

/-- The kernel's check of Rule Q2 (`φ`: numbers `y ↦ y % r`). -/
def q2Check (v : ℕ) (add : ℕ → ℕ → ℕ) (k : ℕ) (lam : ℤ) (us : List ℕ) (g m r : ℕ)
    (gs : List (List ℕ × List Orbit)) (s : ℤ) (A B T Wb Wt : ℕ) : Bool :=
  baseCheck v add k lam us g m (gs.flatMap (·.2)) s A B T && 0 < r && v % r == 0 &&
    g % r == 0 && blockCheck v r gs && zCheck (v / r) r k lam gs s A B T Wb Wt

/-- `q2Check` without `zCheck`. -/
def q2BaseCheck (v : ℕ) (add : ℕ → ℕ → ℕ) (k : ℕ) (lam : ℤ) (us : List ℕ) (g m r : ℕ)
    (gs : List (List ℕ × List Orbit)) (s : ℤ) (A B T : ℕ) : Bool :=
  baseCheck v add k lam us g m (gs.flatMap (·.2)) s A B T && 0 < r && v % r == 0 &&
    g % r == 0 && blockCheck v r gs

theorem q2Check_eq (v : ℕ) (add : ℕ → ℕ → ℕ) (k : ℕ) (lam : ℤ) (us : List ℕ) (g m r : ℕ)
    (gs : List (List ℕ × List Orbit)) (s : ℤ) (A B T Wb Wt : ℕ) :
    q2Check v add k lam us g m r gs s A B T Wb Wt =
      (q2BaseCheck v add k lam us g m r gs s A B T && zCheck (v / r) r k lam gs s A B T Wb Wt) :=
  rfl

/-- `zCheck`'s part for the first group's value `z0` (one kernel check each). -/
def zCheckAt (c r k : ℕ) (lam : ℤ) (gs : List (List ℕ × List Orbit)) (s : ℤ)
    (A B T Wb Wt : ℕ) (z0 : ℤ) : Bool :=
  match gs with
  | [] => true
  | g0 :: gs' =>
    (zEnum c (gs'.map fun gr => gr.1.length) (s - g0.1.length * z0)
        ((k + lam * ((c : ℤ) - 1)).toNat - g0.1.length * z0.natAbs * z0.natAbs)).all fun zs =>
      !corrOK r (lam * c) (gs.map (·.1)) (z0 :: zs) ||
      !(q2Run A B T Wb Wt (gs.map fun gr => (gr.1.length, groupsB gr.2)) (z0 :: zs) 0 1).testBit
        (enc Wb Wt A B T)

theorem zCheck_of_zCheckAt {c r k : ℕ} {lam : ℤ} {g0 g1 : List ℕ × List Orbit}
    {gs : List (List ℕ × List Orbit)} {s : ℤ} {A B T Wb Wt : ℕ}
    (h : ∀ z0 ∈ zCands c g0.1.length (k + lam * ((c : ℤ) - 1)).toNat,
      zCheckAt c r k lam (g0 :: g1 :: gs) s A B T Wb Wt z0 = true) :
    zCheck c r k lam (g0 :: g1 :: gs) s A B T Wb Wt = true := by
  simp only [zCheck, List.map_cons, zEnum]
  split_ifs
  · rw [List.all_flatMap, List.all_eq_true]
    intro z0 hz0
    have := h z0 hz0
    simp only [zCheckAt, List.map_cons] at this
    rw [List.all_map]
    exact this
  · rfl

/-- `zCheckAt`'s part for the second group's value `z1`. -/
def zCheckAt2 (c r k : ℕ) (lam : ℤ) (gs : List (List ℕ × List Orbit)) (s : ℤ)
    (A B T Wb Wt : ℕ) (z0 z1 : ℤ) : Bool :=
  match gs with
  | g0 :: g1 :: gs' =>
    (zEnum c (gs'.map fun gr => gr.1.length) (s - g0.1.length * z0 - g1.1.length * z1)
        ((k + lam * ((c : ℤ) - 1)).toNat - g0.1.length * z0.natAbs * z0.natAbs -
          g1.1.length * z1.natAbs * z1.natAbs)).all fun zs =>
      !corrOK r (lam * c) (gs.map (·.1)) (z0 :: z1 :: zs) ||
      !(q2Run A B T Wb Wt (gs.map fun gr => (gr.1.length, groupsB gr.2)) (z0 :: z1 :: zs) 0
        1).testBit (enc Wb Wt A B T)
  | _ => true

theorem zCheckAt_of_zCheckAt2 {c r k : ℕ} {lam : ℤ} {g0 g1 g2 : List ℕ × List Orbit}
    {gs : List (List ℕ × List Orbit)} {s : ℤ} {A B T Wb Wt : ℕ} {z0 : ℤ}
    (h : ∀ z1 ∈ zCands c g1.1.length
        ((k + lam * ((c : ℤ) - 1)).toNat - g0.1.length * z0.natAbs * z0.natAbs),
      zCheckAt2 c r k lam (g0 :: g1 :: g2 :: gs) s A B T Wb Wt z0 z1 = true) :
    zCheckAt c r k lam (g0 :: g1 :: g2 :: gs) s A B T Wb Wt z0 = true := by
  simp only [zCheckAt, List.map_cons, zEnum]
  split_ifs
  · rw [List.all_flatMap, List.all_eq_true]
    intro z1 hz1
    have := h z1 hz1
    simp only [zCheckAt2, List.map_cons] at this
    rw [List.all_map]
    exact this
  · rfl

section Indexed

variable {G : Type*} [AddCommGroup G] [Indexed G] [Fintype G]

theorem false_of_q2Check {k : ℕ} {lam : ℤ} {us : List ℕ} {g m r : ℕ}
    {gs : List (List ℕ × List Orbit)} {s : ℤ} {A B T Wb Wt : ℕ}
    (h : q2Check (Indexed.size G) (Indexed.addIdx G) k lam us g m r gs s A B T Wb Wt = true)
    (φ : G →+ ZMod r) (hφ : Function.Surjective φ)
    (hφv : ∀ x : G, (φ x).val = (Indexed.equiv x : ℕ) % r)
    {D : G → SignType} (hD : IsSDS k lam D) (hfix : ∀ u ∈ us, ∀ x, D (u • x) = D x) :
    False := by
  classical
  simp only [q2Check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hbase, hr0⟩, hvr⟩, hgr⟩, hblock⟩, hz⟩ := h
  have : NeZero r := ⟨hr0.ne'⟩
  obtain ⟨hm, hm0, hord, hc, hs, hAB, hAB', hT⟩ := facts_of_baseCheck hbase
  have hlabel (y : ℕ) (hy : y < Indexed.size G) : (φ (toG y : G)).val = y % r := by
    rw [hφv, idx_toG hy]
  have hφg : φ (toG g : G) = 0 := by
    by_cases hg : g < Indexed.size G
    · rw [← ZMod.val_eq_zero, hlabel g hg, hgr]
    · simp [toG, hg]
  have hcard : Fintype.card G = (Indexed.size G / r) * r := by
    rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hvr), ← Fintype.card_fin (Indexed.size G)]
    exact Fintype.card_congr Indexed.equiv
  simp only [blockCheck, Bool.and_eq_true, List.isPerm_iff, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.contains_iff_mem, decide_eq_true_eq, beq_iff_eq] at hblock
  obtain ⟨hperm, hgrs⟩ := hblock
  refine false_of_sign_split hD hfix hs
    (fun _ => ∃ zs ∈ zEnum (Indexed.size G / r) (gs.map fun gr => gr.1.length) s
      (k + lam * (((Indexed.size G / r : ℕ) : ℤ) - 1)).toNat,
      corrOK r (lam * (Indexed.size G / r : ℕ)) (gs.map (·.1)) zs = true ∧
      (q2Run A B T Wb Wt (gs.map fun gr => (gr.1.length, groupsB gr.2)) zs 0 1).testBit
        (enc Wb Wt A B T) = true)
    (fun D' hD' hfix' hsum => exists_zEnum_of_q2 hD' hfix' hm hm0 hord hc hsum hAB hAB' hT φ hφ
      hφg hcard hperm (fun gr hg => (hgrs gr hg).1)
      (fun gr hg o ho y hy => by
        rw [hlabel _ (((hgrs gr hg).2 o ho).1 y hy).1]
        exact (((hgrs gr hg).2 o ho).1 y hy).2)
      (fun gr hg o ho j hj => by
        rw [← (((hgrs gr hg).2 o ho).2 j hj)]
        congr 1
        refine List.countP_congr fun y hy => ?_
        rw [hlabel _ (((hgrs gr hg).2 o ho).1 y hy).1]))
    fun _ ⟨zs, hzs, hcorr, hbit⟩ => by
      simp only [zCheck, List.all_eq_true] at hz
      have := hz zs hzs
      rw [hcorr, hbit] at this
      exact absurd this (by decide)

end Indexed

/-! ### Rows -/

/-- The last factor of a list (`1` for none). -/
def lastOf : List ℕ → ℕ
  | [] => 1
  | [m] => m
  | _ :: m' :: ms => lastOf (m' :: ms)

theorem lastOf_dvd_prod : ∀ ms : List ℕ, lastOf ms ∣ ms.prod
  | [] => by simp [lastOf]
  | [m] => by simp [lastOf]
  | m :: m' :: ms => by
    rw [lastOf, List.prod_cons]
    exact Dvd.dvd.mul_left (lastOf_dvd_prod (m' :: ms)) m

/-- `Grp ms → ZMod r`: the last factor reduced mod `r`. -/
def lastHom (r : ℕ) : (ms : List ℕ) → Grp ms →+ ZMod r
  | [] => 0
  | [m] => if h : r ∣ m then (ZMod.castHom h (ZMod r)).toAddMonoidHom else 0
  | m :: m' :: ms => (lastHom r (m' :: ms)).comp (AddMonoidHom.snd (ZMod m) (Grp (m' :: ms)))

theorem lastHom_surjective (r : ℕ) : ∀ ms : List ℕ, ms ≠ [] → lastOf ms % r = 0 →
    Function.Surjective (lastHom r ms)
  | [], h, _ => absurd rfl h
  | [m], _, h => by
    unfold lastHom
    split_ifs with hd
    · exact ZMod.ringHom_surjective (ZMod.castHom hd (ZMod r))
    · exact absurd (Nat.dvd_of_mod_eq_zero h) hd
  | m :: m' :: ms, _, h => fun y => by
    obtain ⟨x, hx⟩ := lastHom_surjective r (m' :: ms) (by simp) (by simpa [lastOf] using h) y
    exact ⟨((0 : ZMod m), x), hx⟩

theorem size_grp : ∀ (ms : List ℕ) (hms : ∀ d ∈ ms, 0 < d),
    @Indexed.size (Grp ms) _ (Grp.indexed ms hms) = ms.prod
  | [], _ => rfl
  | [m], _ => by simp [Indexed.size]
  | m :: m' :: ms, hms => by
    rw [List.prod_cons, ← size_grp (m' :: ms) fun d hd => hms d (List.mem_cons_of_mem _ hd)]
    rfl

theorem lastHom_val (r : ℕ) : ∀ (ms : List ℕ) (hms : ∀ d ∈ ms, 0 < d), ms ≠ [] →
    lastOf ms % r = 0 → ∀ x : Grp ms,
      (lastHom r ms x).val = (@Indexed.equiv (Grp ms) _ (Grp.indexed ms hms) x : ℕ) % r
  | [], _, h, _, _ => absurd rfl h
  | [m], hms, _, h, x => by
    have : NeZero m := ⟨(hms m List.mem_cons_self).ne'⟩
    unfold lastHom
    split_ifs with hd
    · change ((ZMod.castHom hd (ZMod r)) x).val = x.val % r
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
    · exact absurd (Nat.dvd_of_mod_eq_zero h) hd
  | m :: m' :: ms, hms, _, h, x => by
    have hms' : ∀ d ∈ m' :: ms, 0 < d := fun d hd => hms d (List.mem_cons_of_mem _ hd)
    have ih := lastHom_val r (m' :: ms) hms' (by simp) (by simpa [lastOf] using h) x.2
    have hdvd : r ∣ @Indexed.size (Grp (m' :: ms)) _ (Grp.indexed (m' :: ms) hms') := by
      rw [size_grp]
      exact (Nat.dvd_of_mod_eq_zero (by simpa [lastOf] using h)).trans (lastOf_dvd_prod _)
    change (lastHom r (m' :: ms) x.2).val = _
    rw [ih]
    change _ = ((@Indexed.equiv (Grp (m' :: ms)) _ (Grp.indexed (m' :: ms) hms') x.2 : ℕ) +
      @Indexed.size (Grp (m' :: ms)) _ (Grp.indexed (m' :: ms) hms') * x.1.val) % r
    have h0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [Nat.add_mod, Nat.mul_mod, h0, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod]

/-- `q2Check` on the row `Grp ms` (factors positive, `r` divides the last), else `false`. -/
def q2RowCheck (ms : List ℕ) (k : ℕ) (lam : ℤ) (us : List ℕ) (g m r : ℕ)
    (gs : List (List ℕ × List Orbit)) (s : ℤ) (A B T Wb Wt : ℕ) : Bool :=
  if h : ∀ d ∈ ms, 0 < d then
    !ms.isEmpty && lastOf ms % r == 0 &&
      q2Check (@Indexed.size (Grp ms) _ (Grp.indexed ms h))
        (@Indexed.addIdx (Grp ms) _ (Grp.indexed ms h)) k lam us g m r gs s A B T Wb Wt
  else false

theorem false_of_q2RowCheck {ms : List ℕ} {k : ℕ} {lam : ℤ} {us : List ℕ} {g m r : ℕ}
    {gs : List (List ℕ × List Orbit)} {s : ℤ} {A B T Wb Wt : ℕ}
    (h : q2RowCheck ms k lam us g m r gs s A B T Wb Wt = true) [Fintype (Grp ms)]
    {D : Grp ms → SignType} (hD : IsSDS k lam D) (hfix : ∀ u ∈ us, ∀ x, D (u • x) = D x) :
    False := by
  unfold q2RowCheck at h
  split_ifs at h with hms
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, beq_iff_eq] at h
  obtain ⟨⟨hne, hlast⟩, hq⟩ := h
  let _ : Indexed (Grp ms) := Grp.indexed ms hms
  exact false_of_q2Check hq (lastHom r ms) (lastHom_surjective r ms hne hlast)
    (lastHom_val r ms hms hne hlast) hD hfix

/-- A row `Grp ms`, `k`, `λ` with C9's multipliers `us` whose two-level count fails. -/
def Q2Row (ms : List ℕ) (k : ℕ) (lam : ℤ) (us : List ℕ) (g m r : ℕ)
    (gs : List (List ℕ × List Orbit)) (s : ℤ) (A B T Wb Wt : ℕ) : Prop :=
  C9List ms k lam us ∧ q2RowCheck ms k lam us g m r gs s A B T Wb Wt = true

instance (ms : List ℕ) (k : ℕ) (lam : ℤ) (us : List ℕ) (g m r : ℕ)
    (gs : List (List ℕ × List Orbit)) (s : ℤ) (A B T Wb Wt : ℕ) :
    Decidable (Q2Row ms k lam us g m r gs s A B T Wb Wt) := by
  unfold Q2Row; infer_instance

/-- Rule Q2: a row meeting `Q2Row` has no SDS. -/
theorem not_hasSDS_of_q2Row {ms : List ℕ} {k : ℕ} {lam : ℤ} {us : List ℕ} {g m r : ℕ}
    {gs : List (List ℕ × List Orbit)} {s : ℤ} {A B T Wb Wt : ℕ}
    (h : Q2Row ms k lam us g m r gs s A B T Wb Wt) (inst : Fintype (Grp ms)) :
    ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨a, hfix⟩ := exists_translate_fixed_list h.1 hD
  exact false_of_q2RowCheck h.2 (hD.translate a) hfix

/-- As `Q2Row`, with C73's multipliers (`RamList`). -/
def Q2RamRow (ms : List ℕ) (p m' k : ℕ) (lam : ℤ) (us : List ℕ) (g m r : ℕ)
    (gs : List (List ℕ × List Orbit)) (s : ℤ) (A B T Wb Wt : ℕ) : Prop :=
  RamList ms p m' k lam s us ∧ q2RowCheck ms k lam us g m r gs s A B T Wb Wt = true

instance (ms : List ℕ) (p m' k : ℕ) (lam : ℤ) (us : List ℕ) (g m r : ℕ)
    (gs : List (List ℕ × List Orbit)) (s : ℤ) (A B T Wb Wt : ℕ) :
    Decidable (Q2RamRow ms p m' k lam us g m r gs s A B T Wb Wt) := by
  unfold Q2RamRow; infer_instance

/-- Rule Q2 with C73's multipliers. -/
theorem not_hasSDS_of_q2RamRow {ms : List ℕ} {p m' k : ℕ} {lam : ℤ} {us : List ℕ}
    {g m r : ℕ} {gs : List (List ℕ × List Orbit)} {s : ℤ} {A B T Wb Wt : ℕ}
    (h : Q2RamRow ms p m' k lam us g m r gs s A B T Wb Wt) (inst : Fintype (Grp ms)) :
    ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨D', hD', hfix⟩ := exists_fixed_of_ramList h.1 hD
  exact false_of_q2RowCheck h.2 hD' hfix

/-- A `∀` over a list the kernel computed. -/
theorem forall_mem_of_eq {l l' : List ℤ} {P : ℤ → Prop} (h : l = l') (hl : ∀ z ∈ l', P z) :
    ∀ z ∈ l, P z :=
  h ▸ hl

/-- `q2RowCheck` without `zCheck`. -/
def q2RowBase (ms : List ℕ) (k : ℕ) (lam : ℤ) (us : List ℕ) (g m r : ℕ)
    (gs : List (List ℕ × List Orbit)) (s : ℤ) (A B T : ℕ) : Bool :=
  if h : ∀ d ∈ ms, 0 < d then
    !ms.isEmpty && lastOf ms % r == 0 &&
      q2BaseCheck (@Indexed.size (Grp ms) _ (Grp.indexed ms h))
        (@Indexed.addIdx (Grp ms) _ (Grp.indexed ms h)) k lam us g m r gs s A B T
  else false

/-- `q2RowCheck` from its base and `zCheckAt` for every first value. -/
theorem q2RowCheck_of_split {ms : List ℕ} {k : ℕ} {lam : ℤ} {us : List ℕ} {g m r : ℕ}
    {g0 g1 : List ℕ × List Orbit} {gs : List (List ℕ × List Orbit)} {s : ℤ}
    {A B T Wb Wt : ℕ} (h : q2RowBase ms k lam us g m r (g0 :: g1 :: gs) s A B T = true)
    (hz : ∀ z0 ∈ zCands (ms.prod / r) g0.1.length
      (k + lam * (((ms.prod / r : ℕ) : ℤ) - 1)).toNat,
      zCheckAt (ms.prod / r) r k lam (g0 :: g1 :: gs) s A B T Wb Wt z0 = true) :
    q2RowCheck ms k lam us g m r (g0 :: g1 :: gs) s A B T Wb Wt = true := by
  unfold q2RowBase at h
  unfold q2RowCheck
  split_ifs at h ⊢ with hms
  rw [q2Check_eq, size_grp ms hms]
  simp only [Bool.and_eq_true] at h ⊢
  rw [size_grp ms hms] at h
  exact ⟨h.1, h.2, zCheck_of_zCheckAt hz⟩

/-- Rule Q2 with `zCheck` split by the first group's value. -/
theorem not_hasSDS_of_q2Split {ms : List ℕ} {k : ℕ} {lam : ℤ} {us : List ℕ} {g m r : ℕ}
    {g0 g1 : List ℕ × List Orbit} {gs : List (List ℕ × List Orbit)} {s : ℤ}
    {A B T Wb Wt : ℕ}
    (h : C9List ms k lam us ∧ q2RowBase ms k lam us g m r (g0 :: g1 :: gs) s A B T = true)
    (hz : ∀ z0 ∈ zCands (ms.prod / r) g0.1.length
      (k + lam * (((ms.prod / r : ℕ) : ℤ) - 1)).toNat,
      zCheckAt (ms.prod / r) r k lam (g0 :: g1 :: gs) s A B T Wb Wt z0 = true)
    (inst : Fintype (Grp ms)) : ¬ @HasSDS (Grp ms) _ inst k lam :=
  not_hasSDS_of_q2Row ⟨h.1, q2RowCheck_of_split h.2 hz⟩ inst

/-- As `not_hasSDS_of_q2Split`, with C73's multipliers. -/
theorem not_hasSDS_of_q2RamSplit {ms : List ℕ} {p m' k : ℕ} {lam : ℤ} {us : List ℕ}
    {g m r : ℕ} {g0 g1 : List ℕ × List Orbit} {gs : List (List ℕ × List Orbit)} {s : ℤ}
    {A B T Wb Wt : ℕ}
    (h : RamList ms p m' k lam s us ∧
      q2RowBase ms k lam us g m r (g0 :: g1 :: gs) s A B T = true)
    (hz : ∀ z0 ∈ zCands (ms.prod / r) g0.1.length
      (k + lam * (((ms.prod / r : ℕ) : ℤ) - 1)).toNat,
      zCheckAt (ms.prod / r) r k lam (g0 :: g1 :: gs) s A B T Wb Wt z0 = true)
    (inst : Fintype (Grp ms)) : ¬ @HasSDS (Grp ms) _ inst k lam :=
  not_hasSDS_of_q2RamRow ⟨h.1, q2RowCheck_of_split h.2 hz⟩ inst

end RuleQ

end SignedDifferenceSets
