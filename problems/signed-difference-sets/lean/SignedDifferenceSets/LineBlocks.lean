module

public import SignedDifferenceSets.FibreData

/-!
# S8: line blocks on `Z_q² × V` (hand-over H124, H145)

`q` an odd prime, `k − λ = q²`, `ρ : G →+ V` with `ker ρ ≅ (ZMod q)²`, `q` self-conjugate on `V`
(`q^i x = −x`), and the `q + 1` classes `ψ_j : G →+ ZMod q × V` over `ρ` (one per line through
`0` of `ker ρ`; their bracket is `q² [y = 0]` on `ker ρ`). The block lemma (C57,
`IsSDS.block_cls`) gives each class an owning fibre `c_j`, a point `h_j` and a sign `η_j`; exact
inversion then fixes every fibre: with `T_c = q Δ_c` its sum, on the fibre `c` the class `j` has
line sums `Δ_c` (`c_j ≠ c`), resp. `Δ_c + η_j (1 − q)` on one line and `Δ_c + η_j` on the other
`q − 1` (`c_j = c`), the support is `k_c = Δ_c² + (q − 1) (a_c + b_c)` (`a_c`, `b_c` the owned
classes of sign `±1`) and `q ∣ Δ_c + a_c − b_c`. A line has `q` points in `{0, ±1}`: its sum `Y`
has `|Y| ≤` its support, and an even `Y` leaves a zero on it (`q` odd); summed over a class's
lines this is `TypeOk` (`IsSDS.fibreTypes`). With the rigid fibre sums `Δ_c = t + ε [c = c₀]`
(`IsSDS.rigid_fibres`) and `Σ_c (a_c + b_c) = q + 1`, `k = q² + |V| t² + 2 ε t` and the owned
counts must fill `q + 1`; `excluded` checks that no `t, ε` does both (`not_hasSDS`). Its k-list
equals the structure round's `classify.py` (`all_k`). No characters: the proof stays in `ℤ`.
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets

namespace LineBlocks

open FibreBlock

/-! ### The arithmetic of one fibre -/

/-- `1` on even integers, `0` on odd ones. -/
def evenInd (x : ℤ) : ℤ := if x % 2 = 0 then 1 else 0

/-- The support of a fibre with sum `q Δ` owning `r` classes: `Δ² + (q − 1) r`. -/
def kOf (q : ℕ) (Δ : ℤ) (r : ℕ) : ℤ := Δ ^ 2 + ((q : ℤ) - 1) * r

/-- A class the fibre does not own: `q` lines with sum `Δ`. -/
def FreeOk (q : ℕ) (kc Δ : ℤ) : Prop :=
  |Δ| ≤ q ∧ q * |Δ| ≤ kc ∧ q * evenInd Δ ≤ q * q - kc

/-- A class the fibre owns with sign `η`: one line with sum `Δ + η (1 − q)`, `q − 1` with
`Δ + η`. -/
def OwnOk (q : ℕ) (kc Δ η : ℤ) : Prop :=
  |Δ + η * (1 - q)| ≤ q ∧ |Δ + η| ≤ q ∧ |Δ + η * (1 - q)| + ((q : ℤ) - 1) * |Δ + η| ≤ kc ∧
    evenInd (Δ + η * (1 - q)) + ((q : ℤ) - 1) * evenInd (Δ + η) ≤ q * q - kc

/-- The type `(Δ, a, b)` of a fibre: sum `q Δ`, `a` owned classes of sign `+1`, `b` of `−1`. -/
def TypeOk (q : ℕ) (Δ : ℤ) (a b : ℕ) : Prop :=
  a + b ≤ q + 1 ∧ kOf q Δ (a + b) ≤ q * q ∧ (q : ℤ) ∣ Δ + a - b ∧
    (a + b < q + 1 → FreeOk q (kOf q Δ (a + b)) Δ) ∧
    (0 < a → OwnOk q (kOf q Δ (a + b)) Δ 1) ∧ (0 < b → OwnOk q (kOf q Δ (a + b)) Δ (-1))

instance (q : ℕ) (kc Δ : ℤ) : Decidable (FreeOk q kc Δ) := by
  unfold FreeOk; infer_instance

instance (q : ℕ) (kc Δ η : ℤ) : Decidable (OwnOk q kc Δ η) := by
  unfold OwnOk; infer_instance

instance (q : ℕ) (Δ : ℤ) (a b : ℕ) : Decidable (TypeOk q Δ a b) := by
  unfold TypeOk; infer_instance

theorem TypeOk.abs_le {q : ℕ} {Δ : ℤ} {a b : ℕ} (h : TypeOk q Δ a b) : |Δ| ≤ q + 1 := by
  obtain ⟨-, -, -, hfree, hown1, hown2⟩ := h
  rcases Nat.lt_or_ge (a + b) (q + 1) with h1 | h1
  · exact le_trans (hfree h1).1 (by linarith)
  · rcases Nat.eq_zero_or_pos a with ha | ha
    · have h2 := (hown2 (by omega)).2.1
      rw [_root_.abs_le] at h2 ⊢
      constructor <;> linarith [h2.1, h2.2]
    · have h2 := (hown1 ha).2.1
      rw [_root_.abs_le] at h2 ⊢
      constructor <;> linarith [h2.1, h2.2]

/-- The owned counts `a + b` of the fibre types with sum `q Δ`. -/
def rset (q : ℕ) (Δ : ℤ) : List ℕ :=
  (List.range (q + 2)).flatMap fun a =>
    ((List.range (q + 2)).filter fun b => decide (TypeOk q Δ a b)).map (a + ·)

theorem mem_rset {q : ℕ} {Δ : ℤ} {a b : ℕ} (h : TypeOk q Δ a b) : a + b ∈ rset q Δ := by
  have hab := h.1
  simp only [rset, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  exact ⟨a, by omega, b, ⟨by omega, h⟩, rfl⟩

/-- `m` values from `R` can add up to `N`. -/
def reach (R : List ℕ) : ℕ → ℕ → Bool
  | 0, N => N == 0
  | m + 1, N => R.any fun r => decide (r ≤ N) && reach R m (N - r)

theorem reach_sum {ι : Type*} (R : List ℕ) (r : ι → ℕ) (s : Finset ι)
    (h : ∀ i ∈ s, r i ∈ R) : reach R s.card (∑ i ∈ s, r i) = true := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reach]
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha, sum_insert ha]
    simp only [reach, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨r a, h a (mem_insert_self a s), by omega, ?_⟩
    rw [Nat.add_sub_cancel_left]
    exact ih fun i hi => h i (mem_insert_of_mem hi)

/-- The row check: for every `t, ε` with `k = q² + c t² + 2 ε t`, the special fibre's owned
count `r₀` (type `t + ε`) and `c − 1` counts of type `t` never fill the `q + 1` classes. -/
def excluded (q c k : ℕ) : Bool :=
  (List.range (2 * q + 3)).all fun i => [(1 : ℤ), -1].all fun ε =>
    !decide ((k : ℤ) = q * q + c * ((i : ℤ) - (q + 1)) ^ 2 + 2 * ε * ((i : ℤ) - (q + 1))) ||
      (rset q ((i : ℤ) - (q + 1) + ε)).all fun r₀ =>
        !reach (rset q ((i : ℤ) - (q + 1))) (c - 1) (q + 1 - r₀)

/-! ### One line of `q` points -/

/-- A line of odd size with values in `{0, ±1}`: `|Y| ≤` support `≤ q`, and an even `Y` leaves
a zero. -/
theorem line_bounds {ι : Type*} (ℓ : Finset ι) (g : ι → ℤ)
    (hg : ∀ y, g y = 0 ∨ g y = 1 ∨ g y = -1) (hodd : ℓ.card % 2 = 1) :
    |∑ y ∈ ℓ, g y| ≤ ∑ y ∈ ℓ, g y ^ 2 ∧ ∑ y ∈ ℓ, g y ^ 2 ≤ ℓ.card ∧
      evenInd (∑ y ∈ ℓ, g y) ≤ ℓ.card - ∑ y ∈ ℓ, g y ^ 2 := by
  have habs : ∀ y, |g y| = g y ^ 2 := fun y => by
    rcases hg y with h | h | h <;> rw [h] <;> norm_num
  have h1 : |∑ y ∈ ℓ, g y| ≤ ∑ y ∈ ℓ, g y ^ 2 :=
    (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun y _ => habs y))
  have h2 : ∑ y ∈ ℓ, g y ^ 2 ≤ ℓ.card := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    exact sum_le_sum fun y _ => by rcases hg y with h | h | h <;> rw [h] <;> norm_num
  refine ⟨h1, h2, ?_⟩
  have hpar : (2 : ℤ) ∣ ∑ y ∈ ℓ, g y ^ 2 - ∑ y ∈ ℓ, g y := by
    rw [← sum_sub_distrib]
    exact dvd_sum fun y _ => by rcases hg y with h | h | h <;> rw [h] <;> norm_num
  have hc : (ℓ.card : ℤ) % 2 = 1 := by exact_mod_cast hodd
  unfold evenInd
  split_ifs with he <;> omega

/-! ### The fibres of an SDS -/

section Fibres

variable {G V : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup V] [Fintype V]
  [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- `q • z = 0` iff `z.2 = 0` on `ZMod n × V` when `n ∣ q` and `q` has no torsion on `V`. -/
theorem nsmul_eq_zero_iff {q n : ℕ} (hn : n ∣ q) (htf : ∀ x : V, q • x = 0 → x = 0)
    (z : ZMod n × V) : q • z = 0 ↔ z.2 = 0 := by
  have h1 : q • z.1 = 0 := by
    rw [nsmul_eq_mul, (CharP.cast_eq_zero_iff (ZMod n) n q).2 hn, zero_mul]
  constructor
  · intro h
    exact htf _ (by simpa using congrArg Prod.snd h)
  · intro h
    exact Prod.ext h1 (by simp [h])

omit [DecidableEq G] [Fintype V] in
/-- The line sums of a class with `r = 1`: `q Y(ψ x) = T(ρ x) + prim(ψ x)`. -/
theorem line_sum {q : ℕ} (hq : 0 < q) (c : Cls G V q) (hr : c.r = 1) (ρ : G →+ V)
    (hρ : ∀ y, (c.ψ y).2 = ρ y) (htf : ∀ x : V, q • x = 0 → x = 0) (f : G → ℤ) (x : G) :
    q * icontract c.ψ f (c.ψ x) = icontract ρ f (ρ x) + prim c.r q (icontract c.ψ f) (c.ψ x) := by
  have hr0 : 0 < c.r := by rw [hr]; norm_num
  rw [prim_icontract hr0 hq htf c.ψ f x, icontract_eq_sum, icontract_eq_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  have e : q • (c.ψ y - c.ψ x) = 0 ↔ ρ y = ρ x := by
    rw [nsmul_eq_zero_iff (by rw [hr, one_mul]) htf, Prod.snd_sub, hρ, hρ, sub_eq_zero]
  by_cases h : ρ y = ρ x
  · rw [ite_eq_left (e.2 h), ite_eq_left h]; ring
  · rw [ite_eq_right (mt e.1 h), ite_eq_right h]; ring

omit [DecidableEq G] [Fintype V] in
/-- Each point of a fibre of `ρ` lies on one line of `ψ`, and the lines have `q` points. -/
theorem sum_lines {H : Type} [AddCommGroup H] [DecidableEq H] (ψ : G →+ H) (ρ : G →+ V)
    (hψρ : ∀ x y, ψ x = ψ y → ρ x = ρ y) {q : ℕ}
    (hline : ∀ x, (univ.filter fun y => ψ y = ψ x).card = q) (c : V) (h : G → ℤ) :
    ∑ x ∈ fibre ρ c, ∑ y ∈ univ.filter (fun y => ψ y = ψ x), h y =
      q * ∑ y ∈ fibre ρ c, h y := by
  have e1 : ∀ x ∈ fibre ρ c, ∑ y ∈ univ.filter (fun y => ψ y = ψ x), h y =
      ∑ y ∈ fibre ρ c, if ψ y = ψ x then h y else 0 := by
    intro x hx
    rw [← sum_filter]
    congr 1
    ext y
    simp only [fibre, mem_filter, mem_univ, true_and] at hx ⊢
    exact ⟨fun hy => ⟨(hψρ y x hy).trans hx, hy⟩, fun hy => hy.2⟩
  rw [sum_congr rfl e1, sum_comm, mul_sum]
  refine sum_congr rfl fun y hy => ?_
  have e2 : (fibre ρ c).filter (fun x => ψ y = ψ x) = univ.filter fun x => ψ x = ψ y := by
    ext x
    simp only [fibre, mem_filter, mem_univ, true_and] at hy ⊢
    exact ⟨fun hx => hx.2.symm, fun hx => ⟨(hψρ x y hx).trans hy, hx.symm⟩⟩
  rw [← sum_filter, sum_const, e2, hline, nsmul_eq_mul]

/-- The fibre types of an SDS under S8's hypotheses (`r = 1` classes, bracket `q² [y = 0]`). -/
theorem IsSDS.fibreTypes {q k i : ℕ} {lam : ℤ} [hq : Fact q.Prime] (hodd : q % 2 = 1)
    {D : G → SignType} (hD : IsSDS k lam D) (hn : (k : ℤ) - lam = (q : ℤ) ^ (2 * 1))
    (hi : 0 < i) (hc : ∀ x : V, q ^ i • x = -x) (cls : Fin (q + 1) → Cls G V q)
    (hr : ∀ j, (cls j).r = 1) (hcert : CycloFacts q 1) (hψ : ∀ j, Function.Surjective (cls j).ψ)
    (ρ : G →+ V) (hρ : ∀ j y, ((cls j).ψ y).2 = ρ y) (hρs : Function.Surjective ρ)
    (hId : ∀ y, ρ y = 0 → bracket cls y = ((q : ℤ) * q) * if y = 0 then 1 else 0)
    (hcard : Fintype.card G = q * q * Fintype.card V) :
    ∃ Δ : V → ℤ, ∃ a b : V → ℕ, (∀ c, TypeOk q (Δ c) (a c) (b c)) ∧
      ∑ c, (a c + b c) = q + 1 ∧ (k : ℤ) = ∑ c, kOf q (Δ c) (a c + b c) ∧
      ∀ c, contract ρ D c = q * Δ c := by
  have hq0 : 0 < q := hq.out.pos
  have hq2 : 2 ≤ q := hq.out.two_le
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast hq0.ne'
  have htf := torsionFree_of_selfConj hi hc
  set f : G → ℤ := fun x => (D x : ℤ) with hf
  have hf3 : ∀ x, f x = 0 ∨ f x = 1 ∨ f x = -1 := fun x => by
    simp only [hf]; cases D x <;> simp
  have hfsq : ∀ x, f x ^ 2 = |f x| := fun x => by
    rcases hf3 x with h | h | h <;> rw [h] <;> norm_num
  -- the block lemma per class
  choose h₀ η hη hY using fun j => FibreBlock.IsSDS.block_cls (a := 1) hD hn hi hc (cls j)
    (by rw [hr j]; norm_num) (by rw [hr j]; exact hcert) (hψ j)
  set own : Fin (q + 1) → G → ℤ := fun j x =>
    if ρ x = (h₀ j).2 then η j * (1 - q * if (cls j).ψ x = h₀ j then 1 else 0) else 0 with hown
  have hprim : ∀ j x, prim (cls j).r q (icontract (cls j).ψ f) ((cls j).ψ x) = q * own j x := by
    intro j x
    rw [hY j, pow_one]
    congr 1
    have e : q • ((cls j).ψ x - h₀ j) = 0 ↔ ρ x = (h₀ j).2 := by
      rw [nsmul_eq_zero_iff (by rw [hr j, one_mul]) htf, Prod.snd_sub, hρ, sub_eq_zero]
    by_cases h : ρ x = (h₀ j).2
    · rw [ite_eq_left (e.2 h), hown]; simp only [ite_eq_left h]
    · rw [ite_eq_right (mt e.1 h), hown]; simp only [ite_eq_right h]
  -- inversion and the line sums
  have hinv : ∀ x, (q : ℤ) * q * f x = icontract ρ f (ρ x) + q * ∑ j, own j x := by
    intro x
    have h1 := inversion hq0 cls ρ hρ (fun j => by rw [hr j]; norm_num) htf hId f x
    have e : ∀ j ∈ (univ : Finset (Fin (q + 1))), ((cls j).r : ℤ) *
        prim (cls j).r q (icontract (cls j).ψ f) ((cls j).ψ x) = q * own j x := fun j _ => by
      rw [hprim j x, hr j, Nat.cast_one, one_mul]
    rw [sum_congr rfl e, ← mul_sum] at h1
    exact h1
  have hTdvd : ∀ c, (q : ℤ) ∣ icontract ρ f c := by
    intro c
    obtain ⟨x, rfl⟩ := hρs c
    exact ⟨q * f x - ∑ j, own j x, by linear_combination -hinv x⟩
  set Δ : V → ℤ := fun c => icontract ρ f c / q with hΔdef
  have hΔ : ∀ c, icontract ρ f c = q * Δ c := fun c => (Int.mul_ediv_cancel' (hTdvd c)).symm
  have hL : ∀ j x, icontract (cls j).ψ f ((cls j).ψ x) = Δ (ρ x) + own j x := by
    intro j x
    have h1 := line_sum hq0 (cls j) (hr j) ρ (hρ j) htf f x
    rw [hprim, hΔ] at h1
    exact mul_left_cancel₀ hqz (by linear_combination h1)
  have hinv' : ∀ x, (q : ℤ) * f x = Δ (ρ x) + ∑ j, own j x := by
    intro x
    have h1 := hinv x
    rw [hΔ] at h1
    exact mul_left_cancel₀ hqz (by linear_combination h1)
  -- sizes
  have hF : ∀ c, (fibre ρ c).card = q * q := fun c => card_fibre_eq hρs hcard c
  have hlinecard : ∀ j z, (univ.filter fun y => (cls j).ψ y = z).card = q := by
    intro j z
    have : NeZero ((cls j).r * q) := ⟨by rw [hr j]; omega⟩
    have hc' : Fintype.card G = q * Fintype.card (ZMod ((cls j).r * q) × V) := by
      rw [Fintype.card_prod, ZMod.card, hr j, hcard]; ring
    exact card_fibre_eq (hψ j) hc' z
  have hψρ : ∀ j x y, (cls j).ψ x = (cls j).ψ y → ρ x = ρ y := fun j x y h => by
    rw [← hρ j x, ← hρ j y, h]
  -- the owned points of a class in a fibre
  have hM : ∀ j, ((fibre ρ (h₀ j).2).filter fun x => (cls j).ψ x = h₀ j).card = q := by
    intro j
    refine Eq.trans ?_ (hlinecard j (h₀ j))
    congr 1
    ext x
    simp only [fibre, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨by rw [← hρ j x, h], h⟩⟩
  have hMc : ∀ j, ((fibre ρ (h₀ j).2).filter fun x => ¬ (cls j).ψ x = h₀ j).card = q * q - q := by
    intro j
    have h2 := card_filter_add_card_filter_not (s := fibre ρ (h₀ j).2)
      (fun x => (cls j).ψ x = h₀ j)
    rw [hM, hF] at h2
    omega
  have hsplit : ∀ j c (φ : ℤ → ℤ), ∑ x ∈ fibre ρ c, φ (own j x) = if (h₀ j).2 = c then
      q * φ (η j * (1 - q)) + (q * q - q) * φ (η j) else q * q * φ 0 := by
    intro j c φ
    split_ifs with hjc
    · subst hjc
      have e : ∀ x ∈ fibre ρ (h₀ j).2, φ (own j x) =
          if (cls j).ψ x = h₀ j then φ (η j * (1 - q)) else φ (η j) := by
        intro x hx
        have hx' : ρ x = (h₀ j).2 := (mem_filter.1 hx).2
        simp only [hown, ite_eq_left hx']
        split_ifs <;> ring_nf
      rw [sum_congr rfl e, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hM, hMc j]
      have hqq : q ≤ q * q := Nat.le_mul_of_pos_left q hq0
      push_cast [Nat.cast_sub hqq]
      ring
    · have e : ∀ x ∈ fibre ρ c, φ (own j x) = φ 0 := by
        intro x hx
        have hx' : ρ x = c := (mem_filter.1 hx).2
        have hne : ¬ ρ x = (h₀ j).2 := by rw [hx']; exact Ne.symm hjc
        simp only [hown, ite_eq_right hne]
      rw [sum_congr rfl e, sum_const, hF, nsmul_eq_mul]
      push_cast
      ring
  -- line bounds summed over a class
  have hpt : ∀ j x, |icontract (cls j).ψ f ((cls j).ψ x)| ≤ q := by
    intro j x
    have hb := line_bounds (univ.filter fun y => (cls j).ψ y = (cls j).ψ x) f hf3
      (by rw [hlinecard]; exact hodd)
    rw [hlinecard] at hb
    exact hb.1.trans hb.2.1
  set kc : V → ℤ := fun c => ∑ x ∈ fibre ρ c, f x ^ 2 with hkc
  have hS1 : ∀ j c, ∑ x ∈ fibre ρ c, |icontract (cls j).ψ f ((cls j).ψ x)| ≤ q * kc c := by
    intro j c
    rw [hkc, ← sum_lines (cls j).ψ ρ (hψρ j) (fun x => hlinecard j _) c]
    refine sum_le_sum fun x _ => ?_
    exact (line_bounds _ f hf3 (by rw [hlinecard]; exact hodd)).1
  have hS2 : ∀ j c, ∑ x ∈ fibre ρ c, evenInd (icontract (cls j).ψ f ((cls j).ψ x)) ≤
      q * (q * q - kc c) := by
    intro j c
    have e : (q : ℤ) * (q * q - kc c) =
        ∑ x ∈ fibre ρ c, ((q : ℤ) - ∑ y ∈ univ.filter (fun y => (cls j).ψ y = (cls j).ψ x),
          f y ^ 2) := by
      rw [sum_sub_distrib, sum_lines (cls j).ψ ρ (hψρ j) (fun x => hlinecard j _) c, sum_const,
        hF, nsmul_eq_mul, hkc]
      push_cast
      ring
    rw [e]
    refine sum_le_sum fun x _ => ?_
    have hb := line_bounds (univ.filter fun y => (cls j).ψ y = (cls j).ψ x) f hf3
      (by rw [hlinecard]; exact hodd)
    rw [hlinecard] at hb
    exact hb.2.2
  -- line sums on a fibre through `own`
  have hLc : ∀ j c x, x ∈ fibre ρ c → icontract (cls j).ψ f ((cls j).ψ x) = Δ c + own j x := by
    intro j c x hx
    rw [hL, (mem_filter.1 hx).2]
  have hsum_abs : ∀ j c, ∑ x ∈ fibre ρ c, |icontract (cls j).ψ f ((cls j).ψ x)| =
      ∑ x ∈ fibre ρ c, |Δ c + own j x| := fun j c => sum_congr rfl fun x hx => by rw [hLc j c x hx]
  have hsum_even : ∀ j c, ∑ x ∈ fibre ρ c, evenInd (icontract (cls j).ψ f ((cls j).ψ x)) =
      ∑ x ∈ fibre ρ c, evenInd (Δ c + own j x) := fun j c =>
    sum_congr rfl fun x hx => by rw [hLc j c x hx]
  -- the counts
  set a : V → ℕ := fun c => (univ.filter fun j => (h₀ j).2 = c ∧ η j = 1).card with ha
  set b : V → ℕ := fun c => (univ.filter fun j => (h₀ j).2 = c ∧ η j = -1).card with hb
  have hab : ∀ c, (univ.filter fun j => (h₀ j).2 = c).card = a c + b c := by
    intro c
    have h1 := card_filter_add_card_filter_not (s := univ.filter fun j => (h₀ j).2 = c)
      (fun j => η j = 1)
    rw [← h1, filter_filter, filter_filter, ha, hb]
    congr 2
    ext j
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (hη j).resolve_left h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]; norm_num⟩
  have hsumη : ∀ c, ∑ j, (if (h₀ j).2 = c then η j else 0) = (a c : ℤ) - b c := by
    intro c
    rw [← sum_filter, ← sum_filter_add_sum_filter_not _ (fun j => η j = 1), filter_filter,
      filter_filter]
    have e1 : ∀ j ∈ univ.filter (fun j => (h₀ j).2 = c ∧ η j = 1), η j = 1 :=
      fun j hj => (mem_filter.1 hj).2.2
    have e2 : ∀ j ∈ univ.filter (fun j => (h₀ j).2 = c ∧ ¬ η j = 1), η j = -1 :=
      fun j hj => (hη j).resolve_left (mem_filter.1 hj).2.2
    rw [sum_congr rfl e1, sum_congr rfl e2, sum_const, sum_const, ha, hb]
    have e3 : (univ.filter fun j => (h₀ j).2 = c ∧ ¬ η j = 1) =
        univ.filter fun j => (h₀ j).2 = c ∧ η j = -1 := by
      ext j
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, (hη j).resolve_left h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]; norm_num⟩
    rw [e3]
    simp [sub_eq_add_neg]
  -- the support of a fibre
  have hkform : ∀ c, kc c = kOf q (Δ c) (a c + b c) := by
    intro c
    have hown_sum : ∀ j, ∑ x ∈ fibre ρ c, f x * own j x =
        if (h₀ j).2 = c then (q : ℤ) * (q - 1) else 0 := by
      intro j
      split_ifs with hjc
      · subst hjc
        have e : ∀ x ∈ fibre ρ (h₀ j).2, f x * own j x =
            η j * f x - q * η j * (if (cls j).ψ x = h₀ j then f x else 0) := by
          intro x hx
          simp only [hown, ite_eq_left (mem_filter.1 hx).2]
          split_ifs <;> ring
        rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, ← mul_sum, ← sum_filter]
        obtain ⟨x₀, hx₀⟩ := hψ j (h₀ j)
        have hx₀F : x₀ ∈ fibre ρ (h₀ j).2 := by
          simp only [fibre, mem_filter, mem_univ, true_and]; rw [← hρ j x₀, hx₀]
        have e2 : ((fibre ρ (h₀ j).2).filter fun x => (cls j).ψ x = h₀ j) =
            univ.filter fun x => (cls j).ψ x = (cls j).ψ x₀ := by
          ext x
          simp only [fibre, mem_filter, mem_univ, true_and, hx₀]
          exact ⟨fun h => h.2, fun h => ⟨by rw [← hρ j x, h], h⟩⟩
        have hY0 := hLc j _ x₀ hx₀F
        have hown0 : own j x₀ = η j * (1 - q) := by
          simp only [hown, ite_eq_left (mem_filter.1 hx₀F).2, ite_eq_left hx₀, mul_one]
        rw [e2]
        change η j * icontract ρ f (h₀ j).2 - q * η j * icontract (cls j).ψ f ((cls j).ψ x₀) = _
        rw [hY0, hown0, hΔ]
        rcases hη j with h | h <;> rw [h] <;> ring
      · refine sum_eq_zero fun x hx => ?_
        have hne : ¬ ρ x = (h₀ j).2 := by rw [(mem_filter.1 hx).2]; exact Ne.symm hjc
        simp only [hown, ite_eq_right hne, mul_zero]
    have e : (q : ℤ) * q * kc c = ∑ x ∈ fibre ρ c, f x * ((q : ℤ) * q * f x) := by
      rw [hkc, mul_sum]
      exact sum_congr rfl fun x _ => by ring
    have e2 : ∑ x ∈ fibre ρ c, f x * ((q : ℤ) * q * f x) =
        q * Δ c * (q * Δ c) + q * ∑ j, ∑ x ∈ fibre ρ c, f x * own j x := by
      have e3 : ∀ x ∈ fibre ρ c, f x * ((q : ℤ) * q * f x) =
          f x * (q * Δ c) + q * ∑ j, f x * own j x := by
        intro x hx
        rw [hinv x, (mem_filter.1 hx).2, hΔ, mul_add, mul_sum, mul_sum, mul_sum]
        congr 1
        exact sum_congr rfl fun j _ => by ring
      rw [sum_congr rfl e3, sum_add_distrib, ← sum_mul, ← mul_sum, sum_comm]
      congr 1
      change icontract ρ f c * _ = _
      rw [hΔ]
    rw [e2] at e
    simp only [hown_sum, ← sum_filter, sum_const, nsmul_eq_mul, hab] at e
    unfold kOf
    apply mul_left_cancel₀ (mul_ne_zero hqz hqz)
    push_cast at e ⊢
    linear_combination e
  have hownOk : ∀ j c, (h₀ j).2 = c → ∀ e : ℤ, η j = e →
      OwnOk q (kOf q (Δ c) (a c + b c)) (Δ c) e := by
    intro j c hjc e he
    subst hjc
    have hq' : (0 : ℤ) < q := by exact_mod_cast hq0
    obtain ⟨x₀, hx₀⟩ := hψ j (h₀ j)
    have hx₀F : x₀ ∈ fibre ρ (h₀ j).2 := by
      simp only [fibre, mem_filter, mem_univ, true_and]; rw [← hρ j x₀, hx₀]
    have hpos : 0 < ((fibre ρ (h₀ j).2).filter fun x => ¬ (cls j).ψ x = h₀ j).card := by
      rw [hMc j]
      have : q < q * q := by nlinarith
      omega
    obtain ⟨x₂, hx₂⟩ := card_pos.1 hpos
    have hx₂F : x₂ ∈ fibre ρ (h₀ j).2 := (mem_filter.1 hx₂).1
    have hA := hpt j x₀
    have hB := hpt j x₂
    rw [hLc j _ x₀ hx₀F] at hA
    rw [hLc j _ x₂ hx₂F] at hB
    have hown0 : own j x₀ = e * (1 - q) := by
      simp only [hown, ite_eq_left (mem_filter.1 hx₀F).2, ite_eq_left hx₀, mul_one, he]
    have hown2 : own j x₂ = e := by
      simp only [hown, ite_eq_left (mem_filter.1 hx₂F).2, ite_eq_right (mem_filter.1 hx₂).2,
        mul_zero, sub_zero, mul_one, he]
    rw [hown0] at hA
    rw [hown2] at hB
    have h1 := hS1 j (h₀ j).2
    have h2 := hS2 j (h₀ j).2
    rw [hsum_abs j _] at h1
    rw [hsum_even j _] at h2
    rw [hsplit j _ (fun o => |Δ (h₀ j).2 + o|), ite_eq_left rfl, he] at h1
    rw [hsplit j _ (fun o => evenInd (Δ (h₀ j).2 + o)), ite_eq_left rfl, he] at h2
    rw [← hkform]
    refine ⟨hA, hB, le_of_mul_le_mul_left (by linear_combination h1) hq',
      le_of_mul_le_mul_left (by linear_combination h2) hq'⟩
  refine ⟨Δ, a, b, fun c => ?_, ?_, ?_, fun c => hΔ c⟩
  · -- the type of the fibre `c`
    obtain ⟨x₁, hx₁⟩ := hρs c
    have hx₁F : x₁ ∈ fibre ρ c := by simp [fibre, hx₁]
    have hkle : kc c ≤ q * q := by
      have hb := line_bounds (fibre ρ c) f hf3 (by rw [hF]; simp [Nat.mul_mod, hodd])
      rw [hF] at hb
      push_cast at hb
      exact hb.2.1
    have habq : a c + b c ≤ q + 1 := by
      rw [← hab c]
      exact (card_filter_le _ _).trans (by simp)
    refine ⟨habq, by rw [← hkform]; exact hkle, ?_, ?_, ?_, ?_⟩
    · -- integrality
      have h1 := hinv' x₁
      rw [hx₁] at h1
      have h2 : ∑ j, own j x₁ = ((a c : ℤ) - b c) -
          q * ∑ j, (if (h₀ j).2 = c then η j * (if (cls j).ψ x₁ = h₀ j then 1 else 0) else 0) := by
        rw [← hsumη, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun j _ => ?_
        simp only [hown, hx₁, eq_comm (a := c)]
        split_ifs <;> ring
      rw [h2] at h1
      exact ⟨f x₁ + ∑ j, (if (h₀ j).2 = c then η j * (if (cls j).ψ x₁ = h₀ j then 1 else 0)
        else 0), by linear_combination -h1⟩
    · -- a class the fibre does not own
      intro hlt
      have hex : ∃ j, (h₀ j).2 ≠ c := by
        by_contra hcon
        push Not at hcon
        have h1 : (univ.filter fun j => (h₀ j).2 = c).card = q + 1 := by
          rw [filter_true_of_mem fun j _ => hcon j, card_univ, Fintype.card_fin]
        rw [hab] at h1
        omega
      obtain ⟨j, hj⟩ := hex
      have h1 := hS1 j c
      have h2 := hS2 j c
      have h3 := hpt j x₁
      rw [hsum_abs j c] at h1
      rw [hsum_even j c] at h2
      rw [hLc j c x₁ hx₁F] at h3
      rw [hsplit j c (fun o => |Δ c + o|), ite_eq_right hj] at h1
      rw [hsplit j c (fun o => evenInd (Δ c + o)), ite_eq_right hj] at h2
      have h3' : own j x₁ = 0 := by
        have hne : ¬ ρ x₁ = (h₀ j).2 := by rw [hx₁]; exact Ne.symm hj
        simp only [hown, ite_eq_right hne]
      rw [h3', add_zero] at h3
      simp only [add_zero] at h1 h2
      rw [← hkform]
      have hq' : (0 : ℤ) < q := by exact_mod_cast hq0
      refine ⟨h3, le_of_mul_le_mul_left (by linear_combination h1) hq',
        le_of_mul_le_mul_left (by linear_combination h2) hq'⟩
    · -- an owned class of sign `+1`
      intro ha0
      obtain ⟨j, hj⟩ := card_pos.1 ha0
      exact hownOk j c (mem_filter.1 hj).2.1 1 (mem_filter.1 hj).2.2
    · -- an owned class of sign `−1`
      intro hb0
      obtain ⟨j, hj⟩ := card_pos.1 hb0
      exact hownOk j c (mem_filter.1 hj).2.1 (-1) (mem_filter.1 hj).2.2
  · have h1 := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin (q + 1)))) (t := univ)
      (f := fun j => (h₀ j).2) (fun _ _ => mem_univ _)
    rw [card_univ, Fintype.card_fin] at h1
    rw [h1]
    exact sum_congr rfl fun c _ => (hab c).symm
  · calc (k : ℤ) = ∑ x, |f x| := hD.sum_abs.symm
      _ = ∑ x, f x ^ 2 := sum_congr rfl fun x _ => (hfsq x).symm
      _ = ∑ c, kc c := (sum_fibre ρ _).symm
      _ = _ := sum_congr rfl fun c _ => hkform c

omit [AddCommGroup V] in
/-- `Σ_c (t + ε [c = c₀])² = |V| t² + 2 t ε + ε²`. -/
theorem sum_sq_rigid (t ε : ℤ) (c₀ : V) :
    ∑ c, (t + if c = c₀ then ε else 0) ^ 2 = Fintype.card V * t ^ 2 + 2 * t * ε + ε ^ 2 := by
  have e : ∀ c, (t + if c = c₀ then ε else 0) ^ 2 =
      t ^ 2 + 2 * t * (if c = c₀ then ε else 0) + (if c = c₀ then ε ^ 2 else 0) := fun c => by
    split_ifs <;> ring
  simp only [e, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true, sum_const,
    card_univ, nsmul_eq_mul]

/-- S8: no SDS when the row check `excluded q c k` holds (`c = |V|`). -/
theorem not_hasSDS {q k i c : ℕ} {lam : ℤ} [hq : Fact q.Prime] (hodd : q % 2 = 1)
    (hn : (k : ℤ) - lam = (q : ℤ) ^ (2 * 1)) (hi : 0 < i) (hc : ∀ x : V, q ^ i • x = -x)
    (cls : Fin (q + 1) → Cls G V q) (hr : ∀ j, (cls j).r = 1) (hcert : CycloFacts q 1)
    (hψ : ∀ j, Function.Surjective (cls j).ψ) (ρ : G →+ V) (hρ : ∀ j y, ((cls j).ψ y).2 = ρ y)
    (hρs : Function.Surjective ρ)
    (hId : ∀ y, ρ y = 0 → bracket cls y = ((q : ℤ) * q) * if y = 0 then 1 else 0)
    (hcV : Fintype.card V = c) (hcard : Fintype.card G = q * q * c)
    (hcop : IsCoprime (c : ℤ) q) (hV : 2 ≤ c) (hex : excluded q c k = true) :
    ¬ HasSDS G k lam := by
  rintro ⟨D, hD⟩
  subst hcV
  obtain ⟨Δ, a, b, htype, hsum, hk, hT⟩ :=
    IsSDS.fibreTypes hodd hD hn hi hc cls hr hcert hψ ρ hρ hρs hId hcard
  have hq0 : q ≠ 0 := hq.out.ne_zero
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast hq0
  obtain ⟨b₀, c₀, ε, hε, hb, -⟩ := FibreBlock.IsSDS.rigid_fibres hD hρs (q := q)
    (by rw [hn]; ring) hq0 (fun p hp hpq => ⟨i, hi, by
      rw [(Nat.prime_dvd_prime_iff_eq hp hq.out).1 (Int.natCast_dvd_natCast.1 hpq)]
      exact hc⟩) hcop hV
  obtain ⟨c₁, hc₁⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) c₀
  set t := Δ c₁ with htdef
  have hb₀ : b₀ = q * t := by
    have h1 := hb c₁
    rw [hT, ite_eq_right hc₁] at h1
    linarith
  have hΔc : ∀ c, Δ c = t + if c = c₀ then ε else 0 := by
    intro c
    have h1 := hb c
    rw [hT, hb₀] at h1
    apply mul_left_cancel₀ hqz
    split_ifs at h1 ⊢ <;> linarith
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hkeq : (k : ℤ) = q * q + Fintype.card V * t ^ 2 + 2 * ε * t := by
    have e : ∑ c, kOf q (Δ c) (a c + b c) =
        ∑ c, (t + if c = c₀ then ε else 0) ^ 2 + ((q : ℤ) - 1) * ((∑ c, (a c + b c) : ℕ) : ℤ) := by
      unfold kOf
      rw [sum_add_distrib, ← mul_sum, Nat.cast_sum]
      simp only [hΔc]
    rw [hk, e, sum_sq_rigid, hsum, hε2]
    push_cast
    ring
  have ht := (htype c₁).abs_le
  rw [_root_.abs_le] at ht
  have hi0 : 0 ≤ t + (q + 1) := by linarith
  have hi' : ((t + (q + 1)).toNat : ℤ) = t + (q + 1) := Int.toNat_of_nonneg hi0
  have hmem : (t + (q + 1)).toNat ∈ List.range (2 * q + 3) := List.mem_range.2 (by omega)
  have h1 := List.all_eq_true.1 hex _ hmem
  have h2 := List.all_eq_true.1 h1 ε (by rcases hε with rfl | rfl <;> simp)
  have ht' : (((t + (q + 1)).toNat : ℕ) : ℤ) - (q + 1) = t := by rw [hi']; ring
  rw [ht'] at h2
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.all_eq_true] at h2
  rcases h2 with h2 | h2
  · exact h2 hkeq
  · have hm := mem_rset (htype c₀)
    rw [hΔc c₀, ite_eq_left rfl] at hm
    have h3 := h2 _ hm
    have hs := reach_sum (rset q t) (fun c => a c + b c) (univ.erase c₀) (fun c hc => by
      have hm' := mem_rset (htype c)
      rwa [hΔc c, ite_eq_right (ne_of_mem_erase hc), add_zero] at hm')
    rw [card_erase_of_mem (mem_univ _), card_univ] at hs
    have hsplit := add_sum_erase univ (fun c => a c + b c) (mem_univ c₀)
    rw [hsum] at hsplit
    have e : q + 1 - (a c₀ + b c₀) = ∑ c ∈ univ.erase c₀, (a c + b c) := by omega
    rw [e, hs] at h3
    exact Bool.noConfusion h3

end Fibres

/-! ### Rows given as data -/

section Data

open MaRows

variable {ms : List ℕ} {v : ℕ} {vs : List ℕ} [Fintype (Grp ms)] [Fintype (Grp (v :: vs))]

/-- S8 on a row given as data (`FibreData`): the `q + 1` classes with `r = 1`, `ρ`, the
bracket `q² [y = 0]` on `ker ρ`, and the row check. -/
theorem not_hasSDS_data {k : ℕ} {lam : ℤ} {q i c : ℕ} [hq : Fact q.Prime] (hodd : q % 2 = 1)
    (data : Fin (q + 1) → ClsData) (vA Pρ : List (List ℕ)) (hρ : MapOk ms (v :: vs) vA)
    (hρs : SurjCert ms (v :: vs) vA Pρ) (hok : ∀ j, (data j).Ok ms v vs vA q)
    (hr : ∀ j, (data j).r = 1) (hn : (k : ℤ) - lam = (q : ℤ) ^ (2 * 1)) (hi : 0 < i)
    (hc : ∀ x : Grp (v :: vs), q ^ i • x = -x)
    (hId : ∀ y, linMap ms (v :: vs) vA hρ y = 0 →
      bracket (fun j => (data j).toCls (hok j)) y = ((q : ℤ) * q) * if y = 0 then 1 else 0)
    (hcV : Fintype.card (Grp (v :: vs)) = c) (hcard : Fintype.card (Grp ms) = q * q * c)
    (hcop : IsCoprime (c : ℤ) q) (hV : 2 ≤ c) (hex : excluded q c k = true) :
    ¬ HasSDS (Grp ms) k lam := by
  have hcert : CycloFacts q 1 := by
    have h := cycloFacts_of_mem_maPairs (hok 0).2.2.2.2
    rwa [hr 0] at h
  exact not_hasSDS hodd hn hi hc (fun j => (data j).toCls (hok j)) hr hcert
    (fun j => linMap_surjective _ (hok j).2.1) (linMap ms (v :: vs) vA hρ)
    (fun j y => linMap_snd (hok j).1 hρ (hok j).2.2.2.1 y) (linMap_surjective hρ hρs) hId hcV
    hcard hcop hV hex

end Data

end LineBlocks

end SignedDifferenceSets
