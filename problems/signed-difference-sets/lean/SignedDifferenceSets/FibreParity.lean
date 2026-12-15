module

public import SignedDifferenceSets.FibreCount

/-!
# Rule Z2 by parity: (486, 481, 400) on `U × ZMod 2`, `|U| = 243` (F3, hand-over H130)

`p = 3`, `m = 9`, two fibres, `A` with sum `225` (`s ≥ 0`; `B` then has `216`), five zeros in
all. With `n(w)` the zeros over `w`, a coset sum is `|fibre| − n − 2 (minus points)`, so
`prim(z) ≡ Σ_t n(z + t u) − 3 n(z)` mod 2 (`prim_parity`): `0` off the owning fibre, `9 η` (odd)
on the owned coset off `h₀`. The bracket gives `Σ_j r_j = 121` at `0` and `Σ_{ψ_j g = 0} r_j ≤ 40`
at `g ≠ 0` in `ker ρ` (`bracket_zero`, `sum_r_ker_le`). Parseval puts `z_A ∈ {0, 2, 4}` zeros on
`A` (`R_A = 52, 49, 46`). `z_A = 0`: an owned class of `A` sees no zeros, so `9 η` is even.
`z_A = 2` (zeros `a`, `b`): every class of `B` has `ψ a = ψ b`, so `72 = R_B ≤ 40`. `z_A = 4`:
`B` has one zero `x₀`, and a class of `A` breaks the parity on `B` at `ψ x₀ + u`
(`false_of_parity243`).
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets

namespace FibreBlock

variable {G V : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup V] [Fintype V]
  [DecidableEq V]

/-- The zeros of `D` over `w`. -/
def nz {H : Type} [AddCommGroup H] [DecidableEq H] (ψ : G →+ H) (D : G → SignType) (w : H) :
    ℤ :=
  ∑ x ∈ univ.filter (fun x => ψ x = w), if D x = 0 then 1 else 0

/-- The minus points of `D` over `w`. -/
def mz {H : Type} [AddCommGroup H] [DecidableEq H] (ψ : G →+ H) (D : G → SignType) (w : H) :
    ℤ :=
  ∑ x ∈ univ.filter (fun x => ψ x = w), if D x = -1 then 1 else 0

omit [DecidableEq G] in
/-- A coset sum: `|fibre| − zeros − 2 · minus points`. -/
theorem icontract_sign_eq {H : Type} [AddCommGroup H] [DecidableEq H] {ψ : G →+ H}
    (hψ : Function.Surjective ψ) (D : G → SignType) (w : H) :
    icontract ψ (fun x => (D x : ℤ)) w = (fibre ψ 0).card - nz ψ D w - 2 * mz ψ D w := by
  rw [← card_fibre hψ w, fibre, card_eq_sum_ones, Nat.cast_sum, icontract, nz, mz, mul_sum,
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  cases D x <;> decide

omit [DecidableEq G] [Fintype V] in
/-- `prim` mod 2 counts zeros: `prim(z) = Σ_t n(z + t u) − 3 n(z) + 2 q`. -/
theorem prim_parity {r : ℕ} {ψ : G →+ ZMod (r * 3) × V} (hψ : Function.Surjective ψ)
    (D : G → SignType) (z : ZMod (r * 3) × V) :
    ∃ q : ℤ, prim r 3 (icontract ψ fun x => (D x : ℤ)) z =
      ∑ t ∈ range 3, nz ψ D (z + t • pgen r 3) - 3 * nz ψ D z + 2 * q := by
  refine ⟨∑ t ∈ range 3, mz ψ D (z + t • pgen r 3) - 3 * mz ψ D z, ?_⟩
  unfold prim cosetSum
  simp only [icontract_sign_eq hψ D, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    ← mul_sum]
  push_cast
  ring

omit [Fintype G] [DecidableEq G] [Fintype V] in
/-- The bracket at `0`: `N = 1 + (p − 1) Σ_j r_j`. -/
theorem bracket_zero {p J : ℕ} (cls : Fin J → Cls G V p) :
    bracket cls 0 = 1 + ((p : ℤ) - 1) * ∑ j, ((cls j).r : ℤ) := by
  unfold bracket
  rw [mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [map_zero, smul_zero, ite_eq_left rfl]
  push_cast
  ring

omit [Fintype G] [DecidableEq G] [Fintype V] in
/-- The bracket at `g ≠ 0` of `ker ρ` (value `0`): `p Σ_{ψ_j g = 0} r_j ≤ Σ_j r_j − 1`. -/
theorem sum_r_ker_le {p J : ℕ} (cls : Fin J → Cls G V p) {g : G} (hg : bracket cls g = 0) :
    (p : ℤ) * ∑ j, (if (cls j).ψ g = 0 then ((cls j).r : ℤ) else 0) ≤
      ∑ j, ((cls j).r : ℤ) - 1 := by
  unfold bracket at hg
  have h1 : ∀ j, (if p • (cls j).ψ g = 0 then ((cls j).r : ℤ) else 0) ≤ (cls j).r :=
    fun j => by split_ifs <;> simp
  have h2 := sum_le_sum fun j (_ : j ∈ univ) => h1 j
  have e : ∑ j, ((((cls j).r * p : ℕ) : ℤ) * (if (cls j).ψ g = 0 then 1 else 0) -
      ((cls j).r : ℤ) * (if p • (cls j).ψ g = 0 then 1 else 0)) =
      (p : ℤ) * ∑ j, (if (cls j).ψ g = 0 then ((cls j).r : ℤ) else 0) -
        ∑ j, (if p • (cls j).ψ g = 0 then ((cls j).r : ℤ) else 0) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    split_ifs <;> ring
  rw [e] at hg
  linarith

omit [DecidableEq G] [Fintype V] in
/-- Zeros over `w` from the set `S` of the fibre's zeros. -/
theorem nz_eq_of_zeros {r : ℕ} {ψ : G →+ ZMod (r * 3) × V} {ρ : G →+ V}
    (hψρ : ∀ y, (ψ y).2 = ρ y) (D : G → SignType) {c : V} (S : Finset G)
    (hS : ∀ x, ρ x = c → (D x = 0 ↔ x ∈ S)) {w : ZMod (r * 3) × V} (hw : w.2 = c) :
    nz ψ D w = ∑ x ∈ S, if ψ x = w then 1 else 0 := by
  classical
  have hSu : S = univ.filter (fun x => x ∈ S) := by ext x; simp
  unfold nz
  rw [sum_filter, hSu, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : ψ x = w
  · have hx : ρ x = c := by rw [← hψρ, h, hw]
    rw [ite_eq_left h, ite_eq_left h]
    by_cases hs : x ∈ S
    · rw [ite_eq_left ((hS x hx).2 hs), ite_eq_left hs]
    · rw [ite_eq_right (fun h0 => hs ((hS x hx).1 h0)), ite_eq_right hs]
  · rw [ite_eq_right h, ite_eq_right h]
    split_ifs <;> rfl

omit [Fintype V] [DecidableEq V] in
theorem snd_add_nsmul_pgen {r : ℕ} (w : ZMod (r * 3) × V) (t : ℕ) :
    (w + t • pgen r 3).2 = w.2 := by
  rw [Prod.snd_add, nsmul_pgen, add_zero]

omit [Fintype V] [DecidableEq V] in
theorem pgen_ne_zero {r : ℕ} (hr : 0 < r) : (pgen r 3 : ZMod (r * 3) × V) ≠ 0 := fun h => by
  have h1 : 1 • (pgen r 3 : ZMod (r * 3) × V) = 0 • pgen r 3 := by rw [one_nsmul, zero_nsmul, h]
  exact absurd (nsmul_pgen_inj hr (by norm_num) (by norm_num) h1) (by norm_num)

omit [Fintype V] in
/-- (486, 481, 400) on `U × V`, `|U| = 243`, `|V| = 2`: see the module doc. -/
theorem false_of_parity243 {k i J : ℕ} {lam : ℤ} [Finite V] {D : G → SignType} (hD : IsSDS k lam D)
    (hn : (k : ℤ) - lam = (3 : ℕ) ^ (2 * 2)) (hk : k = 481) (hG : Fintype.card G = 486)
    (hi : 0 < i) (hc : ∀ x : V, 3 ^ i • x = -x) (cls : Fin J → Cls G V 3)
    (hr : ∀ j, 0 < (cls j).r) (hcert : ∀ j, CycloFacts 3 (cls j).r)
    (hψ : ∀ j, Function.Surjective (cls j).ψ) (ρ : G →+ V) (hρ : ∀ j y, ((cls j).ψ y).2 = ρ y)
    (hId : ∀ y, ρ y = 0 → bracket cls y = 243 * if y = 0 then 1 else 0)
    (hρc : ∀ c, (fibre ρ c).card = 243) (cA cB : V) (hAB : cA ≠ cB)
    (hV : ∀ c, c = cA ∨ c = cB) (hTA : contract ρ D cA = 225) :
    False := by
  have : Fintype V := Fintype.ofFinite V
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have htf := torsionFree_of_selfConj hi hc
  choose h₀ η hη hY using fun j => IsSDS.block_cls (a := 2) hD hn hi hc (cls j) (hr j)
    (hcert j) (hψ j)
  -- `Σ r = 121`
  have hsumr : ∑ j, ((cls j).r : ℤ) = 121 := by
    have := bracket_zero cls
    rw [hId 0 (map_zero ρ), ite_eq_left rfl] at this
    push_cast at this
    linarith
  -- what each fibre owns
  obtain ⟨R, hR⟩ : ∃ R : V → ℤ,
      R = fun c => ∑ j, if (h₀ j).2 = c then ((cls j).r : ℤ) else 0 := ⟨_, rfl⟩
  have hRsum : R cA + R cB = 121 := by
    rw [hR, ← hsumr, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases hV (h₀ j).2 with h | h
    · rw [ite_eq_left h, ite_eq_right (by rw [h]; exact hAB), add_zero]
    · rw [ite_eq_right (by rw [h]; exact Ne.symm hAB), ite_eq_left h, zero_add]
  have hown : ∀ c, 0 < R c → ∃ j, (h₀ j).2 = c := fun c hc0 => by
    by_contra hcon
    push Not at hcon
    have : R c = 0 := by rw [hR]; exact sum_eq_zero fun j _ => ite_eq_right (hcon j)
    omega
  -- zeros per fibre
  obtain ⟨Z, hZ⟩ : ∃ Z : V → ℤ,
      Z = fun c => ∑ x ∈ univ.filter (fun x => ρ x = c), if D x = 0 then 1 else 0 := ⟨_, rfl⟩
  have hZ0 : ∀ c, 0 ≤ Z c := fun c => by
    rw [hZ]; exact sum_nonneg fun x _ => by split_ifs <;> norm_num
  -- Parseval: `243 (243 − Z) = t² + 162 R`
  have hpars := parseval (a := 2) (by norm_num) cls ρ hρ hr htf hId (fun x => (D x : ℤ)) h₀ η
    hη hY
  have hparsR : ∀ c, 243 * (243 - Z c) =
      contract ρ D c * contract ρ D c + 162 * R c := fun c => by
    have hK : ∑ x ∈ univ.filter (fun x => ρ x = c), (D x : ℤ) * (D x : ℤ) = 243 - Z c := by
      have e : ∀ x, (D x : ℤ) * (D x : ℤ) = 1 - (if D x = 0 then 1 else 0) := fun x => by
        cases D x <;> decide
      rw [sum_congr rfl fun x _ => e x, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hZ]
      change (((fibre ρ c).card : ℕ) : ℤ) - _ = _
      rw [hρc c]
      rfl
    rw [← hK, hpars c, hR, mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    split_ifs
    · push_cast; ring
    · ring
  -- five zeros in all
  have huniv : (univ : Finset V) = {cA, cB} := by
    ext c
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact hV c
  have hZsum : Z cA + Z cB = 5 := by
    have h1 := sum_fiberwise univ ρ (fun x => if D x = 0 then (1 : ℤ) else 0)
    rw [huniv, sum_pair hAB] at h1
    have h2 : ∑ x, (if D x = 0 then (1 : ℤ) else 0) = 5 := by
      have h3 : ∑ x, (if D x = 0 then (1 : ℤ) else 0) +
          ∑ x, (if D x ≠ 0 then (1 : ℤ) else 0) = 486 := by
        rw [← sum_add_distrib]
        have e : ∀ x, (if D x = 0 then (1 : ℤ) else 0) + (if D x ≠ 0 then 1 else 0) = 1 :=
          fun x => by by_cases h : D x = 0 <;> simp [h]
        rw [sum_congr rfl fun x _ => e x, sum_const, card_univ, hG]
        norm_num
      have h4 : ∑ x, (if D x ≠ 0 then (1 : ℤ) else 0) = 481 := by
        rw [sum_boole, hD.1, hk]
        norm_num
      linarith
    rw [hZ]
    exact h1.trans h2
  have hA := hparsR cA
  rw [hTA] at hA
  have hZA := hZ0 cA
  have hZB := hZ0 cB
  -- the class's `prim` on its own coset off `h₀`
  have hprim_off : ∀ j, prim (cls j).r 3 (icontract (cls j).ψ fun x => (D x : ℤ))
      (h₀ j + pgen (cls j).r 3) = 9 * η j := fun j => by
    rw [hY j, ite_eq_left (by rw [add_sub_cancel_left, psmul_pgen]),
      ite_eq_right (fun h => pgen_ne_zero (V := V) (hr j) (by
        have := congrArg (· - h₀ j) h
        simpa using this))]
    push_cast
    ring
  rcases (by omega : (Z cA = 0 ∧ R cA = 52) ∨ (Z cA = 2 ∧ R cB = 72) ∨ (Z cB = 1 ∧ R cA = 46))
    with ⟨hz, hRA⟩ | ⟨hz, hRB⟩ | ⟨hz, hRA⟩
  · -- no zeros on `A`, yet `A` owns a class
    obtain ⟨j, hj⟩ := hown cA (by omega)
    have hnoz : ∀ x, ρ x = cA → (D x = 0 ↔ x ∈ (∅ : Finset G)) := fun x hx => by
      refine ⟨fun h0 => ?_, fun h => by simp at h⟩
      exfalso
      have hle : (if D x = 0 then (1 : ℤ) else 0) ≤ Z cA := by
        rw [hZ]
        exact single_le_sum (f := fun x => if D x = 0 then (1 : ℤ) else 0)
          (fun y _ => by split_ifs <;> norm_num) (mem_filter.2 ⟨mem_univ _, hx⟩)
      rw [ite_eq_left h0] at hle
      omega
    obtain ⟨q, hq⟩ := prim_parity (hψ j) D (h₀ j + pgen (cls j).r 3)
    rw [hprim_off j] at hq
    have hz0 : ∀ t : ℕ, nz (cls j).ψ D (h₀ j + pgen (cls j).r 3 + t • pgen (cls j).r 3) = 0 :=
      fun t => by
        rw [nz_eq_of_zeros (hρ j) D ∅ hnoz
          (by rw [snd_add_nsmul_pgen, Prod.snd_add, hj]; simp [pgen]), sum_empty]
    have hz1 : nz (cls j).ψ D (h₀ j + pgen (cls j).r 3) = 0 := by
      have := hz0 0
      rwa [zero_nsmul, add_zero] at this
    simp only [hz0, hz1, sum_const_zero] at hq
    rcases hη j with h | h <;> rw [h] at hq <;> omega
  · -- two zeros `a`, `b` on `A`: every class of `B` has `ψ a = ψ b`
    obtain ⟨S, hS⟩ : ∃ S : Finset G, S = univ.filter fun x => ρ x = cA ∧ D x = 0 := ⟨_, rfl⟩
    have hScard : S.card = 2 := by
      have : Z cA = S.card := by
        simp only [hZ, hS]
        rw [sum_boole, filter_filter]
      omega
    obtain ⟨a, b, hab, hSab⟩ := card_eq_two.1 hScard
    have hmem : ∀ x, ρ x = cA → (D x = 0 ↔ x ∈ ({a, b} : Finset G)) := fun x hx => by
      rw [← hSab, hS]; simp [hx]
    have ha : ρ a = cA ∧ D a = 0 := by
      have : a ∈ S := by rw [hSab]; simp
      rw [hS] at this; simpa using this
    have hb : ρ b = cA ∧ D b = 0 := by
      have : b ∈ S := by rw [hSab]; simp
      rw [hS] at this; simpa using this
    have heq : ∀ j, (h₀ j).2 = cB → (cls j).ψ a = (cls j).ψ b := by
      intro j hj
      by_contra hne
      have hzero : ∀ w : ZMod ((cls j).r * 3) × V, w.2 = cA →
          prim (cls j).r 3 (icontract (cls j).ψ fun x => (D x : ℤ)) w = 0 :=
        fun w hw => prim_eq_zero_of_ne htf (hY j) (by rw [hw, hj]; exact hAB)
      have hnz : ∀ w : ZMod ((cls j).r * 3) × V, w.2 = cA → nz (cls j).ψ D w =
          (if (cls j).ψ a = w then 1 else 0) + if (cls j).ψ b = w then 1 else 0 :=
        fun w hw => by rw [nz_eq_of_zeros (hρ j) D _ hmem hw, sum_pair hab]
      have hsum : ∀ w : ZMod ((cls j).r * 3) × V, w.2 = cA →
          ∑ t ∈ range 3, nz (cls j).ψ D (w + t • pgen (cls j).r 3) =
            (if 3 • ((cls j).ψ a - w) = 0 then 1 else 0) +
              if 3 • ((cls j).ψ b - w) = 0 then 1 else 0 := fun w hw => by
        rw [sum_congr rfl fun t _ => hnz _ (by rw [snd_add_nsmul_pgen, hw]), sum_add_distrib,
          sum_ite_coset (hr j) (by norm_num) htf w _ 1,
          sum_ite_coset (hr j) (by norm_num) htf w _ 1]
      have hψa : ((cls j).ψ a).2 = cA := by rw [hρ, ha.1]
      have hψa' : ((cls j).ψ a + pgen (cls j).r 3).2 = cA := by
        rw [Prod.snd_add, hψa]; simp [pgen]
      -- at `ψ a`
      obtain ⟨q, hq⟩ := prim_parity (hψ j) D ((cls j).ψ a)
      rw [hzero _ hψa, hsum _ hψa, hnz _ hψa, sub_self, smul_zero, ite_eq_left rfl,
        ite_eq_left rfl, ite_eq_right (Ne.symm hne)] at hq
      -- at `ψ a + u`
      obtain ⟨q', hq'⟩ := prim_parity (hψ j) D ((cls j).ψ a + pgen (cls j).r 3)
      rw [hzero _ hψa', hsum _ hψa', hnz _ hψa'] at hq'
      have hu1 : 3 • ((cls j).ψ a - ((cls j).ψ a + pgen (cls j).r 3)) = 0 := by
        rw [sub_add_cancel_left, smul_neg, psmul_pgen, neg_zero]
      have hu2 : (3 • ((cls j).ψ b - ((cls j).ψ a + pgen (cls j).r 3)) = 0) ↔
          3 • ((cls j).ψ b - (cls j).ψ a) = 0 := by
        rw [← sub_sub, smul_sub, psmul_pgen, sub_zero]
      have hu3 : (cls j).ψ a ≠ (cls j).ψ a + pgen (cls j).r 3 := fun h =>
        pgen_ne_zero (V := V) (hr j) (by simpa using h.symm)
      rw [ite_eq_left hu1, ite_eq_right hu3] at hq'
      by_cases he : 3 • ((cls j).ψ b - (cls j).ψ a) = 0
      · rw [ite_eq_left he] at hq
        omega
      · rw [ite_eq_right he] at hq
        rw [ite_eq_right (fun h => he (hu2.1 h))] at hq'
        have hu4 : (cls j).ψ b ≠ (cls j).ψ a + pgen (cls j).r 3 := fun h => he (by
          rw [h, add_sub_cancel_left, psmul_pgen])
        rw [ite_eq_right hu4] at hq'
        omega
    -- the bracket at `a − b ≠ 0`
    have hg0 : ρ (a - b) = 0 := by rw [map_sub, ha.1, hb.1, sub_self]
    have hbr : bracket cls (a - b) = 0 := by
      rw [hId _ hg0, ite_eq_right (sub_ne_zero.2 hab), mul_zero]
    have hle := sum_r_ker_le cls hbr
    have hRB' : R cB ≤ ∑ j, (if (cls j).ψ (a - b) = 0 then ((cls j).r : ℤ) else 0) := by
      rw [hR]
      refine sum_le_sum fun j _ => ?_
      by_cases hj : (h₀ j).2 = cB
      · rw [ite_eq_left hj, ite_eq_left (by rw [map_sub, heq j hj, sub_self])]
      · rw [ite_eq_right hj]
        split_ifs <;> simp
    push_cast at hle
    omega
  · -- one zero `x₀` on `B`, and a class of `A`
    obtain ⟨S, hS⟩ : ∃ S : Finset G, S = univ.filter fun x => ρ x = cB ∧ D x = 0 := ⟨_, rfl⟩
    have hScard : S.card = 1 := by
      have : Z cB = S.card := by
        simp only [hZ, hS]
        rw [sum_boole, filter_filter]
      omega
    obtain ⟨x₀, hSx⟩ := card_eq_one.1 hScard
    have hmem : ∀ x, ρ x = cB → (D x = 0 ↔ x ∈ ({x₀} : Finset G)) := fun x hx => by
      rw [← hSx, hS]; simp [hx]
    have hx₀ : ρ x₀ = cB := by
      have : x₀ ∈ S := by rw [hSx]; simp
      rw [hS] at this; exact (mem_filter.1 this).2.1
    obtain ⟨j, hj⟩ := hown cA (by omega)
    have hψx : ((cls j).ψ x₀ + pgen (cls j).r 3).2 = cB := by
      rw [Prod.snd_add, hρ, hx₀]; simp [pgen]
    obtain ⟨q, hq⟩ := prim_parity (hψ j) D ((cls j).ψ x₀ + pgen (cls j).r 3)
    rw [prim_eq_zero_of_ne htf (hY j) (by rw [hψx, hj]; exact Ne.symm hAB),
      sum_congr rfl fun t _ => nz_eq_of_zeros (hρ j) D _ hmem
        (by rw [snd_add_nsmul_pgen, hψx]),
      nz_eq_of_zeros (hρ j) D _ hmem hψx, sum_singleton] at hq
    simp only [sum_singleton] at hq
    rw [sum_ite_coset (hr j) (by norm_num) htf _ _ 1,
      ite_eq_left (by rw [sub_add_cancel_left, smul_neg, psmul_pgen, neg_zero]),
      ite_eq_right (fun h => pgen_ne_zero (V := V) (hr j) (by simpa using h.symm))] at hq
    omega

end FibreBlock

end SignedDifferenceSets
