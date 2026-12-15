module

public import SignedDifferenceSets.MaLemma
public import SignedDifferenceSets.Contraction
public import SignedDifferenceSets.PolyCert

/-!
# The block structure of the fibres, without characters (F3, hand-over H130)

A class is a quotient `ψ : G →+ ZMod (r p) × V` (a cyclic subgroup of the dual of the Sylow part
`U`, `V = G/U`); `u = (r, 0)` generates its subgroup `P` of order `p`. For `Y` with
autocorrelation `p^(2a) [g = 0] + μ` on `ZMod (r p) × V`, `p` self-conjugate on `V`, Ma's step
(`dvd_sub_of_autocorr`, C21's divisibility for any integer vector) makes `p Y − S` (`prim`, `S`
the sums over the cosets of `P`, `cosetSum`) divisible by `p^a`. The quotient `Z` adds up to `0`
on each coset of `P`, is constant mod `p` there, and `Σ Z² = p (p − 1)` (from the
autocorrelation at `P`); a coset where `Z ≠ 0` takes all of it (`coset_sq`), so
`Z = η (1_{h₀ + P} − p [h₀])` (`block`): one fibre of `V`, one coset, one sign. In character terms
the class's characters live on one fibre with value `m · (root of unity)`; the proof never
leaves `ℤ`.

The fibres are put back together by a subgroup identity on `ker ρ` (`ρ : G →+ V`), the integer
form of Fourier inversion: with `B(y) = 1 + Σ_j (r_j p [ψ_j y = 0] − r_j [p ψ_j y = 0])`,
`Σ_{y ∈ ker ρ} f(h + y) B(y) = T(ρ h) + Σ_j r_j prim_j(ψ_j h)` (`sum_bracket`), `T` the fibre
sums. When the classes are the cyclic quotients of `ker ρ`, `B(y) = |ker ρ| [y = 0]`; a row
checks that by `decide`.
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets

namespace FibreBlock

/-! ### Square sums of a coset -/

/-- `p v (p v + σ p) ≥ 0` for `σ = ±1`. -/
theorem mul_add_nonneg {p v σ : ℤ} (hσ : σ = 1 ∨ σ = -1) : 0 ≤ p * v * (p * v + σ * p) := by
  have e : p * v * (p * v + σ * p) = p * p * (v * (v + σ)) := by ring
  rw [e]
  refine mul_nonneg (mul_self_nonneg p) ?_
  rcases hσ with rfl | rfl
  · rcases le_or_gt 0 v with h | h
    · nlinarith
    · have : v + 1 ≤ 0 := by omega
      nlinarith
  · rcases le_or_gt 1 v with h | h
    · nlinarith
    · have : v ≤ 0 := by omega
      nlinarith

/-- For `w ≡ ε (mod p)` everywhere and `Σ w = 0`: `Σ w² + p (ε² − σ ε p) ≥ 0`, with the
termwise form for the equality case. -/
theorem sum_quad {p : ℕ} (w : Fin p → ℤ) (ε σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hcong : ∀ t, w t ≡ ε [ZMOD p]) (hsum : ∑ t, w t = 0) :
    ∑ t, (w t - ε) * (w t - ε + σ * p) = ∑ t, w t ^ 2 + p * (ε * ε - σ * ε * p) ∧
      ∀ t, 0 ≤ (w t - ε) * (w t - ε + σ * p) := by
  refine ⟨?_, fun t => ?_⟩
  · have e : ∀ t, (w t - ε) * (w t - ε + σ * p) =
        w t ^ 2 + (σ * p - 2 * ε) * w t + (ε * ε - σ * ε * p) := fun t => by ring
    simp only [e, sum_add_distrib, ← mul_sum, hsum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  · obtain ⟨v, hv⟩ := (Int.modEq_iff_dvd.1 (hcong t).symm)
    rw [hv]
    exact mul_add_nonneg hσ

/-- `p` integers that agree mod `p`, add up to `0` and are not all `0` have square sum at least
`p (p − 1)`; at equality they are `η (1 − p [t = t₀])`, `η = ±1`. -/
theorem coset_sq {p : ℕ} (hp : 2 ≤ p) (w : Fin p → ℤ) (i₀ : Fin p)
    (hcong : ∀ t, w t ≡ w i₀ [ZMOD p]) (hsum : ∑ t, w t = 0) (hne : w i₀ ≠ 0) :
    (p : ℤ) * (p - 1) ≤ ∑ t, w t ^ 2 ∧
      (∑ t, w t ^ 2 = (p : ℤ) * (p - 1) →
        ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ ∃ t₀, ∀ t, w t = η * (1 - p * if t = t₀ then 1 else 0)) := by
  have hP : (2 : ℤ) ≤ p := by exact_mod_cast hp
  have hsq0 : ∀ t, 0 ≤ w t ^ 2 := fun t => sq_nonneg _
  have hsingle : w i₀ ^ 2 ≤ ∑ t, w t ^ 2 :=
    single_le_sum (f := fun t => w t ^ 2) (fun t _ => hsq0 t) (mem_univ i₀)
  by_cases hdvd : (p : ℤ) ∣ w i₀
  · -- all `w t ≡ 0`: `|w i₀| ≥ p`, so `Σ w² ≥ p² > p (p − 1)`
    obtain ⟨c, hc⟩ := hdvd
    have hc0 : c ≠ 0 := by rintro rfl; exact hne (by rw [hc, mul_zero])
    have hge : (p : ℤ) * p ≤ w i₀ ^ 2 := by
      rw [hc]
      have : 1 ≤ c * c := by
        rcases lt_or_gt_of_ne hc0 with h | h <;> nlinarith
      nlinarith
    refine ⟨by nlinarith, fun heq => ?_⟩
    nlinarith
  · set ε := w i₀ % p with hεdef
    have hε0 : 0 ≤ ε := Int.emod_nonneg _ (by omega)
    have hεp : ε < p := Int.emod_lt_of_pos _ (by omega)
    have hε1 : ε ≠ 0 := fun h => hdvd (Int.dvd_of_emod_eq_zero h)
    have hcongε : ∀ t, w t ≡ ε [ZMOD p] := fun t => (hcong t).trans (Int.mod_modEq _ _).symm
    obtain ⟨hid, -⟩ := sum_quad w ε 1 (Or.inl rfl) hcongε hsum
    have hnn : 0 ≤ ∑ t, (w t - ε) * (w t - ε + 1 * p) :=
      sum_nonneg fun t _ => (sum_quad w ε 1 (Or.inl rfl) hcongε hsum).2 t
    have hlow : (p : ℤ) * (ε * (p - ε)) ≤ ∑ t, w t ^ 2 := by nlinarith
    have hε1' : 0 ≤ ε - 1 := by omega
    have hεp' : 0 ≤ (p : ℤ) - 1 - ε := by omega
    have hfac : (p : ℤ) - 1 ≤ ε * (p - ε) := by nlinarith [mul_nonneg hε1' hεp']
    refine ⟨by nlinarith, fun heq => ?_⟩
    -- equality: `ε = 1` or `ε = p − 1`
    have hε' : ε = 1 ∨ ε = p - 1 := by
      have h1 : ε * (p - ε) ≤ (p : ℤ) - 1 := by
        have : (p : ℤ) * (ε * (p - ε)) ≤ p * (p - 1) := by linarith
        exact le_of_mul_le_mul_left this (by omega)
      have h2 : (ε - 1) * ((p : ℤ) - 1 - ε) = 0 := by nlinarith
      rcases mul_eq_zero.1 h2 with h | h
      · left; linarith
      · right; linarith
    obtain ⟨η, hη, hcη⟩ : ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ ∀ t, w t ≡ η [ZMOD p] := by
      rcases hε' with h | h
      · exact ⟨1, Or.inl rfl, fun t => h ▸ hcongε t⟩
      · refine ⟨-1, Or.inr rfl, fun t => (hcongε t).trans ?_⟩
        rw [h]
        exact Int.modEq_iff_dvd.2 ⟨-1, by ring⟩
    obtain ⟨hid', hterm⟩ := sum_quad w η η hη hcη hsum
    have hηη : η * η = 1 := by rcases hη with rfl | rfl <;> norm_num
    have hzero : ∑ t, (w t - η) * (w t - η + η * p) = 0 := by
      rw [hid', heq]
      have : η * η - η * η * p = 1 - p := by rw [hηη]; ring
      rw [this]; ring
    have hall : ∀ t, (w t - η) * (w t - η + η * p) = 0 :=
      fun t => (sum_eq_zero_iff_of_nonneg fun t _ => hterm t).1 hzero t (mem_univ t)
    -- `w t = η + p v t` with `v t ∈ {0, −η}`
    choose v hv using fun t => (Int.modEq_iff_dvd.1 (hcη t).symm)
    have hvv : ∀ t, v t * (v t + η) = 0 := by
      intro t
      have := hall t
      rw [hv t] at this
      have hp0 : (p : ℤ) * p ≠ 0 := by positivity
      have e : (p : ℤ) * v t * (p * v t + η * p) = p * p * (v t * (v t + η)) := by ring
      rw [e] at this
      exact (mul_eq_zero.1 this).resolve_left hp0
    have hwt : ∀ t, w t = η + p * v t := fun t => by linarith [hv t]
    have hsumv : ∑ t, v t = -η := by
      have : ∑ t, w t = p * η + p * ∑ t, v t := by
        simp only [hwt, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      rw [hsum] at this
      have hp0 : (p : ℤ) ≠ 0 := by omega
      have : (p : ℤ) * (∑ t, v t + η) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left hp0]
    -- `u = −η v` is `0/1` with sum `1`: a point mass
    set u : Fin p → ℤ := fun t => -η * v t with hudef
    have hu01 : ∀ t, u t * u t = u t := by
      intro t
      rcases mul_eq_zero.1 (hvv t) with h | h
      · simp [hudef, h]
      · have : v t = -η := by linarith
        simp only [hudef, this]
        rcases hη with rfl | rfl <;> norm_num
    have hsumu : ∑ t, u t = 1 := by
      simp only [hudef, ← mul_sum, hsumv]
      linarith [hηη]
    obtain ⟨t₀, ht₀⟩ := exists_eq_ite_of_sum_sq u (by simp only [hu01]; exact hsumu) hsumu
    refine ⟨η, hη, t₀, fun t => ?_⟩
    have hvt : v t = -η * u t := by
      simp only [hudef]; rw [← mul_assoc, neg_mul_neg, hηη, one_mul]
    rw [hwt t, hvt, ht₀ t]
    split_ifs <;> ring

/-! ### The subgroup of order `p` of `ZMod (r p) × K` -/

section Coset

variable {K : Type} [AddCommGroup K]

/-- The generator `(r, 0)` of the subgroup of order `p` of `ZMod (r p) × K`. -/
def pgen (r p : ℕ) : ZMod (r * p) × K := ((r : ZMod (r * p)), 0)

theorem nsmul_pgen (r p t : ℕ) :
    t • (pgen r p : ZMod (r * p) × K) = (((t * r : ℕ) : ZMod (r * p)), 0) :=
  Prod.ext (by simp [pgen, nsmul_eq_mul]) (by simp [pgen])

theorem psmul_pgen (r p : ℕ) : p • (pgen r p : ZMod (r * p) × K) = 0 := by
  rw [nsmul_pgen, mul_comm, ZMod.natCast_self]
  rfl

theorem add_pgen (r p : ℕ) (z : ZMod (r * p) × K) :
    z + pgen r p = (z.1 + (r : ZMod (r * p)), z.2) :=
  Prod.ext rfl (add_zero _)

theorem nsmul_pgen_inj {r p : ℕ} (hr : 0 < r) {t t' : ℕ} (ht : t < p) (ht' : t' < p)
    (h : t • (pgen r p : ZMod (r * p) × K) = t' • pgen r p) : t = t' := by
  rw [nsmul_pgen, nsmul_pgen] at h
  have h1 := congrArg Prod.fst h
  simp only at h1
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by nlinarith),
    Nat.mod_eq_of_lt (by nlinarith)] at h1
  exact Nat.eq_of_mul_eq_mul_right hr h1

/-- `p (w − z) = 0` exactly on the coset `z + ⟨(r, 0)⟩`, when `K` has no `p`-torsion. -/
theorem psmul_sub_eq_zero_iff {r p : ℕ} (hr : 0 < r) (hp : 0 < p)
    (htf : ∀ x : K, p • x = 0 → x = 0) (z w : ZMod (r * p) × K) :
    p • (w - z) = 0 ↔ ∃ t < p, w = z + t • pgen r p := by
  have : NeZero (r * p) := ⟨by positivity⟩
  constructor
  · intro h
    have h1 : p • (w - z).1 = 0 := congrArg Prod.fst h
    have h2 : (w - z).2 = 0 := htf _ (congrArg Prod.snd h)
    set x := (w - z).1 with hxdef
    have hx : x = ((x.val : ℕ) : ZMod (r * p)) := (ZMod.natCast_zmod_val x).symm
    rw [hx, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h1
    obtain ⟨c, hc⟩ := h1
    have hxv : x.val = r * c := Nat.eq_of_mul_eq_mul_left hp (by rw [hc]; ring)
    have hlt : x.val < r * p := ZMod.val_lt x
    have htp : c < p := by
      rw [hxv] at hlt
      exact Nat.lt_of_mul_lt_mul_left hlt
    refine ⟨c, htp, ?_⟩
    have hwz : w - z = c • pgen r p := by
      rw [nsmul_pgen]
      refine Prod.ext ?_ ?_
      · change x = _
        rw [hx, hxv]
        exact congrArg Nat.cast (mul_comm r c)
      · exact h2
    rw [← hwz, add_sub_cancel]
  · rintro ⟨t, -, rfl⟩
    rw [add_sub_cancel_left, smul_comm, psmul_pgen, smul_zero]

/-- `Σ_{t<p} [w = z + t u] = [p (w − z) = 0]`. -/
theorem sum_ite_coset {r p : ℕ} (hr : 0 < r) (hp : 0 < p) (htf : ∀ x : K, p • x = 0 → x = 0)
    [DecidableEq K] (z w : ZMod (r * p) × K) (c : ℤ) :
    ∑ t ∈ range p, (if w = z + t • pgen r p then c else 0) =
      if p • (w - z) = 0 then c else 0 := by
  split_ifs with h
  · obtain ⟨t₀, ht₀, rfl⟩ := (psmul_sub_eq_zero_iff hr hp htf z w).1 h
    rw [sum_eq_single t₀ (fun t ht hne => ?_) (fun h' => absurd (mem_range.2 ht₀) h'),
      ite_eq_left rfl]
    rw [ite_eq_right_iff]
    intro heq
    exact absurd (nsmul_pgen_inj hr (mem_range.1 ht) ht₀ (add_left_cancel heq).symm) hne
  · refine sum_eq_zero fun t ht => ?_
    rw [ite_eq_right_iff]
    intro heq
    exact absurd ((psmul_sub_eq_zero_iff hr hp htf z w).2 ⟨t, mem_range.1 ht, heq⟩) h

end Coset

/-! ### Ma's step for any integer vector -/

section Ma

open Polynomial Ma

/-- C21's divisibility step for an integer vector `Y` on `ZMod (r p) × K` with autocorrelation
`n [g = 0] + μ`: `p^b ∣ Y(x + r, k) − Y(x, k)` for `p^e ∣ n`, `2 b ≤ e` (the proof of
`Ma.dvd_contract_sub` from its autocorrelation on). -/
theorem dvd_sub_of_autocorr {K : Type} [AddCommGroup K] [Fintype K] [DecidableEq K]
    {p r i e b : ℕ} {n μ : ℤ} [hp : Fact p.Prime] [NeZero (r * p)] (hr : 0 < r) (hi : 0 < i)
    (hc : ∀ x : K, p ^ i • x = -x) (hn : (p : ℤ) ^ e ∣ n) (hb : 2 * b ≤ e)
    (hcert : CycloFacts p r) {Y : ZMod (r * p) × K → ℤ}
    (hY : ∀ g, ∑ h, Y h * Y (h + g) = (if g = 0 then n else 0) + μ)
    (x : ZMod (r * p)) (kk : K) :
    (p : ℤ) ^ b ∣ Y (x + (r : ZMod (r * p)), kk) - Y (x, kk) := by
  have hp1 : 1 < p := hp.out.one_lt
  have hp0 : p ≠ 0 := by omega
  have hrp : 1 < r * p := lt_of_lt_of_le hp1 (Nat.le_mul_of_pos_left p hr)
  set y := psiHom (K := K) p r (ofFun Y) with hydef
  have hnorm : y * conj p r y = (n : A K p r) := psiHom_mul_conj hp0 hrp hY
  obtain ⟨yc, zc, hpc, hzc⟩ := hcert (A K p r) (AdjoinRoot.root _) sum_root_pow
  obtain ⟨n', hn'⟩ := hn
  have hN : y * conj p r y =
      (AdjoinRoot.root (psi (Rg K) p r) - 1) ^ ((p - 1) * r * e) * (yc ^ e * n') := by
    rw [hnorm, hn', Int.cast_mul, Int.cast_pow, Int.cast_natCast, hpc, mul_pow, ← pow_mul]
    ring
  have hM : 2 * ((p - 1) * r * b) ≤ (p - 1) * r * e := by
    have := Nat.mul_le_mul_left ((p - 1) * r) hb
    nlinarith [this]
  obtain ⟨z, hz⟩ := exists_pow_mul hp0 hi hc hN _ hM
  have hy : y = (p : A K p r) ^ b * (zc ^ b * z) := by
    rw [hz, pow_mul, hzc, mul_pow]
    ring
  obtain ⟨W, hW⟩ := psiHom_surjective (K := K) hrp (zc ^ b * z)
  set E := ofFun Y - ((p : ℤ) ^ b) • W with hEdef
  have hker : psiHom p r E = 0 := by
    rw [hEdef, map_sub, map_zsmul, hW, ← hydef, hy, zsmul_eq_mul, Int.cast_pow, Int.cast_natCast,
      sub_self]
  have e1 := coeff_add_of_psiHom_eq_zero hp1 hr hker x kk
  simp only [hEdef, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_smul, Finsupp.coe_sub,
    Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coeff_ofFun] at e1
  exact ⟨W.coeff (x + (r : ZMod (r * p)), kk) - W.coeff (x, kk), by linear_combination e1⟩

end Ma


/-! ### The block lemma -/

section Defs

variable {K : Type} [AddCommGroup K]

/-- The sum of `Y` over the coset `z + ⟨(r, 0)⟩` of the subgroup of order `p`. -/
def cosetSum (r p : ℕ) (Y : ZMod (r * p) × K → ℤ) (z : ZMod (r * p) × K) : ℤ :=
  ∑ t ∈ range p, Y (z + t • pgen r p)

/-- `p Y − S`: the part of `Y` that the characters of order `r p` see. -/
def prim (r p : ℕ) (Y : ZMod (r * p) × K → ℤ) (z : ZMod (r * p) × K) : ℤ :=
  p * Y z - cosetSum r p Y z

theorem cosetSum_add_pgen (r p : ℕ) (Y : ZMod (r * p) × K → ℤ) (z : ZMod (r * p) × K) :
    cosetSum r p Y (z + pgen r p) = cosetSum r p Y z := by
  unfold cosetSum
  have e : ∀ t : ℕ, z + pgen r p + t • pgen r p = z + (t + 1) • pgen r p := fun t => by
    rw [succ_nsmul]; abel
  simp only [e]
  have h1 := sum_range_succ' (fun t => Y (z + t • pgen r p)) p
  have h2 := sum_range_succ (fun t => Y (z + t • pgen r p)) p
  simp only [psmul_pgen, zero_nsmul, add_zero] at h1 h2
  linarith

theorem cosetSum_add_nsmul (r p : ℕ) (Y : ZMod (r * p) × K → ℤ) (z : ZMod (r * p) × K)
    (t : ℕ) : cosetSum r p Y (z + t • pgen r p) = cosetSum r p Y z := by
  induction t with
  | zero => rw [zero_nsmul, add_zero]
  | succ t ih => rw [succ_nsmul, ← add_assoc, cosetSum_add_pgen, ih]

end Defs

section Block

variable {K : Type} [AddCommGroup K] [Fintype K] [DecidableEq K]

/-- The autocorrelation at the subgroup `P`: `Σ (p Y − S)² = p (p − 1) n`. -/
theorem sum_prim_sq {r p : ℕ} [NeZero (r * p)] (hr : 0 < r) (hp : 0 < p) {n μ : ℤ}
    {Y : ZMod (r * p) × K → ℤ}
    (hY : ∀ g, ∑ h, Y h * Y (h + g) = (if g = 0 then n else 0) + μ) :
    ∑ z, prim r p Y z ^ 2 = (p : ℤ) * ((p : ℤ) - 1) * n := by
  have hA : ∑ t ∈ range p, ∑ z, Y z * Y (z + t • pgen r p) = n + p * μ := by
    simp only [hY]
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      sum_eq_single 0 (fun t ht h0 => ?_) (fun h => absurd (mem_range.2 hp) h)]
    · simp
    · rw [ite_eq_right_iff]
      intro h
      exact absurd (nsmul_pgen_inj hr (mem_range.1 ht) hp (h.trans (zero_nsmul _).symm)) h0
  have hYS : ∑ z, Y z * cosetSum r p Y z = n + p * μ := by
    simp only [cosetSum, mul_sum]
    rw [sum_comm]
    exact hA
  have hSS : ∑ z, cosetSum r p Y z * cosetSum r p Y z = p * (n + p * μ) := by
    have e1 : ∑ z, cosetSum r p Y z * cosetSum r p Y z =
        ∑ t ∈ range p, ∑ z, cosetSum r p Y z * Y (z + t • pgen r p) := by
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [← mul_sum]
      rfl
    have e2 : ∀ t : ℕ, ∑ z, cosetSum r p Y z * Y (z + t • pgen r p) =
        ∑ z, Y z * cosetSum r p Y z := fun t => by
      calc ∑ z, cosetSum r p Y z * Y (z + t • pgen r p)
          = ∑ z, cosetSum r p Y (z + t • pgen r p) * Y (z + t • pgen r p) :=
            sum_congr rfl fun z _ => by rw [cosetSum_add_nsmul]
        _ = ∑ z, cosetSum r p Y z * Y z :=
            Fintype.sum_equiv (Equiv.addRight (t • pgen r p)) _ _ fun z => rfl
        _ = ∑ z, Y z * cosetSum r p Y z := sum_congr rfl fun z _ => mul_comm _ _
    rw [e1, sum_congr rfl fun t _ => e2 t, sum_const, card_range, nsmul_eq_mul, hYS]
  have hYY : ∑ z, Y z * Y z = n + μ := by
    have := hY 0
    simp only [add_zero, ite_true] at this
    exact this
  have e : ∀ z, prim r p Y z ^ 2 = p * p * (Y z * Y z) - 2 * p * (Y z * cosetSum r p Y z) +
      cosetSum r p Y z * cosetSum r p Y z := fun z => by unfold prim; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hYY, hYS, hSS]
  ring

/-- The block lemma: under Ma's hypotheses with `n = p^(2a)`, `p Y − S = p^a η (1_{h₀ + P} −
p [h₀])` for one point `h₀` and one sign `η`. -/
theorem block {p r i a : ℕ} {μ : ℤ} [hp : Fact p.Prime] [NeZero (r * p)] (hr : 0 < r)
    (hi : 0 < i) (hc : ∀ x : K, p ^ i • x = -x) (hcert : CycloFacts p r)
    {Y : ZMod (r * p) × K → ℤ}
    (hY : ∀ g, ∑ h, Y h * Y (h + g) = (if g = 0 then (p : ℤ) ^ (2 * a) else 0) + μ) :
    ∃ h₀ : ZMod (r * p) × K, ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ ∀ z, prim r p Y z =
      (p : ℤ) ^ a * if p • (z - h₀) = 0 then η * (1 - p * if z = h₀ then 1 else 0) else 0 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp0 : 0 < p := by omega
  have htf : ∀ x : K, p • x = 0 → x = 0 := fun x hx => by
    have h := hc x
    obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [hj, pow_succ, mul_smul, hx, smul_zero] at h
    exact neg_eq_zero.1 h.symm
  -- Ma: `p^a ∣ Y (z + u) − Y z`
  have hdiv1 : ∀ z, (p : ℤ) ^ a ∣ Y (z + pgen r p) - Y z := fun z => by
    have := dvd_sub_of_autocorr (e := 2 * a) (b := a) hr hi hc (dvd_refl _) le_rfl hcert hY
      z.1 z.2
    rw [add_pgen]
    simpa only [Prod.mk.eta] using this
  have hdivt : ∀ (t : ℕ) z, (p : ℤ) ^ a ∣ Y (z + t • pgen r p) - Y z := by
    intro t
    induction t with
    | zero => intro z; simp
    | succ t ih =>
      intro z
      have := dvd_add (ih z) (hdiv1 (z + t • pgen r p))
      rw [succ_nsmul, ← add_assoc]
      convert this using 1
      ring
  have hdivp : ∀ z, (p : ℤ) ^ a ∣ prim r p Y z := fun z => by
    have e : prim r p Y z = ∑ t ∈ range p, -(Y (z + t • pgen r p) - Y z) := by
      unfold prim cosetSum
      simp only [neg_sub, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [e]
    exact dvd_sum fun t _ => dvd_neg.2 (hdivt t z)
  choose Zf hZf using hdivp
  have hpa : (p : ℤ) ^ a ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp0.ne')
  have hP2 : (2 : ℤ) ≤ p := by exact_mod_cast hp2
  -- `Σ Z² = p (p − 1)`
  have hZsq : ∑ z, Zf z ^ 2 = (p : ℤ) * ((p : ℤ) - 1) := by
    have h := sum_prim_sq hr hp0 hY
    simp only [hZf, mul_pow] at h
    rw [← mul_sum] at h
    have hsq : ((p : ℤ) ^ a) ^ 2 = (p : ℤ) ^ (2 * a) := by rw [← pow_mul, mul_comm]
    rw [hsq] at h
    have h2a : (p : ℤ) ^ (2 * a) ≠ 0 := pow_ne_zero _ (by omega)
    exact mul_left_cancel₀ h2a (by rw [h]; ring)
  -- `Z` adds up to `0` on each coset
  have hZsum : ∀ z, ∑ t ∈ range p, Zf (z + t • pgen r p) = 0 := fun z => by
    have h : ∑ t ∈ range p, prim r p Y (z + t • pgen r p) = 0 := by
      unfold prim
      simp only [cosetSum_add_nsmul, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
        ← mul_sum]
      unfold cosetSum
      ring
    simp only [hZf, ← mul_sum] at h
    exact (mul_eq_zero.1 h).resolve_left hpa
  -- `Z` is constant mod `p` on each coset
  have hZc1 : ∀ z, Zf (z + pgen r p) ≡ Zf z [ZMOD p] := fun z => by
    obtain ⟨q, hq⟩ := hdiv1 z
    have h : prim r p Y (z + pgen r p) - prim r p Y z = p * (Y (z + pgen r p) - Y z) := by
      unfold prim
      rw [cosetSum_add_pgen]
      ring
    rw [hZf, hZf, hq] at h
    have h' : (p : ℤ) ^ a * (Zf (z + pgen r p) - Zf z - p * q) = 0 := by linear_combination h
    have h'' := (mul_eq_zero.1 h').resolve_left hpa
    exact Int.modEq_iff_dvd.2 ⟨-q, by linear_combination (-1 : ℤ) * h''⟩
  have hZct : ∀ (t : ℕ) z, Zf (z + t • pgen r p) ≡ Zf z [ZMOD p] := by
    intro t
    induction t with
    | zero => intro z; rw [zero_nsmul, add_zero]
    | succ t ih =>
      intro z
      rw [succ_nsmul, ← add_assoc]
      exact (hZc1 _).trans (ih z)
  -- a point where `Z ≠ 0`
  obtain ⟨h₀, hh₀⟩ : ∃ h₀, Zf h₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : ∑ z, Zf z ^ 2 = 0 := sum_eq_zero fun z _ => by rw [hcon z]; ring
    rw [this] at hZsq
    nlinarith
  -- its coset
  have hw0 : (fun t : Fin p => Zf (h₀ + (t : ℕ) • pgen r p)) ⟨0, hp0⟩ = Zf h₀ := by simp
  have hwc : ∀ t : Fin p, Zf (h₀ + (t : ℕ) • pgen r p) ≡
      (fun t : Fin p => Zf (h₀ + (t : ℕ) • pgen r p)) ⟨0, hp0⟩ [ZMOD p] := fun t => by
    rw [hw0]; exact hZct t h₀
  have hws : ∑ t : Fin p, Zf (h₀ + (t : ℕ) • pgen r p) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun t => Zf (h₀ + t • pgen r p)), hZsum]
  obtain ⟨hlow, heqc⟩ := coset_sq hp2 (fun t : Fin p => Zf (h₀ + (t : ℕ) • pgen r p)) ⟨0, hp0⟩
    hwc hws (by simpa using hh₀)
  have hinj : Set.InjOn (fun t : Fin p => h₀ + (t : ℕ) • pgen r p)
      ↑(univ : Finset (Fin p)) :=
    fun t _ t' _ h => Fin.ext (nsmul_pgen_inj hr t.2 t'.2 (add_left_cancel h))
  have hC₀sum : ∑ z ∈ univ.image (fun t : Fin p => h₀ + (t : ℕ) • pgen r p), Zf z ^ 2 =
      ∑ t : Fin p, Zf (h₀ + (t : ℕ) • pgen r p) ^ 2 := sum_image hinj
  have hsplit := sum_add_sum_compl (univ.image (fun t : Fin p => h₀ + (t : ℕ) • pgen r p))
    (fun z => Zf z ^ 2)
  have hcomp0 : ∑ z ∈ (univ.image (fun t : Fin p => h₀ + (t : ℕ) • pgen r p))ᶜ,
      Zf z ^ 2 = 0 := by
    have hnn : 0 ≤ ∑ z ∈ (univ.image (fun t : Fin p => h₀ + (t : ℕ) • pgen r p))ᶜ,
        Zf z ^ 2 := sum_nonneg fun z _ => sq_nonneg _
    linarith
  have hoff : ∀ z, z ∉ univ.image (fun t : Fin p => h₀ + (t : ℕ) • pgen r p) → Zf z = 0 :=
    fun z hz => (pow_eq_zero_iff two_ne_zero).1
      ((sum_eq_zero_iff_of_nonneg fun z _ => sq_nonneg (Zf z)).1 hcomp0 z (mem_compl.2 hz))
  obtain ⟨η, hη, t₀, ht₀⟩ := heqc (by linarith)
  obtain ⟨h₁, hh₁⟩ : ∃ h₁, h₁ = h₀ + (t₀ : ℕ) • pgen r p := ⟨_, rfl⟩
  have hcos : ∀ t : Fin p, Zf (h₀ + (t : ℕ) • pgen r p) =
      η * (1 - p * if h₀ + (t : ℕ) • pgen r p = h₁ then 1 else 0) := fun t => by
    have := ht₀ t
    rw [this]
    by_cases ht : t = t₀
    · rw [ite_eq_left ht, ite_eq_left (by rw [hh₁, ht])]
    · rw [ite_eq_right ht, ite_eq_right fun h => ht (Fin.ext
        (nsmul_pgen_inj hr t.2 t₀.2 (add_left_cancel (h.trans hh₁))))]
  refine ⟨h₁, η, hη, fun z => ?_⟩
  rw [hZf]
  congr 1
  by_cases hz : p • (z - h₁) = 0
  · have hz' : p • (z - h₀) = 0 := by
      have e : z - h₀ = (z - h₁) + (t₀ : ℕ) • pgen r p := by rw [hh₁]; abel
      rw [e, smul_add, hz, zero_add, smul_comm, psmul_pgen, smul_zero]
    obtain ⟨t, htp, rfl⟩ := (psmul_sub_eq_zero_iff hr hp0 htf h₀ z).1 hz'
    rw [ite_eq_left hz]
    exact hcos ⟨t, htp⟩
  · rw [ite_eq_right hz]
    refine hoff z fun hmem => hz ?_
    obtain ⟨t, -, rfl⟩ := mem_image.1 hmem
    have e : h₀ + (t : ℕ) • pgen r p - h₁ = (t : ℕ) • pgen r p - (t₀ : ℕ) • pgen r p := by
      rw [hh₁]; abel
    rw [e, smul_sub, smul_comm, smul_comm p (t₀ : ℕ), psmul_pgen, smul_zero, smul_zero,
      sub_zero]

end Block

/-! ### Classes and the subgroup identity -/

section Inversion

variable {G V : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup V]
  [DecidableEq V]

/-- A class: a quotient `ψ : G →+ ZMod (r p) × V`. -/
structure Cls (G V : Type) [AddCommGroup G] [AddCommGroup V] (p : ℕ) where
  /-- `r = d / p`, `d` the order of the cyclic part. -/
  r : ℕ
  /-- The quotient map. -/
  ψ : G →+ ZMod (r * p) × V

/-- The coset sums of an integer vector `f` along `ψ`. -/
def icontract {H : Type} [AddCommGroup H] [DecidableEq H] (ψ : G →+ H) (f : G → ℤ) (z : H) :
    ℤ :=
  ∑ x ∈ univ.filter (fun x => ψ x = z), f x

/-- The bracket of the subgroup identity at `y`. -/
def bracket {p J : ℕ} (cls : Fin J → Cls G V p) (y : G) : ℤ :=
  1 + ∑ j, (((cls j).r * p : ℕ) * (if (cls j).ψ y = 0 then 1 else 0) -
    ((cls j).r : ℤ) * (if p • (cls j).ψ y = 0 then 1 else 0))

omit [DecidableEq G] in
theorem icontract_eq_sum {H : Type} [AddCommGroup H] [DecidableEq H] (ψ : G →+ H) (f : G → ℤ)
    (z : H) : icontract ψ f z = ∑ x, f x * if ψ x = z then 1 else 0 := by
  rw [icontract, sum_filter]
  exact sum_congr rfl fun x _ => by split_ifs <;> simp

omit [DecidableEq G] in
/-- `prim` of the coset sums along a class, as a weighted sum of `f`. -/
theorem prim_icontract {p r : ℕ} (hr : 0 < r) (hp : 0 < p) (htf : ∀ x : V, p • x = 0 → x = 0)
    (ψ : G →+ ZMod (r * p) × V) (f : G → ℤ) (h : G) :
    prim r p (icontract ψ f) (ψ h) = ∑ x, f x * ((p : ℤ) * (if ψ x = ψ h then 1 else 0) -
      if p • (ψ x - ψ h) = 0 then 1 else 0) := by
  have e2 : ∑ t ∈ range p, icontract ψ f (ψ h + t • pgen r p) =
      ∑ x, f x * if p • (ψ x - ψ h) = 0 then 1 else 0 := by
    simp only [icontract_eq_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum, sum_ite_coset hr hp htf (ψ h) (ψ x) 1]
  unfold prim cosetSum
  rw [e2, icontract_eq_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  ring

omit [DecidableEq G] in
/-- Inversion over `ker ρ`: `Σ_{y ∈ ker ρ} f(h + y) B(y) = T(ρ h) + Σ_j r_j prim_j(ψ_j h)`. -/
theorem sum_bracket {p J : ℕ} (hp : 0 < p) (cls : Fin J → Cls G V p) (ρ : G →+ V)
    (hρ : ∀ j y, ((cls j).ψ y).2 = ρ y) (hr : ∀ j, 0 < (cls j).r)
    (htf : ∀ x : V, p • x = 0 → x = 0) (f : G → ℤ) (h : G) :
    ∑ y ∈ univ.filter (fun y => ρ y = 0), f (h + y) * bracket cls y =
      icontract ρ f (ρ h) +
        ∑ j, ((cls j).r : ℤ) * prim (cls j).r p (icontract (cls j).ψ f) ((cls j).ψ h) := by
  have hL : ∑ y ∈ univ.filter (fun y => ρ y = 0), f (h + y) * bracket cls y =
      ∑ x, f x * ((if ρ (x - h) = 0 then 1 else 0) * bracket cls (x - h)) := by
    rw [sum_filter]
    refine Fintype.sum_equiv (Equiv.addLeft h) _ _ fun y => ?_
    simp only [Equiv.coe_addLeft, add_sub_cancel_left]
    split_ifs <;> ring
  have hT : icontract ρ f (ρ h) = ∑ x, f x * if ρ x = ρ h then 1 else 0 :=
    icontract_eq_sum ρ f (ρ h)
  have hR : ∑ j, ((cls j).r : ℤ) * prim (cls j).r p (icontract (cls j).ψ f) ((cls j).ψ h) =
      ∑ x, f x * ∑ j, ((cls j).r : ℤ) * ((p : ℤ) * (if (cls j).ψ x = (cls j).ψ h then 1 else 0) -
        if p • ((cls j).ψ x - (cls j).ψ h) = 0 then 1 else 0) := by
    simp only [prim_icontract (hr _) hp htf, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun j _ => by ring
  rw [hL, hT, hR, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_add]
  congr 1
  simp only [bracket, map_sub, sub_eq_zero]
  by_cases hy : ρ x = ρ h
  · rw [ite_eq_left hy, one_mul]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring
  · rw [ite_eq_right hy, zero_mul, zero_add]
    symm
    refine sum_eq_zero fun j _ => ?_
    have h1 : (cls j).ψ x ≠ (cls j).ψ h := fun h0 => hy (by rw [← hρ j x, ← hρ j h, h0])
    have h2 : p • ((cls j).ψ x - (cls j).ψ h) ≠ 0 := fun h0 => hy (sub_eq_zero.1 (htf _ (by
      have := congrArg Prod.snd h0
      rwa [Prod.smul_snd, Prod.snd_sub, hρ, hρ] at this)))
    rw [ite_eq_right h1, ite_eq_right h2]
    ring

/-- Exact inversion: when `B(y) = N [y = 0]` on `ker ρ`, `N f(h) = T(ρ h) + Σ_j r_j prim_j`. -/
theorem inversion {p J : ℕ} (hp : 0 < p) (cls : Fin J → Cls G V p) (ρ : G →+ V)
    (hρ : ∀ j y, ((cls j).ψ y).2 = ρ y) (hr : ∀ j, 0 < (cls j).r)
    (htf : ∀ x : V, p • x = 0 → x = 0) {N : ℤ}
    (hId : ∀ y, ρ y = 0 → bracket cls y = N * if y = 0 then 1 else 0) (f : G → ℤ) (h : G) :
    N * f h = icontract ρ f (ρ h) +
      ∑ j, ((cls j).r : ℤ) * prim (cls j).r p (icontract (cls j).ψ f) ((cls j).ψ h) := by
  rw [← sum_bracket hp cls ρ hρ hr htf f h, sum_congr rfl fun y hy => by
    rw [hId y (mem_filter.1 hy).2]]
  rw [sum_eq_single (0 : G) (fun y _ hy => by rw [ite_eq_right hy]; ring)
    (fun h0 => absurd (by simp : (0 : G) ∈ univ.filter fun y => ρ y = 0) h0)]
  rw [ite_eq_left rfl, add_zero]
  ring

omit [DecidableEq G] in
/-- Inversion mod `N`: when `N ∣ B(y)` on `ker ρ`, `N ∣ T(ρ h) + Σ_j r_j prim_j`. -/
theorem dvd_inversion {p J : ℕ} (hp : 0 < p) (cls : Fin J → Cls G V p) (ρ : G →+ V)
    (hρ : ∀ j y, ((cls j).ψ y).2 = ρ y) (hr : ∀ j, 0 < (cls j).r)
    (htf : ∀ x : V, p • x = 0 → x = 0) {N : ℤ}
    (hId : ∀ y, ρ y = 0 → N ∣ bracket cls y) (f : G → ℤ) (h : G) :
    N ∣ icontract ρ f (ρ h) +
      ∑ j, ((cls j).r : ℤ) * prim (cls j).r p (icontract (cls j).ψ f) ((cls j).ψ h) := by
  rw [← sum_bracket hp cls ρ hρ hr htf f h]
  exact dvd_sum fun y hy => (hId y (mem_filter.1 hy).2).mul_left _

end Inversion

end FibreBlock

end SignedDifferenceSets
