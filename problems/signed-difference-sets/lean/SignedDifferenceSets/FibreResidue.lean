module

public import SignedDifferenceSets.FixedFibre

/-!
# Fibre sums of a fixed SDS along a cyclic kernel (G2 angle 3, R91)

Let `D` be fixed by `x ↦ t x`, `φ : G →+ H` onto with kernel the image of an injective
`ι : ZMod q →+ G`, and `a` with `φ (a x) = φ x`, `t (a x) = a x`. Each fibre is `u + ι (ZMod q)`
with `u = a g` fixed by `t`, so its sum is `D u` plus a function constant on the cycles of
`y ↦ t y` off `0`: `contract φ D h ≡ D u (mod f)` (S2, `dvd_contract_sub`). With
`Σ_h A h = ±s` and `Σ_h A h² = k + λ (q − 1)`, `Σ_h (N A h − Σ A)² = N (N Q − s²)`
(`N = |H|`); `varCheck` shows every admissible value has `(N x ∓ s)² > N Q − s²` (S3), so
no SDS (`false_of_varCheck`). Credit: the G2 ideator round of 2026-11-24 (angle 3), R91.
-/

@[expose] public section

namespace SignedDifferenceSets.FibreResidue

open FixedFibre

/-! ### The check -/

/-- `x ≡ −1, 0` or `1 (mod f)`. -/
def resOK (f : ℕ) (x : ℤ) : Bool :=
  (x - 1) % (f : ℤ) == 0 || x % (f : ℤ) == 0 || (x + 1) % (f : ℤ) == 0

/-- Every `|x| ≤ q` with `resOK f x` has `(N x − s)² > N Q − s²` and `(N x + s)² > N Q − s²`. -/
def varCheck (N q f : ℕ) (Q s : ℤ) : Bool :=
  (List.range (2 * q + 1)).all fun i =>
    let x : ℤ := (i : ℤ) - q
    !resOK f x || (decide ((N : ℤ) * Q - s * s < ((N : ℤ) * x - s) * ((N : ℤ) * x - s)) &&
      decide ((N : ℤ) * Q - s * s < ((N : ℤ) * x + s) * ((N : ℤ) * x + s)))

theorem resOK_of_dvd {f : ℕ} {x d : ℤ} (hd : |d| ≤ 1) (h : (f : ℤ) ∣ x - d) :
    resOK f x = true := by
  have hd' : d = -1 ∨ d = 0 ∨ d = 1 := by
    rcases abs_le.1 hd with ⟨h1, h2⟩; omega
  simp only [resOK, Bool.or_eq_true, beq_iff_eq]
  rcases hd' with rfl | rfl | rfl
  · right; exact Int.emod_eq_zero_of_dvd (by simpa using h)
  · left; right; exact Int.emod_eq_zero_of_dvd (by simpa using h)
  · left; left; exact Int.emod_eq_zero_of_dvd h

theorem of_varCheck {N q f : ℕ} {Q s : ℤ} (h : varCheck N q f Q s = true) {x : ℤ}
    (hx : |x| ≤ q) (hr : resOK f x = true) :
    (N : ℤ) * Q - s * s < ((N : ℤ) * x - s) * ((N : ℤ) * x - s) ∧
      (N : ℤ) * Q - s * s < ((N : ℤ) * x + s) * ((N : ℤ) * x + s) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (mem_range_map hx)
  have := List.all_eq_true.1 h i hi
  simp only [hr, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

/-! ### S2: fibre sums mod `f` -/

section Group

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
  [DecidableEq H] {q : ℕ} [NeZero q]

omit [NeZero q] in
/-- The fibres have `q` elements. -/
theorem card_fibre_q {φ : G →+ H} (hφ : Function.Surjective φ)
    (hcard : Fintype.card G = q * Fintype.card H) (h : H) : (fibre φ h).card = q :=
  card_fibre_eq hφ hcard h

/-- S2: a fibre sum is `D u (mod f)` for a point `u` of the fibre. -/
theorem dvd_contract_sub {D : G → SignType} {t : ℕ} (hfix : ∀ x : G, D (t • x) = D x)
    {φ : G →+ H} (hφ : Function.Surjective φ) {ι : ZMod q →+ G} (hι : ∀ y, ι y = 0 → y = 0)
    (hφι : ∀ y, φ (ι y) = 0) (hcard : Fintype.card G = q * Fintype.card H)
    {a : ℕ} (haφ : ∀ x : G, φ (a • x) = φ x) (hat : ∀ x : G, t • (a • x) = a • x)
    {T : Finset (ZMod q)} {f : ℕ} (hT : OrbitCert q (t : ZMod q) T f) (h : H) :
    ∃ u : G, (f : ℤ) ∣ contract φ D h - (D u : ℤ) := by
  classical
  obtain ⟨g, rfl⟩ := hφ h
  have hinj : Function.Injective fun y : ZMod q => a • g + ι y := by
    intro y y' hyy
    have : ι (y - y') = 0 := by
      rw [map_sub]; exact sub_eq_zero.2 (add_left_cancel hyy)
    exact sub_eq_zero.1 (hι _ this)
  have hfib : (Finset.univ : Finset (ZMod q)).image (fun y => a • g + ι y) = fibre φ (φ g) := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
      simp [fibre, haφ, hφι]
    · rw [card_fibre_q hφ hcard, Finset.card_image_of_injective _ hinj, Finset.card_univ,
        ZMod.card]
  refine ⟨a • g, ?_⟩
  have hsum : contract φ D (φ g) = ∑ y, (D (a • g + ι y) : ℤ) := by
    rw [contract, show Finset.univ.filter (fun x => φ x = φ g) = fibre φ (φ g) from rfl,
      ← hfib, Finset.sum_image fun y _ y' _ hyy => hinj hyy]
  have hΦ (y : ZMod q) : (D (a • g + ι ((t : ZMod q) * y)) : ℤ) = D (a • g + ι y) := by
    have hpt : a • g + ι ((t : ZMod q) * y) = t • (a • g + ι y) := by
      rw [smul_add, hat g, show (t : ZMod q) * y = t • y by rw [nsmul_eq_mul], map_nsmul]
    rw [hpt, hfix]
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)), map_zero, add_zero,
    add_sub_cancel_left]
  exact dvd_sum_of_orbitCert hT (fun y => (D (a • g + ι y) : ℤ)) hΦ

omit [DecidableEq H] in
/-- S2 and S3: no SDS fixed by `t` passes `varCheck`. -/
theorem false_of_varCheck {k : ℕ} {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D) {t : ℕ}
    (hfix : ∀ x : G, D (t • x) = D x)
    {φ : G →+ H} (hφ : Function.Surjective φ) {ι : ZMod q →+ G} (hι : ∀ y, ι y = 0 → y = 0)
    (hφι : ∀ y, φ (ι y) = 0) (hcard : Fintype.card G = q * Fintype.card H)
    {a : ℕ} (haφ : ∀ x : G, φ (a • x) = φ x) (hat : ∀ x : G, t • (a • x) = a • x)
    {T : Finset (ZMod q)} {f : ℕ} (hT : OrbitCert q (t : ZMod q) T f) {s : ℤ}
    (hss : s * s = k + lam * ((Fintype.card G : ℤ) - 1))
    (hchk : varCheck (Fintype.card H) q f (k + lam * ((q : ℤ) - 1)) s = true) : False := by
  classical
  set N : ℤ := (Fintype.card H : ℤ) with hN
  set Q : ℤ := k + lam * ((q : ℤ) - 1) with hQ
  set A : H → ℤ := contract φ D with hA
  set S : ℤ := ∑ x, (D x : ℤ) with hS
  have hSS : S * S = s * s := by rw [hS, ← sq, hD.sum_sq, hss]
  have hsumA : ∑ h, A h = S := sum_fibre φ _
  have hsqA : ∑ h, A h * A h = Q := by
    rw [hD.contract_sq φ, card_fibre_q hφ hcard, hQ, Nat.cast_sub NeZero.one_le, Nat.cast_one]
  have hlt (h : H) : N * Q - s * s < (N * A h - S) * (N * A h - S) := by
    obtain ⟨u, hu⟩ := dvd_contract_sub hfix hφ hι hφι hcard haφ hat hT h
    have hb : |A h| ≤ q := by
      have := abs_contract_le φ D h
      rwa [card_fibre_q hφ hcard] at this
    have hr := resOK_of_dvd (by rcases D u <;> simp) hu
    obtain ⟨h1, h2⟩ := of_varCheck hchk hb hr
    rcases mul_self_eq_mul_self_iff.1 hSS with h3 | h3 <;> rw [h3]
    · exact h1
    · rwa [sub_neg_eq_add]
  have hexp : ∑ h, (N * A h - S) * (N * A h - S) = N * (N * Q - S * S) := by
    calc ∑ h, (N * A h - S) * (N * A h - S)
        = ∑ h, ((N * N) * (A h * A h) - (2 * N * S) * A h + S * S) :=
          Finset.sum_congr rfl fun h _ => by ring
      _ = (N * N) * (∑ h, A h * A h) - (2 * N * S) * (∑ h, A h) + N * (S * S) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = N * (N * Q - S * S) := by rw [hsqA, hsumA]; ring
  have hgt : ∑ _h : H, (N * Q - s * s) < ∑ h, (N * A h - S) * (N * A h - S) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun h _ => hlt h
  rw [hexp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hSS] at hgt
  exact lt_irrefl _ hgt

end Group

end SignedDifferenceSets.FibreResidue
