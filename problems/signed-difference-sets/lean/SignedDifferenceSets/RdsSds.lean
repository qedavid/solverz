module

public import SignedDifferenceSets.Rds

/-!
# Signed difference sets from relative difference sets (C18, C30)

`R` an RDS in `G` relative to `N`, `|N| = n`; a signed set `a G + b R + c N` has autocorrelation
`a²|G| + 2ab|R| + 2ac|N| + b² R R⁻¹ + bc (R N⁻¹ + N R⁻¹) + c² N N⁻¹` (`sigCorr_eq_of_lin`),
with `R R⁻¹ = |R| + λ (G − N)`, `N N⁻¹ = n N`, and `R N = G` (semiregular) or `G − N` (affine).

* C30(1), `R` semiregular (n², n, n², n), `R ∩ N = {0}`: `R − N` is an SDS (n³, n² + n − 2,
  n − 2) and `G − R − N` one (n³, n³ − n² − n + 2, n³ − 2n² − n + 2).
* C18, `R` affine (q + 1, n, q, λ), `R ∩ N = ∅`, `n ≥ 2`: `R − N` is an SDS iff λ = n + 2, i.e.
  `q = (n + 1)²`; then its parameters are (n(q + 1), q + n, n).
* C30(2), `R` affine: `G − 2R − N` is an SDS (n(q + 1), nq, q(n − 4)) if `n = 4(λ + 1)`, i.e.
  `4q = (n − 2)²`; `G − R − 2N` is one (n(q + 1), n(q + 1) − q, n(q + 1) − 2q) if `λ + 4 = 4n`,
  i.e. `q = (2n − 1)²`.

Each signed set is defined by its values, which lie in `{0, ±1}` (`*_coe`).
-/

@[expose] public section

namespace SignedDifferenceSets

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `R − N`: `+1` on `R ∖ N`, `−1` on `N ∖ R`, `0` elsewhere. -/
def rMinusN (R N : Finset G) (x : G) : SignType :=
  if x ∈ R then (if x ∈ N then 0 else 1) else if x ∈ N then -1 else 0

/-- `G − R − N`: `−1` on `R ∩ N`, `0` on the rest of `R ∪ N`, `+1` off it. -/
def gMinusRMinusN (R N : Finset G) (x : G) : SignType :=
  if x ∈ R then (if x ∈ N then -1 else 0) else if x ∈ N then 0 else 1

/-- `G − 2R − N` (for `R ∩ N = ∅`): `−1` on `R`, `0` on `N`, `+1` elsewhere. -/
def gMinusTwoRMinusN (R N : Finset G) (x : G) : SignType :=
  if x ∈ R then -1 else if x ∈ N then 0 else 1

/-- `G − R − 2N` (for `R ∩ N = ∅`): `0` on `R`, `−1` on `N`, `+1` elsewhere. -/
def gMinusRMinusTwoN (R N : Finset G) (x : G) : SignType :=
  if x ∈ N then -1 else if x ∈ R then 0 else 1

omit [AddCommGroup G] [Fintype G] in
theorem rMinusN_coe (R N : Finset G) (x : G) :
    (rMinusN R N x : ℤ) = 0 + 1 * setInd R x + (-1) * setInd N x := by
  unfold rMinusN setInd
  split_ifs <;> simp

omit [AddCommGroup G] [Fintype G] in
theorem gMinusRMinusN_coe (R N : Finset G) (x : G) :
    (gMinusRMinusN R N x : ℤ) = 1 + (-1) * setInd R x + (-1) * setInd N x := by
  unfold gMinusRMinusN setInd
  split_ifs <;> simp

omit [AddCommGroup G] [Fintype G] in
theorem gMinusTwoRMinusN_coe {R N : Finset G} (hdisj : Disjoint R N) (x : G) :
    (gMinusTwoRMinusN R N x : ℤ) = 1 + (-2) * setInd R x + (-1) * setInd N x := by
  have hx : x ∈ R → x ∉ N := fun h => Finset.disjoint_left.mp hdisj h
  unfold gMinusTwoRMinusN setInd
  split_ifs <;> simp_all

omit [AddCommGroup G] [Fintype G] in
theorem gMinusRMinusTwoN_coe {R N : Finset G} (hdisj : Disjoint R N) (x : G) :
    (gMinusRMinusTwoN R N x : ℤ) = 1 + (-1) * setInd R x + (-2) * setInd N x := by
  have hx : x ∈ R → x ∉ N := fun h => Finset.disjoint_left.mp hdisj h
  unfold gMinusRMinusTwoN setInd
  split_ifs <;> simp_all

namespace IsRDS

variable {R N : Finset G} {lam q n : ℕ}

/-! ### Semiregular RDS (C30 part 1) -/

/-- C30(1): `R` a semiregular (n², n, n², n) RDS with `R ∩ N = {0}`: `R − N` is an SDS
(n³, n² + n − 2, n − 2). -/
theorem isSDS_rMinusN_semiregular (hR : IsRDS R N n) (hRc : R.card = n ^ 2)
    (hNc : N.card = n) (hG : Fintype.card G = n ^ 3) (hRN : R ∩ N = {0}) :
    IsSDS (n ^ 2 + n - 2) ((n : ℤ) - 2) (rMinusN R N) := by
  have hn : 1 ≤ n := hNc ▸ hR.1.one_le_card
  have hcorr := hR.setCorr_semiregular (by rw [hRc, hNc, hG]; ring)
  rw [isSDS_iff_sigCorr]
  refine ⟨?_, fun g hg => ?_⟩
  · rw [sigCorr_eq_of_lin (rMinusN_coe R N), setCorr_zero, setCorr_zero, setCorr_zero,
      setCorr_zero, Finset.inter_self, Finset.inter_self, Finset.inter_comm N R, hRN,
      Finset.card_singleton, hRc, hNc]
    have h2 : 2 ≤ n ^ 2 + n := by nlinarith
    rw [Nat.cast_sub h2]
    push_cast
    ring
  · rw [sigCorr_eq_of_lin (rMinusN_coe R N), hR.setCorr_self hg, hR.1.setCorr_self,
      setCorr_swap N R]
    simp only [hcorr, hNc]
    split_ifs <;> push_cast <;> ring

/-- C30(1): `R` a semiregular (n², n, n², n) RDS with `R ∩ N = {0}`: `G − R − N` is an SDS
(n³, n³ − n² − n + 2, n³ − 2n² − n + 2). -/
theorem isSDS_gMinusRMinusN_semiregular (hR : IsRDS R N n) (hRc : R.card = n ^ 2)
    (hNc : N.card = n) (hG : Fintype.card G = n ^ 3) (hRN : R ∩ N = {0}) :
    IsSDS (n ^ 3 + 2 - n ^ 2 - n) ((n : ℤ) ^ 3 - 2 * n ^ 2 - n + 2) (gMinusRMinusN R N) := by
  have hn : 1 ≤ n := hNc ▸ hR.1.one_le_card
  have hcorr := hR.setCorr_semiregular (by rw [hRc, hNc, hG]; ring)
  rw [isSDS_iff_sigCorr]
  refine ⟨?_, fun g hg => ?_⟩
  · rw [sigCorr_eq_of_lin (gMinusRMinusN_coe R N), setCorr_zero, setCorr_zero, setCorr_zero,
      setCorr_zero, Finset.inter_self, Finset.inter_self, Finset.inter_comm N R, hRN,
      Finset.card_singleton, hRc, hNc, hG]
    have h2 : n ^ 2 + n ≤ n ^ 3 + 2 := by
      rcases Nat.lt_or_ge n 2 with h | h
      · interval_cases n
        norm_num
      · have h1 : 2 * n ^ 2 ≤ n ^ 3 := by
          calc 2 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ h
            _ = n ^ 3 := by ring
        nlinarith
    rw [Nat.sub_sub, Nat.cast_sub h2]
    push_cast
    ring
  · rw [sigCorr_eq_of_lin (gMinusRMinusN_coe R N), hR.setCorr_self hg, hR.1.setCorr_self,
      setCorr_swap N R]
    simp only [hcorr, hNc, hRc, hG]
    split_ifs <;> push_cast <;> ring

/-! ### Affine RDS (C18, C30 part 2) -/

/-- The coset count of an affine (q + 1, n, q, λ) RDS: `R N = G − N`. -/
theorem setCorr_affine' (hR : IsRDS R N lam) (hRc : R.card = q) (hNc : N.card = n)
    (hG : Fintype.card G = n * (q + 1)) (hdisj : Disjoint R N) (g : G) :
    setCorr R N g = if g ∈ N then 0 else 1 :=
  hR.setCorr_affine hdisj (by rw [hRc, hNc, hG]; ring) g

/-- `N R⁻¹ = (R N)⁻¹ = G − N` for an affine RDS. -/
theorem setCorr_affine_swap (hR : IsRDS R N lam) (hRc : R.card = q) (hNc : N.card = n)
    (hG : Fintype.card G = n * (q + 1)) (hdisj : Disjoint R N) (g : G) :
    setCorr N R g = if g ∈ N then 0 else 1 := by
  rw [setCorr_swap, hR.setCorr_affine' hRc hNc hG hdisj]
  simp only [hR.1.neg_mem_iff]

/-- The autocorrelation of `R − N` for an affine RDS: `n` on `N ∖ {0}`, `λ − 2` off `N`. -/
theorem sigCorr_rMinusN_affine (hR : IsRDS R N lam) (hRc : R.card = q) (hNc : N.card = n)
    (hG : Fintype.card G = n * (q + 1)) (hdisj : Disjoint R N) {g : G} (hg : g ≠ 0) :
    sigCorr (rMinusN R N) g = if g ∈ N then (n : ℤ) else lam - 2 := by
  rw [sigCorr_eq_of_lin (rMinusN_coe R N), hR.setCorr_self hg, hR.1.setCorr_self,
    hR.setCorr_affine' hRc hNc hG hdisj, hR.setCorr_affine_swap hRc hNc hG hdisj, hNc]
  split_ifs <;> push_cast <;> ring

theorem sigCorr_rMinusN_affine_zero (hRc : R.card = q) (hNc : N.card = n)
    (hdisj : Disjoint R N) : sigCorr (rMinusN R N) 0 = ((q + n : ℕ) : ℤ) := by
  rw [sigCorr_eq_of_lin (rMinusN_coe R N), setCorr_zero, setCorr_zero, setCorr_zero,
    setCorr_zero, Finset.inter_self, Finset.inter_self, Finset.inter_comm N R,
    Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty, hRc, hNc]
  push_cast
  ring

/-- C18: `R` an affine (q + 1, n, q, λ) RDS with `R ∩ N = ∅` and `λ = n + 2`: `R − N` is an
SDS (n(q + 1), q + n, n). -/
theorem isSDS_rMinusN_affine (hR : IsRDS R N lam) (hRc : R.card = q) (hNc : N.card = n)
    (hG : Fintype.card G = n * (q + 1)) (hdisj : Disjoint R N) (hlam : lam = n + 2) :
    IsSDS (q + n) (n : ℤ) (rMinusN R N) := by
  rw [isSDS_iff_sigCorr]
  refine ⟨sigCorr_rMinusN_affine_zero hRc hNc hdisj, fun g hg => ?_⟩
  rw [hR.sigCorr_rMinusN_affine hRc hNc hG hdisj hg, hlam]
  split_ifs <;> push_cast <;> ring

/-- C18: for `n ≥ 2`, `q > 0`, `R − N` is an SDS (for some λ) iff the RDS has λ = n + 2. -/
theorem exists_isSDS_rMinusN_affine_iff (hR : IsRDS R N lam) (hRc : R.card = q)
    (hNc : N.card = n) (hG : Fintype.card G = n * (q + 1)) (hdisj : Disjoint R N)
    (hn : 2 ≤ n) (hq : 0 < q) :
    (∃ mu : ℤ, IsSDS (q + n) mu (rMinusN R N)) ↔ lam = n + 2 := by
  refine ⟨fun ⟨mu, h⟩ => ?_, fun h => ⟨n, hR.isSDS_rMinusN_affine hRc hNc hG hdisj h⟩⟩
  rw [isSDS_iff_sigCorr] at h
  obtain ⟨r, hr⟩ : R.Nonempty := Finset.card_pos.mp (hRc ▸ hq)
  have hrN : r ∉ N := Finset.disjoint_left.mp hdisj hr
  have hr0 : r ≠ 0 := fun h => hrN (h ▸ hR.1.zero_mem)
  obtain ⟨y, hy, hy0⟩ := Finset.exists_mem_ne (hNc ▸ hn) (0 : G)
  have h1 := h.2 r hr0
  have h2 := h.2 y hy0
  rw [hR.sigCorr_rMinusN_affine hRc hNc hG hdisj hr0] at h1
  rw [hR.sigCorr_rMinusN_affine hRc hNc hG hdisj hy0] at h2
  simp only [hrN, hy, ↓reduceIte] at h1 h2
  omega

/-- C18 in terms of `q`: for `n ≥ 2`, `R − N` is an SDS iff `q = (n + 1)²`. -/
theorem exists_isSDS_rMinusN_affine_iff_sq (hR : IsRDS R N lam) (hRc : R.card = q)
    (hNc : N.card = n) (hG : Fintype.card G = n * (q + 1)) (hdisj : Disjoint R N)
    (hn : 2 ≤ n) (hq : 0 < q) :
    (∃ mu : ℤ, IsSDS (q + n) mu (rMinusN R N)) ↔ q = (n + 1) ^ 2 := by
  rw [hR.exists_isSDS_rMinusN_affine_iff hRc hNc hG hdisj hn hq,
    hR.affine_card hRc hNc hG hq]
  constructor
  · rintro rfl
    ring
  · intro h
    have h' : n * lam = n * (n + 2) := by nlinarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) h'

/-- C18 with the claim's parameters: `q = (n + 1)²` gives an SDS
(n((n + 1)² + 1), (n + 1)² + n, n). -/
theorem isSDS_rMinusN_affine_sq (hR : IsRDS R N lam) (hRc : R.card = (n + 1) ^ 2)
    (hNc : N.card = n) (hG : Fintype.card G = n * ((n + 1) ^ 2 + 1)) (hdisj : Disjoint R N)
    (hn : 2 ≤ n) : IsSDS ((n + 1) ^ 2 + n) (n : ℤ) (rMinusN R N) := by
  have hlam := (hR.exists_isSDS_rMinusN_affine_iff hRc hNc hG hdisj hn (by positivity)).mp
    ((hR.exists_isSDS_rMinusN_affine_iff_sq hRc hNc hG hdisj hn (by positivity)).mpr rfl)
  exact hR.isSDS_rMinusN_affine hRc hNc hG hdisj hlam

/-- C30(2)(a): `R` an affine (q + 1, n, q, λ) RDS with `R ∩ N = ∅` and `n = 4(λ + 1)`:
`G − 2R − N` is an SDS (n(q + 1), nq, q(n − 4)). -/
theorem isSDS_gMinusTwoRMinusN (hR : IsRDS R N lam) (hRc : R.card = q) (hNc : N.card = n)
    (hG : Fintype.card G = n * (q + 1)) (hdisj : Disjoint R N) (hn : n = 4 * (lam + 1)) :
    IsSDS (n * q) ((q : ℤ) * (n - 4)) (gMinusTwoRMinusN R N) := by
  rw [isSDS_iff_sigCorr]
  refine ⟨?_, fun g hg => ?_⟩
  · rw [sigCorr_eq_of_lin (gMinusTwoRMinusN_coe hdisj), setCorr_zero, setCorr_zero,
      setCorr_zero, setCorr_zero, Finset.inter_self, Finset.inter_self,
      Finset.inter_comm N R, Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty,
      hRc, hNc, hG]
    push_cast
    ring
  · rw [sigCorr_eq_of_lin (gMinusTwoRMinusN_coe hdisj), hR.setCorr_self hg,
      hR.1.setCorr_self, hR.setCorr_affine' hRc hNc hG hdisj,
      hR.setCorr_affine_swap hRc hNc hG hdisj, hRc, hNc, hG]
    split_ifs
    · push_cast
      ring
    · subst hn
      push_cast
      ring

/-- C30(2)(a) in terms of `q`: `q = (n/2 − 1)²`, i.e. `4q = (n − 2)²` (with `q > 0`). -/
theorem isSDS_gMinusTwoRMinusN_sq (hR : IsRDS R N lam) (hRc : R.card = q) (hNc : N.card = n)
    (hG : Fintype.card G = n * (q + 1)) (hdisj : Disjoint R N) (hq0 : 0 < q)
    (hq : 4 * (q : ℤ) = ((n : ℤ) - 2) ^ 2) :
    IsSDS (n * q) ((q : ℤ) * (n - 4)) (gMinusTwoRMinusN R N) := by
  have hn1 : 1 ≤ n := hNc ▸ hR.1.one_le_card
  have hqc : (q : ℤ) = n * lam + 1 := by exact_mod_cast hR.affine_card hRc hNc hG hq0
  refine hR.isSDS_gMinusTwoRMinusN hRc hNc hG hdisj ?_
  have h1 : (n : ℤ) * (4 * lam) = n * (n - 4) := by
    rw [hqc] at hq
    linear_combination hq
  have h2 := mul_left_cancel₀ (by positivity : (n : ℤ) ≠ 0) h1
  omega

/-- C30(2)(b): `R` an affine (q + 1, n, q, λ) RDS with `R ∩ N = ∅` and `λ + 4 = 4n`:
`G − R − 2N` is an SDS (n(q + 1), n(q + 1) − q, n(q + 1) − 2q). -/
theorem isSDS_gMinusRMinusTwoN (hR : IsRDS R N lam) (hRc : R.card = q) (hNc : N.card = n)
    (hG : Fintype.card G = n * (q + 1)) (hdisj : Disjoint R N) (hn : lam + 4 = 4 * n) :
    IsSDS (n * (q + 1) - q) ((n : ℤ) * (q + 1) - 2 * q) (gMinusRMinusTwoN R N) := by
  have hn1 : 1 ≤ n := hNc ▸ hR.1.one_le_card
  rw [isSDS_iff_sigCorr]
  refine ⟨?_, fun g hg => ?_⟩
  · rw [sigCorr_eq_of_lin (gMinusRMinusTwoN_coe hdisj), setCorr_zero, setCorr_zero,
      setCorr_zero, setCorr_zero, Finset.inter_self, Finset.inter_self,
      Finset.inter_comm N R, Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty,
      hRc, hNc, hG]
    have h2 : q ≤ n * (q + 1) := by nlinarith
    rw [Nat.cast_sub h2]
    push_cast
    ring
  · rw [sigCorr_eq_of_lin (gMinusRMinusTwoN_coe hdisj), hR.setCorr_self hg,
      hR.1.setCorr_self, hR.setCorr_affine' hRc hNc hG hdisj,
      hR.setCorr_affine_swap hRc hNc hG hdisj, hRc, hNc, hG]
    have hn' : (lam : ℤ) = 4 * n - 4 := by omega
    split_ifs
    · push_cast
      ring
    · push_cast
      rw [hn']
      ring

/-- C30(2)(b) in terms of `q`: `q = (2n − 1)²`. -/
theorem isSDS_gMinusRMinusTwoN_sq (hR : IsRDS R N lam) (hRc : R.card = q) (hNc : N.card = n)
    (hG : Fintype.card G = n * (q + 1)) (hdisj : Disjoint R N)
    (hq : (q : ℤ) = (2 * (n : ℤ) - 1) ^ 2) :
    IsSDS (n * (q + 1) - q) ((n : ℤ) * (q + 1) - 2 * q) (gMinusRMinusTwoN R N) := by
  have hn1 : 1 ≤ n := hNc ▸ hR.1.one_le_card
  have hq0 : 0 < q := by
    have : (1 : ℤ) ≤ (2 * (n : ℤ) - 1) ^ 2 := by nlinarith
    omega
  have hqc : (q : ℤ) = n * lam + 1 := by exact_mod_cast hR.affine_card hRc hNc hG hq0
  refine hR.isSDS_gMinusRMinusTwoN hRc hNc hG hdisj ?_
  have h1 : (n : ℤ) * lam = n * (4 * n - 4) := by
    rw [hqc] at hq
    linear_combination hq
  have h2 := mul_left_cancel₀ (by positivity : (n : ℤ) ≠ 0) h1
  omega

end IsRDS

end SignedDifferenceSets
