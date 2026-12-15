module

public import SignedDifferenceSets.FixedFibreCheck
public import SignedDifferenceSets.MultiplierDefect
public import SignedDifferenceSets.SelfConjugacy

/-!
# The fixed-fibre squeeze on `G` (G2 angle B)

Let `D` be an SDS on `G` fixed by `x ↦ t x` (`t` odd, prime to `|G|`; A2 supplies one,
`IsSDS.exists_fixed_of_defect`), and `ψ = (πE, πV) : G →+ (Fin r → ZMod 2) × ZMod q` onto,
fibres of size `c`. With `d e` the coset sum over `ψ = (e, 0)` (`fixedVec`) and
`ε_w = w · πE`: `walsh d w` is the twisted coset sum `Φ_w(0)` along `πV` (`walsh_fixedVec`),
`Φ_w` is constant on the cycles of `y ↦ t y` on `ZMod q`, so `Σ_{y ≠ 0} Φ_w(y) ≡ 0 (mod f)` when
those cycles are listed by an `OrbitCert` (each of length `f`), and `Σ_y Φ_w(y) = Σ_x ε_w(x) D(x)`
squares to `n` (`w ≠ 0`, `twist_sq_of_isSDS`) or `s²` (`w = 0`). When `2` is self-conjugate
mod `q` and `4 ∣ n`, C5 makes the coset sums along `πV` agree mod 2, so `Σ d` is even (`s` even,
`q` odd). This is `FibreOK` (`fibreOK_of_fixed`); `sqCheck` or `exact2Check` then rules it out.
`G2Cert` states a row on `Grp ms`: A2's hypotheses, the forms of `πE` and `πV` with preimages
of generators, the cycles, and the check (`G2Cert.not_hasSDS`). Credit: the G2 ideator round of
2026-11-21 (angle B), reviewed in R74.
-/

@[expose] public section

namespace SignedDifferenceSets.FixedFibre

open KleinTomography

/-! ### Cycles of `y ↦ t y` on `ZMod q` -/

/-- `(x, j) ↦ tq^j x` maps `T × {0, …, f − 1}` onto `ZMod q ∖ {0}` and has its size. -/
def OrbitCert (q : ℕ) [NeZero q] (tq : ZMod q) (T : Finset (ZMod q)) (f : ℕ) : Prop :=
  (T ×ˢ Finset.range f).image (fun p => tq ^ p.2 * p.1) = Finset.univ.erase 0 ∧
    (T ×ˢ Finset.range f).card = (Finset.univ.erase (0 : ZMod q)).card

instance {q : ℕ} [NeZero q] {tq : ZMod q} {T : Finset (ZMod q)} {f : ℕ} :
    Decidable (OrbitCert q tq T f) := by
  unfold OrbitCert; infer_instance

/-- A function constant on the cycles of `y ↦ tq y` sums to a multiple of `f` off `0`. -/
theorem dvd_sum_of_orbitCert {q : ℕ} [NeZero q] {tq : ZMod q} {T : Finset (ZMod q)} {f : ℕ}
    (h : OrbitCert q tq T f) (Φ : ZMod q → ℤ) (hΦ : ∀ x, Φ (tq * x) = Φ x) :
    (f : ℤ) ∣ ∑ x ∈ Finset.univ.erase 0, Φ x := by
  obtain ⟨himg, hcard⟩ := h
  have hpow (j : ℕ) (x : ZMod q) : Φ (tq ^ j * x) = Φ x := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, mul_comm (tq ^ j) tq, mul_assoc, hΦ, ih]
  have hinj : Set.InjOn (fun p : ZMod q × ℕ => tq ^ p.2 * p.1) ↑(T ×ˢ Finset.range f) := by
    rw [← Finset.card_image_iff, himg, hcard]
  rw [← himg, Finset.sum_image hinj, Finset.sum_product]
  refine Finset.dvd_sum fun x _ => ?_
  simp only [hpow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact dvd_mul_right _ _

/-! ### The fixed fibre of an SDS fixed by `t` -/

section Group

variable {G : Type*} [AddCommGroup G] [Fintype G] {r q : ℕ} [NeZero q]

/-- The character `e ↦ w · e` as a homomorphism. -/
def ehom (w : Fin r → ZMod 2) : (Fin r → ZMod 2) →+ ZMod 2 :=
  AddMonoidHom.mk' (dot w) (dot_add_right w)

/-- The coset sums of the fixed fibre `πV = 0` over `E = Fin r → ZMod 2`. -/
def fixedVec (πE : G →+ (Fin r → ZMod 2)) (πV : G →+ ZMod q) (D : G → SignType)
    (e : Fin r → ZMod 2) : ℤ :=
  contract (πE.prod πV) D (e, 0)

omit [NeZero q] in
theorem walsh_fixedVec (πE : G →+ (Fin r → ZMod 2)) (πV : G →+ ZMod q) (D : G → SignType)
    (w : Fin r → ZMod 2) :
    walsh (fixedVec πE πV D) w = twist ((ehom w).comp πE) πV D 0 := by
  rw [twist, ← Finset.sum_fiberwise (fibre πV 0) (fun g => πE g)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [fixedVec, contract, Finset.mul_sum]
  refine Finset.sum_congr ?_ fun g hg => ?_
  · ext g
    simp [fibre, Prod.ext_iff, and_comm]
  · obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hg
    rfl

/-- The sum of `Φ_w` over `ZMod q` is the character sum of `D`. -/
theorem sum_twist (ε : G →+ ZMod 2) (πV : G →+ ZMod q) (D : G → SignType) :
    ∑ y, twist ε πV D y = ∑ x, bitSign (ε x) * (D x : ℤ) :=
  sum_fibre πV _

omit [NeZero q] in
/-- `Φ_w` is constant on the cycles of `y ↦ t y`. -/
theorem twist_mul_eq {D : G → SignType} {t : ℕ} (htv : Nat.Coprime t (Fintype.card G))
    (ht2 : t % 2 = 1) (hfix : ∀ x, D (t • x) = D x) {tinv : ZMod q}
    (htinv : (t : ZMod q) * tinv = 1) (ε : G →+ ZMod 2) (πV : G →+ ZMod q) (y : ZMod q) :
    twist ε πV D ((t : ZMod q) * y) = twist ε πV D y := by
  have hbij : Function.Bijective fun x : G => t • x :=
    Finite.injective_iff_bijective.1 (by
      simpa only [natCast_zsmul] using
        zsmul_injective_of_isCoprime (G := G) (z := t) (Nat.isCoprime_iff_coprime.2 htv))
  have ht1 : (t : ZMod 2) = 1 := by
    rw [← ZMod.natCast_mod, ht2]; rfl
  have hV (x : G) : πV (t • x) = (t : ZMod q) * πV x := by rw [map_nsmul, nsmul_eq_mul]
  have hE (x : G) : ε (t • x) = ε x := by rw [map_nsmul, nsmul_eq_mul, ht1, one_mul]
  have hcancel (a b : ZMod q) (h : (t : ZMod q) * a = (t : ZMod q) * b) : a = b := by
    calc a = ((t : ZMod q) * tinv) * a := by rw [htinv, one_mul]
      _ = tinv * ((t : ZMod q) * a) := by ring
      _ = tinv * ((t : ZMod q) * b) := by rw [h]
      _ = b := by rw [← mul_assoc, mul_comm tinv, htinv, one_mul]
  symm
  refine Finset.sum_nbij (fun x => t • x) (fun x hx => ?_) (fun a _ b _ h => hbij.1 h)
    (fun x hx => ?_) (fun x _ => by simp [hE, hfix])
  · simp only [fibre, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [hV, hx]
  · obtain ⟨x', rfl⟩ := hbij.2 x
    refine ⟨x', ?_, rfl⟩
    simp only [fibre, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    exact hcancel _ _ (by rw [← hV, hx])

/-- What `D` fixed by `t` forces on its fixed fibre. -/
theorem fibreOK_of_fixed {k : ℕ} {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D) {t : ℕ}
    (htv : Nat.Coprime t (Fintype.card G)) (ht2 : t % 2 = 1) (hfix : ∀ x, D (t • x) = D x)
    (πE : G →+ (Fin r → ZMod 2)) (πV : G →+ ZMod q) (hsurj : Function.Surjective (πE.prod πV))
    {c : ℕ} (hcard : Fintype.card G = c * (2 ^ r * q)) {f : ℕ} {T : Finset (ZMod q)}
    (hT : OrbitCert q (t : ZMod q) T f) {tinv : ZMod q} (htinv : (t : ZMod q) * tinv = 1)
    {s : ℤ} (hss : s * s = k + lam * ((Fintype.card G : ℤ) - 1)) {par : Bool}
    (hpar : par = true → ∃ i, 0 < i ∧ (2 : ZMod q) ^ i = -1 ∧ q % 2 = 1 ∧ 1 < q ∧
      (4 : ℤ) ∣ (k : ℤ) - lam ∧ (2 : ℤ) ∣ s) :
    FibreOK r c f ((k : ℤ) - lam) (s * s) par (fixedVec πE πV D) := by
  have hcardH : Fintype.card G = c * Fintype.card ((Fin r → ZMod 2) × ZMod q) := by
    rw [hcard]; simp [Fintype.card_prod, ZMod.card]
  have hsurjE : Function.Surjective πE := fun e => by
    obtain ⟨x, hx⟩ := hsurj (e, 0); exact ⟨x, congrArg Prod.fst hx⟩
  have hsurjV : Function.Surjective πV := fun y => by
    obtain ⟨x, hx⟩ := hsurj (0, y); exact ⟨x, congrArg Prod.snd hx⟩
  -- the congruence for every `w`
  have hcong (w : Fin r → ZMod 2) :
      walsh (fixedVec πE πV D) w ≡ ∑ x, bitSign ((ehom w).comp πE x) * (D x : ℤ) [ZMOD f] := by
    rw [walsh_fixedVec, ← sum_twist ((ehom w).comp πE) πV D,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
    refine Int.modEq_iff_dvd.2 ?_
    rw [add_sub_cancel_left]
    exact dvd_sum_of_orbitCert hT _ (twist_mul_eq htv ht2 hfix htinv _ πV)
  refine ⟨fun e => ?_, fun w hw => ?_, ?_, fun hp => ?_⟩
  · have := abs_contract_le (πE.prod πV) D (e, 0)
    rwa [card_fibre_eq hsurj hcardH] at this
  · refine ⟨_, ?_, hcong w⟩
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hw (funext h)
    obtain ⟨u, hu⟩ := hsurjE (Pi.single i 1)
    have hεu : (ehom w).comp πE u = 1 := by
      have hwi : w i = 1 := by revert hi; generalize w i = z; revert z; decide
      simp only [AddMonoidHom.comp_apply, hu, ehom, AddMonoidHom.mk'_apply, dot]
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp [hwi]
    have h := twist_sq_of_isSDS hD ((ehom w).comp πE) (0 : G →+ Unit) (u := u) rfl hεu
    rw [Fintype.sum_unique] at h
    have hfull : twist ((ehom w).comp πE) (0 : G →+ Unit) D default =
        ∑ x, bitSign ((ehom w).comp πE x) * (D x : ℤ) := by
      simp [twist, fibre]
    rw [← hfull]; exact h
  · refine ⟨_, ?_, hcong 0⟩
    have hsum : ∑ x, bitSign ((ehom 0).comp πE x) * (D x : ℤ) = ∑ x, (D x : ℤ) := by
      simp [ehom, dot_zero_left, bitSign]
    rw [hsum, ← sq, hD.sum_sq, hss]
  · obtain ⟨i, hi, h2i, hq2, hq1, hn4, hs2⟩ := hpar hp
    have hc : ∀ h : ZMod q, 2 ^ i • h = -h := fun h => by
      rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, h2i, neg_one_mul]
    have hH : (Fintype.card (ZMod q) : ZMod 2) ≠ 0 := by
      rw [ZMod.card, ← ZMod.natCast_mod, hq2]; decide
    have hcardV : Fintype.card G = (c * 2 ^ r) * Fintype.card (ZMod q) := by
      rw [hcard, ZMod.card]; ring
    have hcon (y : ZMod q) := hD.contract_congr_pow πV hsurjV hcardV (p := 2) (j := 1) hi hc hH
      ⟨1, zmod_one_ne_zero hq1⟩ (by simpa using hn4) y 0
    -- `Σ d = contract πV D 0`
    have hd0 : ∑ e, fixedVec πE πV D e = contract πV D 0 := by
      rw [← walsh_zero, walsh_fixedVec]
      simp [twist, contract, fibre, ehom, dot_zero_left, bitSign]
    rw [hd0]
    -- `Σ D` is even and `≡ q · contract 0 (mod 2)`
    have hS : (∑ x, (D x : ℤ)) * (∑ x, (D x : ℤ)) = s * s := by rw [← sq, hD.sum_sq, hss]
    have hSe : (2 : ℤ) ∣ ∑ x, (D x : ℤ) := by
      rcases mul_self_eq_mul_self_iff.1 hS with h | h <;> rw [h]
      · exact hs2
      · exact (dvd_neg).2 hs2
    have hdiff : (2 : ℤ) ∣ ∑ x, (D x : ℤ) - q * contract πV D 0 := by
      have hsc : ∑ x, (D x : ℤ) = ∑ y, contract πV D y :=
        (sum_fibre πV fun x => (D x : ℤ)).symm
      rw [hsc, show (q : ℤ) * contract πV D 0 = ∑ _y : ZMod q, contract πV D 0 by
        simp [ZMod.card], ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun y _ => by simpa using (hcon y).symm.dvd
    have hmul : Even ((q : ℤ) * contract πV D 0) := by
      rw [even_iff_two_dvd]
      have := dvd_sub hSe hdiff
      simpa using this
    rcases Int.even_mul.1 hmul with hqe | hce
    · exfalso
      obtain ⟨j, hj⟩ := hqe
      omega
    · exact hce

end Group

/-! ### Rows -/

/-- `ψ` is onto when every `(Pi.single i 1, 0)` and `(0, 1)` has a preimage. -/
theorem prod_surjective {G : Type*} [AddCommGroup G] {r q : ℕ} [NeZero q]
    (ψ : G →+ (Fin r → ZMod 2) × ZMod q)
    (hE : ∀ i, ∃ g, ψ g = (Pi.single i 1, 0)) (hV : ∃ g, ψ g = (0, 1)) :
    Function.Surjective ψ := by
  classical
  intro y
  rw [← AddMonoidHom.mem_range]
  obtain ⟨e, x⟩ := y
  have hy : ((e, x) : (Fin r → ZMod 2) × ZMod q) =
      ∑ i, (e i).val • ((Pi.single i 1 : Fin r → ZMod 2), (0 : ZMod q)) +
        x.val • ((0 : Fin r → ZMod 2), (1 : ZMod q)) := by
    refine Prod.ext (funext fun j => ?_) ?_
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, add_zero,
        Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_eq_single j (fun i _ hij => by rw [Pi.single_eq_of_ne (Ne.symm hij),
        smul_zero]) (by simp), Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    · simp [Prod.snd_sum]
  rw [hy]
  refine AddSubgroup.add_mem _ (AddSubgroup.sum_mem _ fun i _ => AddSubgroup.nsmul_mem _ ?_ _)
    (AddSubgroup.nsmul_mem _ ?_ _)
  · obtain ⟨g, hg⟩ := hE i; exact ⟨g, hg⟩
  · obtain ⟨g, hg⟩ := hV; exact ⟨g, hg⟩

/-- The checks after A2 and `fibreOK_of_fixed`: `sqCheck`, or `exact2Check` when `r = 2`. -/
theorem false_of_check {r c f rt rt0 : ℕ} {par exact : Bool}
    (h : if exact then r = 2 ∧ exact2Check c f rt rt0 par = true
      else sqCheck r c f rt rt0 par = true)
    {d : (Fin r → ZMod 2) → ℤ} (hd : FibreOK r c f ((rt : ℤ) * rt) ((rt0 : ℤ) * rt0) par d) :
    False := by
  split_ifs at h
  · obtain ⟨rfl, h⟩ := h
    exact false_of_exact2Check h hd
  · exact false_of_sqCheck h hd

/-- A G2 row for angles A and B: the group `Grp ms`, `(k, λ)`, the multiplier `t` with
`n₁ = t^e`, `k − λ = n₁ m₄ = rt²`, `s² = k + λ (v − 1)`; the forms `As` (`πE`) and `aV` (`πV`
onto `ZMod q`), preimages `P`, `pV` of the generators, fibre size `c`, the cycle length `f` with
representatives `Ts`, `t⁻¹ mod q`, the parity data `par`, `i` (`2^i ≡ −1 mod q`) and the check
(`exact`: `exact2Check`, else `sqCheck`). -/
structure G2Cert where
  ms : List ℕ
  k : ℕ
  lam : ℤ
  t : ℕ
  e : ℕ
  m4 : ℕ
  s : ℕ
  rt : ℕ
  As : List (List ℕ)
  aV : List ℕ
  q : ℕ
  P : List (List ℕ)
  pV : List ℕ
  c : ℕ
  f : ℕ
  Ts : List ℕ
  tinv : ℕ
  par : Bool
  i : ℕ
  exact : Bool

/-- Everything `G2Cert.not_hasSDS` needs, by trial division and the checks. -/
def G2Cert.Ok (C : G2Cert) : Prop :=
  (∀ m ∈ C.ms, 0 < m) ∧ 1 < C.q ∧
    (C.k : ℤ) - C.lam = C.rt * C.rt ∧ (C.k : ℤ) - C.lam = ((C.t ^ C.e : ℕ) : ℤ) * C.m4 ∧
    0 < C.m4 ∧ Nat.Coprime C.ms.prod (C.t ^ C.e) ∧ IsPrimeTD C.t ∧
    Nat.Coprime C.t C.ms.prod ∧ C.t % 2 = 1 ∧
    (C.s : ℤ) * C.s = C.k + C.lam * ((C.ms.prod : ℤ) - 1) ∧
    (C.ms.prod : ℤ) - 2 * C.s + C.lam < ((C.t ^ C.e : ℕ) : ℤ) ∧
    (∀ j ∈ List.range C.As.length, FormOk 2 (C.As.getD j []) C.ms) ∧ FormOk C.q C.aV C.ms ∧
    (∀ j ∈ List.range C.As.length, ∀ i ∈ List.range C.As.length,
      dotL C.ms (C.As.getD i []) (C.P.getD j []) % 2 = if i = j then 1 else 0) ∧
    (∀ j ∈ List.range C.As.length, dotL C.ms C.aV (C.P.getD j []) % C.q = 0) ∧
    (∀ i ∈ List.range C.As.length, dotL C.ms (C.As.getD i []) C.pV % 2 = 0) ∧
    dotL C.ms C.aV C.pV % C.q = 1 ∧
    C.ms.prod = C.c * (2 ^ C.As.length * C.q) ∧ (C.t * C.tinv) % C.q = 1 ∧
    (C.par = true → 0 < C.i ∧ 2 ^ C.i % C.q = C.q - 1 ∧ C.q % 2 = 1 ∧
      (4 : ℤ) ∣ (C.k : ℤ) - C.lam ∧ 2 ∣ C.s) ∧
    (if C.exact then C.As.length = 2 ∧ exact2Check C.c C.f C.rt C.s C.par = true
      else sqCheck C.As.length C.c C.f C.rt C.s C.par = true) ∧
    (if h : 0 < C.q then @OrbitCert C.q ⟨h.ne'⟩ (C.t : ZMod C.q)
      (C.Ts.map fun x : ℕ => (x : ZMod C.q)).toFinset C.f else False)

instance (C : G2Cert) : Decidable C.Ok := by
  unfold G2Cert.Ok; infer_instance

theorem natCast_zmod_two_of_mod {n b : ℕ} (h : n % 2 = b) : (n : ZMod 2) = (b : ZMod 2) := by
  rw [← ZMod.natCast_mod, h]

/-- A row meeting `G2Cert.Ok` has no SDS: A2 makes a translate of `±D` fixed by `t`
(`IsSDS.exists_fixed_of_defect`), its fixed fibre meets `FibreOK` (`fibreOK_of_fixed`), and the
check rules that out. -/
theorem G2Cert.not_hasSDS {C : G2Cert} (h : C.Ok) (inst : Fintype (Grp C.ms)) :
    ¬ @HasSDS (Grp C.ms) _ inst C.k C.lam := by
  rintro ⟨D, hD⟩
  obtain ⟨-, hq1, hrt, hn1, hm4, hcopn, htp, htv, ht2, hss, hL, hFE, hFV, hPE, hPV, hpE, hpV,
    hcard, htinv, hpar, hchk, hO⟩ := h
  have : NeZero C.q := ⟨by omega⟩
  simp only [show 0 < C.q by omega, ↓reduceDIte] at hO
  have hcardG : Fintype.card (Grp C.ms) = C.ms.prod := Grp.card_eq C.ms
  have htprime := htp.prime
  obtain ⟨D', hD', hfix⟩ := hD.exists_fixed_of_defect (n₁ := ((C.t ^ C.e : ℕ) : ℤ)) (m := C.m4)
    hn1 (by have := htprime.pos; positivity) (by exact_mod_cast hm4)
    (by rw [hcardG]; exact Nat.isCoprime_iff_coprime.2 hcopn) (s := C.s)
    (by rw [hcardG]; exact hss) (by rw [hcardG]; exact hL) (t := C.t)
    (by rw [hcardG]; exact htv) (fun p hp hpd => by
      have hpt : p = C.t := (Nat.prime_dvd_prime_iff_eq hp htprime).1
        (hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.1 hpd))
      exact ⟨1, fun x => by rw [hpt, pow_one]⟩)
  set r := C.As.length with hr
  have hF (i : Fin r) : FormOk 2 (C.As.getD i []) C.ms := hFE i (List.mem_range.2 i.isLt)
  let πE : Grp C.ms →+ (Fin r → ZMod 2) :=
    AddMonoidHom.pi fun i => form 2 (C.As.getD i []) C.ms (hF i)
  let πV : Grp C.ms →+ ZMod C.q := form C.q C.aV C.ms hFV
  have hπE (xs : List ℕ) (j : Fin r) :
      πE (Grp.ofList C.ms xs) j = (dotL C.ms (C.As.getD j []) xs : ZMod 2) :=
    form_ofList 2 _ _ _ xs
  have hπV (xs : List ℕ) : πV (Grp.ofList C.ms xs) = (dotL C.ms C.aV xs : ZMod C.q) :=
    form_ofList C.q _ _ _ xs
  have hsurj : Function.Surjective (πE.prod πV) := by
    refine prod_surjective _ (fun i => ⟨Grp.ofList C.ms (C.P.getD i []), ?_⟩)
      ⟨Grp.ofList C.ms C.pV, ?_⟩
    · refine Prod.ext (funext fun j => ?_) ?_
      · change πE _ j = _
        rw [hπE, natCast_zmod_two_of_mod (hPE i (List.mem_range.2 i.isLt) j
          (List.mem_range.2 j.isLt))]
        by_cases hij : j = i
        · subst hij; simp
        · have : (j : ℕ) ≠ i := fun h => hij (Fin.ext h)
          simp [hij, this]
      · change πV _ = _
        rw [hπV, ← ZMod.natCast_mod, hPV i (List.mem_range.2 i.isLt)]
        simp
    · refine Prod.ext (funext fun j => ?_) ?_
      · change πE _ j = _
        rw [hπE, natCast_zmod_two_of_mod (hpE j (List.mem_range.2 j.isLt))]
        simp
      · change πV _ = _
        rw [hπV, ← ZMod.natCast_mod, hpV]
        simp
  have hcard' : Fintype.card (Grp C.ms) = C.c * (2 ^ r * C.q) := by rw [hcardG, hcard]
  have htinv' : (C.t : ZMod C.q) * (C.tinv : ZMod C.q) = 1 := by
    rw [← Nat.cast_mul, ← ZMod.natCast_mod, htinv, Nat.cast_one]
  have hok := fibreOK_of_fixed hD' (by rw [hcardG]; exact htv) ht2 hfix πE πV hsurj hcard' hO
    htinv' (s := C.s) (by rw [hcardG]; exact hss) (par := C.par) (fun hp => by
      obtain ⟨hi, h2i, hq2, hn4, hs2⟩ := hpar hp
      refine ⟨C.i, hi, ?_, hq2, hq1, hn4, by exact_mod_cast hs2⟩
      have h1 : ((2 ^ C.i : ℕ) : ZMod C.q) = ((C.q - 1 : ℕ) : ZMod C.q) := by
        rw [← ZMod.natCast_mod, h2i]
      rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub (by omega), ZMod.natCast_self,
        Nat.cast_one, zero_sub] at h1
      exact h1)
  rw [hrt] at hok
  exact false_of_check hchk hok

end SignedDifferenceSets.FixedFibre
