module

public import SignedDifferenceSets.Fincke
public import SignedDifferenceSets.ModQSplit
public import SignedDifferenceSets.ContractionCheck

/-!
# I25: the mod-`q` split on a quotient, closed by lattice enumeration

For a prime `q ∣ n = k − λ` and a quotient `H` of order prime to `q`, a vector `b` on `H` meeting
C3's demands (`Demands`) has `b b^(−1) = n + λc H`, so `ψ(b) ψ(b^(−1)) = 0` for every nontrivial
character `ψ` into a field of characteristic `q` (`Demands.charSum_mul_charSum_neg`: C24 on `H`).
A class of characters (`Cls`): `ζ` a root of `P = X^f + Σ flᵢ X^i` in `AlgebraicClosure (ZMod q)`,
`X^m ≡ 1 (mod P)` and Bézout certificates for every `X^{m/p} − 1`, so `ζ` has order `m`;
`ψ(x) = ζ^{e(x)}` for an exponent `e` additive on `H`'s numbering. `ψ(b) = 0` gives `f` rows
`Σᵢ [X^{e(i)} mod P]_r bᵢ ≡ 0 (mod q)` (Vandermonde on the conjugates `ζ^{q^l}`, `q^l` distinct
mod `m`), `ψ(b^(−1)) = 0` the rows of `−e`. A self-inverse class (`q^j ≡ −1 (mod m)`) gives its
rows, every other pair of classes one side; the first pair's side is fixed (`b ↦ b ∘ neg`).
A branch (`branchOK`): the kernel's echelon form mod `q` gives generators `Γ` of the branch
lattice, `Γ = C B`, and `Fincke.fpOK` lists every `x` with `x B` of the right square sum and sum,
none of them meeting the demands.
-/

@[expose] public section

namespace SignedDifferenceSets

open Finset

/-! ### C24 on a quotient, from the demands -/

section C24

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] {c k : ℕ} {lam : ℤ}
  {b : H → ℤ}

theorem Demands.autocorr' (hb : Demands c k lam b) (g : H) :
    ∑ y, b y * b (y + g) = (if g = 0 then (k : ℤ) - lam else 0) + lam * c := by
  by_cases hg : g = 0
  · subst hg
    rw [ite_eq_left rfl]
    simp only [add_zero]
    rw [hb.sq]
    ring
  · rw [ite_eq_right hg, zero_add, hb.corr g hg]

omit [DecidableEq H] in
/-- C24 on `H`: `ψ(b) ψ(b^(−1)) = 0` for `q ∣ k − λ`, `char K = q` and `Σ ψ = 0`. -/
theorem Demands.charSum_mul_charSum_neg {K : Type*} [Field K] (hb : Demands c k lam b) (q : ℕ)
    [CharP K q] (hq : (q : ℤ) ∣ (k : ℤ) - lam) (ψ : Multiplicative H →* K)
    (hψ : ∑ x : H, ψ (Multiplicative.ofAdd x) = 0) :
    (∑ x, (b x : K) * ψ (Multiplicative.ofAdd x)) *
      (∑ x, (b (-x) : K) * ψ (Multiplicative.ofAdd x)) = 0 := by
  classical
  have hψadd : ∀ y g : H, ψ (Multiplicative.ofAdd (y + g)) * ψ (Multiplicative.ofAdd (-y)) =
      ψ (Multiplicative.ofAdd g) := by
    intro y g
    rw [← map_mul, ← ofAdd_add]
    congr 2
    abel
  have hn : (((k : ℤ) - lam : ℤ) : K) = 0 := by
    obtain ⟨c', hc⟩ := hq
    rw [hc, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul]
  have hneg : ∑ x, (b (-x) : K) * ψ (Multiplicative.ofAdd x) =
      ∑ y, (b y : K) * ψ (Multiplicative.ofAdd (-y)) :=
    Fintype.sum_equiv (Equiv.neg H) _ _ fun x => by simp
  rw [hneg, Finset.sum_mul_sum, Finset.sum_comm]
  have hre : ∀ y : H, ∑ x, (b x : K) * ψ (Multiplicative.ofAdd x) *
      ((b y : K) * ψ (Multiplicative.ofAdd (-y))) =
      ∑ g, ψ (Multiplicative.ofAdd g) * ((b y * b (y + g) : ℤ) : K) := by
    intro y
    rw [← Fintype.sum_equiv (Equiv.addLeft y) (fun g => (b (y + g) : K) *
      ψ (Multiplicative.ofAdd (y + g)) * ((b y : K) * ψ (Multiplicative.ofAdd (-y))))
      _ fun g => rfl]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← hψadd y g, Int.cast_mul]
    ring
  rw [Finset.sum_congr rfl fun y _ => hre y, Finset.sum_comm]
  have hac : ∀ g : H, ∑ y, ψ (Multiplicative.ofAdd g) * ((b y * b (y + g) : ℤ) : K) =
      ψ (Multiplicative.ofAdd g) * (((if g = 0 then (k : ℤ) - lam else 0) + lam * c : ℤ) : K) := by
    intro g
    rw [← Finset.mul_sum, ← Int.cast_sum, hb.autocorr' g]
  rw [Finset.sum_congr rfl fun g _ => hac g]
  simp only [Int.cast_add, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hψ, zero_mul,
    add_zero]
  rw [Finset.sum_eq_single (0 : H) (fun g _ hg => by rw [ite_eq_right hg, Int.cast_zero, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, hn, mul_zero]

omit [DecidableEq H] in
theorem Demands.comp_neg (hb : Demands c k lam b) : Demands c k lam (fun x => b (-x)) where
  bound x := hb.bound _
  sq := by rw [← hb.sq]; exact Fintype.sum_equiv (Equiv.neg H) _ _ fun _ => rfl
  corr g hg := by
    rw [← hb.corr (-g) (neg_ne_zero.2 hg)]
    refine Fintype.sum_equiv (Equiv.neg H) _ _ fun x => ?_
    simp only [Equiv.neg_apply, neg_add_rev]
    rw [add_comm (-g) (-x)]
  abs := by
    rw [Fintype.sum_equiv (Equiv.neg H) (fun x => |b (-x)|) (fun u => |b u|) fun _ => rfl]
    exact hb.abs
  parity := by
    rw [Fintype.sum_equiv (Equiv.neg H) (fun x => |b (-x)|) (fun u => |b u|) fun _ => rfl]
    exact hb.parity

end C24

namespace QuotSplit

open ModQSplit

/-! ### Characters from exponents on the numbering -/

section Chars

variable {H : Type*} [AddCommGroup H] [Indexed H] {K : Type*} [Field K]

/-- `e` is additive mod `m` on the numbering `0, …, h − 1` of `H`. -/
def addOK (h : ℕ) (add : ℕ → ℕ → ℕ) (m : ℕ) (e : ℕ → ℕ) : Bool :=
  (List.range h).all fun i => (List.range h).all fun j => e (add i j) % m == (e i + e j) % m

theorem addOK_spec {m : ℕ} {e : ℕ → ℕ}
    (h : addOK (Indexed.size H) (Indexed.addIdx H) m e = true) (x y : H) :
    e (Indexed.equiv (x + y)) % m = (e (Indexed.equiv x) + e (Indexed.equiv y)) % m := by
  simp only [addOK, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  rw [Indexed.equiv_add]
  exact h _ (Indexed.equiv x).isLt _ (Indexed.equiv y).isLt

theorem mod_self_add {a m : ℕ} (hm : 0 < m) (h : a % m = (a + a) % m) : a % m = 0 := by
  have hr : a % m < m := Nat.mod_lt _ hm
  rw [Nat.add_mod] at h
  rcases Nat.lt_or_ge (a % m + a % m) m with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at h; omega
  · have h2 : (a % m + a % m) % m = a % m + a % m - m := by
      rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (show a % m + a % m - m < m by omega)]
    rw [h2] at h
    omega

/-- `x ↦ ζ^{e(x)}` for `ζ^m = 1` and `e` additive mod `m`. -/
def expChar (ζ : K) (m : ℕ) (hm : 0 < m) (hζ : ζ ^ m = 1) (e : ℕ → ℕ)
    (he : ∀ x y : H, e (Indexed.equiv (x + y)) % m =
      (e (Indexed.equiv x) + e (Indexed.equiv y)) % m) : Multiplicative H →* K where
  toFun x := ζ ^ e (Indexed.equiv (Multiplicative.toAdd x))
  map_one' := by
    have h0 := he 0 0
    rw [add_zero] at h0
    simp only [toAdd_one]
    rw [← pow_mod_eq hζ, mod_self_add hm h0, pow_zero]
  map_mul' x y := by
    simp only [toAdd_mul]
    rw [← pow_mod_eq hζ, he, pow_mod_eq hζ, pow_add]

theorem expChar_apply {ζ : K} {m : ℕ} {hm : 0 < m} {hζ : ζ ^ m = 1} {e : ℕ → ℕ} {he} (x : H) :
    expChar ζ m hm hζ e he (Multiplicative.ofAdd x) = ζ ^ e (Indexed.equiv x) := rfl

end Chars

/-! ### Polynomials mod `P` -/

section Poly

variable {K : Type*} [Field K] (q : ℕ) [CharP K q] (ζ : K)

/-- `[T, X T, …, X^k T]` mod `P`. -/
def powList (fl : List ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, T => [T]
  | k + 1, T => T :: powList fl k (mulX q fl T)

theorem powList_spec {fl : List ℕ} (hq : 0 < q) (h0 : 0 < fl.length)
    (hf : ζ ^ fl.length + pEval ζ fl = 0) :
    ∀ (k : ℕ) (T : List ℕ), T.length = fl.length → ∀ j ≤ k,
      ((powList q fl k T).getD j []).length = fl.length ∧
        pEval ζ ((powList q fl k T).getD j []) = ζ ^ j * pEval ζ T
  | 0, T, hT, j, hj => by
    obtain rfl : j = 0 := by omega
    simp [powList, hT]
  | k + 1, T, hT, j, hj => by
    rcases j with _ | j
    · simp [powList, hT]
    · simp only [powList, List.getD_cons_succ]
      have ih := powList_spec hq h0 hf k (mulX q fl T) (length_mulX q hT h0) j (by omega)
      rw [pEval_mulX q ζ hq hT h0 hf] at ih
      exact ⟨ih.1, by rw [ih.2, pow_succ]; ring⟩

/-- `w a mod q` coefficientwise. -/
def scaleP (w : ℕ) (A : List ℕ) : List ℕ := A.map fun a => w * a % q

theorem pEval_scaleP (w : ℕ) : ∀ A : List ℕ, pEval ζ (scaleP q w A) = w * pEval ζ A
  | [] => by simp [scaleP, pEval]
  | a :: as => by
    have := pEval_scaleP w as
    simp only [scaleP, List.map_cons, pEval] at this ⊢
    rw [this, cast_mod]
    push_cast
    ring

theorem pEval_zeros : ∀ A : List ℕ, pEval ζ (A.map fun _ => 0) = 0
  | [] => by simp [pEval]
  | a :: as => by
    simp only [List.map_cons, pEval]
    rw [pEval_zeros as]
    simp

/-- `w A mod P`. -/
def mulModP (fl : List ℕ) : List ℕ → List ℕ → List ℕ
  | [], A => A.map fun _ => 0
  | w :: ws, A => addP q (scaleP q w A) (mulModP fl ws (mulX q fl A))

theorem pEval_mulModP {fl : List ℕ} (hq : 0 < q) (h0 : 0 < fl.length)
    (hf : ζ ^ fl.length + pEval ζ fl = 0) :
    ∀ (ws A : List ℕ), A.length = fl.length →
      pEval ζ (mulModP q fl ws A) = pEval ζ ws * pEval ζ A
  | [], A, _ => by
    simp only [mulModP]
    rw [pEval_zeros]
    simp [pEval]
  | w :: ws, A, hA => by
    rw [mulModP, pEval_addP, pEval_scaleP,
      pEval_mulModP hq h0 hf ws _ (length_mulX q hA h0), pEval_mulX q ζ hq hA h0 hf, pEval]
    ring

/-- `A − 1` (constant term first). -/
def subOne : List ℕ → List ℕ
  | [] => []
  | a :: as => ((a + (q - 1)) % q) :: as

theorem length_subOne : ∀ A : List ℕ, (subOne q A).length = A.length
  | [] => rfl
  | _ :: _ => rfl

theorem pEval_subOne (hq : 0 < q) : ∀ A : List ℕ, A ≠ [] → pEval ζ (subOne q A) = pEval ζ A - 1
  | [], h => absurd rfl h
  | a :: as, _ => by
    simp only [subOne, pEval]
    rw [cast_mod]
    push_cast
    rw [Nat.cast_sub hq, CharP.cast_eq_zero K q]
    ring

end Poly

/-! ### The Frobenius conjugates -/

/-- `ζ^a = ζ^b` gives `a ≡ b (mod orderOf ζ)` in a field. -/
theorem mod_eq_of_pow_eq {K : Type*} [Field K] {ζ : K} {m a b : ℕ} (hord : orderOf ζ = m)
    (hm : 0 < m) (h : ζ ^ a = ζ ^ b) : a % m = b % m := by
  have hζ : ζ ^ m = 1 := hord ▸ pow_orderOf_eq_one ζ
  have hz : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at hζ
    exact zero_ne_one hζ
  have key : ∀ a b : ℕ, b ≤ a → ζ ^ a = ζ ^ b → a % m = b % m := by
    intro a b hab h
    have h1 : ζ ^ (a - b) = 1 := by
      have : ζ ^ (a - b) * ζ ^ b = 1 * ζ ^ b := by
        rw [← pow_add, Nat.sub_add_cancel hab, one_mul, h]
      exact mul_right_cancel₀ (pow_ne_zero b hz) this
    have h2 := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at h2
    exact ((Nat.modEq_iff_dvd' hab).2 h2).symm
  rcases le_total b a with hab | hab
  · exact key a b hab h
  · exact (key b a hab h.symm).symm

theorem dvd_of_frobenius {K : Type*} [Field K] {q : ℕ} [hq : Fact q.Prime] [CharP K q] {ζ : K}
    {m f : ℕ} (hord : orderOf ζ = m) (hm : 0 < m)
    (hnd : ((List.range f).map fun l => q ^ l % m).Nodup)
    (C : ℕ → ℤ) (h0 : ∑ r ∈ range f, (C r : K) * ζ ^ r = 0) : ∀ r < f, (q : ℤ) ∣ C r := by
  have : ExpChar K q := ExpChar.prime hq.out
  have hconj : ∀ l : ℕ, ∑ r ∈ range f, (C r : K) * (ζ ^ q ^ l) ^ r = 0 := by
    intro l
    have := congrArg (fun z : K => z ^ q ^ l) h0
    simp only [zero_pow (pow_ne_zero l hq.out.ne_zero)] at this
    rw [← this, sum_pow_char_pow]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (q ^ l) r]
    congr 1
    rw [← iterateFrobenius_def (R := K) q l, map_intCast]
  set v : Fin f → K := fun l => ζ ^ q ^ (l : ℕ)
  have hinj : Function.Injective v := by
    intro l l' hll'
    simp only [v] at hll'
    exact Fin.ext (List.inj_on_of_nodup_map hnd (List.mem_range.2 l.isLt)
      (List.mem_range.2 l'.isLt) (mod_eq_of_pow_eq hord hm hll'))
  have hdet := (Matrix.det_vandermonde_ne_zero_iff (v := v)).2 hinj
  have hmv : (Matrix.vandermonde v).mulVec (fun r : Fin f => (C r : K)) = 0 := by
    funext l
    rw [Matrix.mulVec_apply_eq_sum]
    simp only [Matrix.vandermonde_apply, Pi.zero_apply, v]
    have e := Fin.sum_univ_eq_sum_range (fun r => (ζ ^ q ^ (l : ℕ)) ^ r * (C r : K)) f
    rw [e, ← hconj l]
    exact sum_congr rfl fun r _ => mul_comm _ _
  have hz := Matrix.eq_zero_of_mulVec_eq_zero hdet hmv
  intro r hr
  have := congrFun hz ⟨r, hr⟩
  simp only [Pi.zero_apply] at this
  exact (CharP.intCast_eq_zero_iff K q _).1 this

/-- The field the characters take values in. -/
abbrev ACl (q : ℕ) [Fact q.Prime] : Type := AlgebraicClosure (ZMod q)

/-! ### Classes of characters -/

/-- A class of characters: order `m`, `P = X^f + Σ flᵢ X^i`, exponent coefficients `cs` (one per
factor of `H`), Bézout certificates `ws` (`(p, w)`: `w (X^{m/p} − 1) ≡ 1 (mod P)` for each
divisor `p ≥ 2` of `m`), and `j` with `q^j ≡ −1 (mod m)` for a self-inverse class. -/
structure Cls where
  m : ℕ
  fl : List ℕ
  cs : List ℕ
  ws : List (ℕ × List ℕ)
  j : ℕ

/-- `Σ_l cs_l · digit_l(i)`, factors and coefficients least significant first. -/
def expoRev : List ℕ → List ℕ → ℕ → ℕ
  | d :: ds, c :: cs, i => c * (i % d) + expoRev ds cs (i / d)
  | _, _, _ => 0

/-- The exponent of element `i` in the mixed radix `ds` (first factor most significant). -/
def expo (ds cs : List ℕ) (i : ℕ) : ℕ := expoRev ds.reverse cs.reverse i

/-- `X^0, …, X^m mod P`. -/
def tabOf (q : ℕ) (cl : Cls) : List (List ℕ) := powList q cl.fl cl.m (oneP cl.fl.length)

/-- The rows `r < f`: `Σᵢ [X^{e(i) mod m} mod P]_r yᵢ`. -/
def rowsOf (q h : ℕ) (cl : Cls) (e : ℕ → ℕ) : List (List ℤ) :=
  let T := tabOf q cl
  let cols := (List.range h).map fun i => T.getD (e i % cl.m) []
  (List.range cl.fl.length).map fun r => cols.map fun col => ((col.getD r 0 : ℕ) : ℤ)

/-- The rows of `ψ(b) = 0`. -/
def rowsE (q h : ℕ) (ds : List ℕ) (cl : Cls) : List (List ℤ) := rowsOf q h cl (expo ds cl.cs)

/-- The rows of `ψ(b^(−1)) = 0`. -/
def rowsN (q h : ℕ) (ds : List ℕ) (cl : Cls) : List (List ℤ) :=
  rowsOf q h cl fun i => cl.m - expo ds cl.cs i % cl.m

/-- The divisors `p ≥ 2` of `m`. -/
def divsOf (m : ℕ) : List ℕ := (List.range (m + 1)).filter fun p => 2 ≤ p && m % p == 0

/-- `X^m ≡ 1 (mod P)`, `e` additive and not `≡ 0`, the Bézout certificates, `q^l mod m`
distinct for `l < f`. -/
def clsOK (q h : ℕ) (add : ℕ → ℕ → ℕ) (ds : List ℕ) (cl : Cls) : Bool :=
  let f := cl.fl.length
  let T := tabOf q cl
  let e := expo ds cl.cs
  decide (0 < f) && decide (0 < cl.m) && T.getD cl.m [] == oneP f &&
    addOK h add cl.m e && (List.range h).any (fun g => e g % cl.m != 0) &&
    (divsOf cl.m).all (fun p => cl.ws.any fun pw => pw.1 == p &&
      mulModP q cl.fl pw.2 (subOne q (T.getD (cl.m / p) [])) == oneP f) &&
    decide ((List.range f).map (fun l => q ^ l % cl.m)).Nodup

/-- A self-inverse class: `q^j ≡ −1 (mod m)`. -/
def selfOK (q : ℕ) (cl : Cls) : Bool := (q ^ cl.j + 1) % cl.m == 0

/-- The vector of `b` on the numbering. -/
def yOf {H : Type*} [AddCommGroup H] [Indexed H] (b : H → ℤ) : List ℤ :=
  List.ofFn fun i : Fin (Indexed.size H) => b (Indexed.equiv.symm i)

section ClassRows

variable {H : Type*} [AddCommGroup H] [Fintype H] [Indexed H]

omit [Fintype H] in
theorem length_yOf (b : H → ℤ) : (yOf b).length = Indexed.size H := by simp [yOf]

omit [Fintype H] in
theorem getD_yOf (b : H → ℤ) {i : ℕ} (hi : i < Indexed.size H) :
    (yOf b).getD i 0 = b (Indexed.equiv.symm ⟨i, hi⟩) := by
  simp [yOf, List.getD_eq_getElem?_getD, hi]

/-- A sum over `H` on the numbering. -/
theorem sum_numbering {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ x : H, f (Indexed.equiv x) = ∑ i ∈ range (Indexed.size H), f i := by
  rw [Equiv.sum_comp Indexed.equiv (fun i => f i), Fin.sum_univ_eq_sum_range]

omit [Fintype H] in
theorem dotZ_rowsOf {q : ℕ} {cl : Cls} {e : ℕ → ℕ} {r : List ℤ}
    (hr : r ∈ rowsOf q (Indexed.size H) cl e) (b : H → ℤ) :
    ∃ t < cl.fl.length, dotZ r (fun i => (yOf b).getD i 0) = ∑ i ∈ range (Indexed.size H),
      (((tabOf q cl).getD (e i % cl.m) []).getD t 0 : ℤ) * (yOf b).getD i 0 := by
  simp only [rowsOf, List.mem_map, List.mem_range] at hr
  obtain ⟨t, ht, rfl⟩ := hr
  refine ⟨t, ht, ?_⟩
  rw [dotZ_eq_sum]
  simp only [List.length_map, List.length_range]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

end ClassRows

/-- `ζ^a = ζ^{m − b mod m}` when `ζ^a ζ^b = 1` and `ζ^m = 1`. -/
theorem pow_eq_pow_sub_mod {K : Type*} [Field K] {ζ : K} {m a b : ℕ} (hζ : ζ ^ m = 1)
    (hm : 0 < m) (h : ζ ^ a * ζ ^ b = 1) : ζ ^ a = ζ ^ (m - b % m) := by
  have hz : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at hζ
    exact zero_ne_one hζ
  have h2 : ζ ^ (m - b % m) * ζ ^ b = 1 := by
    rw [← pow_mod_eq hζ b, ← pow_add, Nat.sub_add_cancel (Nat.mod_lt _ hm).le, hζ]
  exact mul_right_cancel₀ (pow_ne_zero b hz) (h.trans h2.symm)

/-- What a class gives: a character `ψ` with `Σ ψ = 0`, the rows of `ψ(b) = 0` and of
`ψ(b^(−1)) = 0`, and `ψ(b^(−1)) = ψ(b)^{q^j}` for a self-inverse class. -/
theorem cls_spec {H : Type*} [AddCommGroup H] [Fintype H] [Indexed H] {q : ℕ} [hq : Fact q.Prime]
    {ds : List ℕ} {cl : Cls} (hok : clsOK q (Indexed.size H) (Indexed.addIdx H) ds cl = true) :
    ∃ ψ : Multiplicative H →* AlgebraicClosure (ZMod q),
      (∑ x : H, ψ (Multiplicative.ofAdd x) = 0) ∧
      (∀ b : H → ℤ, (∑ x, (b x : AlgebraicClosure (ZMod q)) * ψ (Multiplicative.ofAdd x)) = 0 →
        ∀ r ∈ rowsE q (Indexed.size H) ds cl, (q : ℤ) ∣ dotZ r (fun i => (yOf b).getD i 0)) ∧
      (∀ b : H → ℤ,
        (∑ x, (b (-x) : AlgebraicClosure (ZMod q)) * ψ (Multiplicative.ofAdd x)) = 0 →
        ∀ r ∈ rowsN q (Indexed.size H) ds cl, (q : ℤ) ∣ dotZ r (fun i => (yOf b).getD i 0)) ∧
      (selfOK q cl = true → ∀ b : H → ℤ,
        (∑ x, (b (-x) : AlgebraicClosure (ZMod q)) * ψ (Multiplicative.ofAdd x)) =
          (∑ x, (b x : AlgebraicClosure (ZMod q)) * ψ (Multiplicative.ofAdd x)) ^ q ^ cl.j) := by
  have : ExpChar (ACl q) q := ExpChar.prime hq.out
  have hq0 : 0 < q := hq.out.pos
  simp only [clsOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.any_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hf0, hm0⟩, hTm⟩, hadd⟩, ⟨g, hg, hgne⟩⟩, hbez⟩, hnd⟩ := hok
  set f := cl.fl.length
  set m := cl.m
  set e := expo ds cl.cs
  set T := tabOf q cl
  obtain ⟨ζ, hζf⟩ := exists_root_fl (K := ACl q) hf0
  have hone : (oneP f).length = f := by simp [oneP]; omega
  have hspec := powList_spec q ζ hq0 hf0 hζf m (oneP f) hone
  have hT : ∀ j ≤ m, (T.getD j []).length = f ∧ pEval ζ (T.getD j []) = ζ ^ j := by
    intro j hj
    obtain ⟨h1, h2⟩ := hspec j hj
    refine ⟨h1, ?_⟩
    rw [show T = powList q cl.fl m (oneP f) from rfl, h2, pEval_oneP, mul_one]
  have hζm : ζ ^ m = 1 := by
    rw [← (hT m le_rfl).2, hTm, pEval_oneP]
  have hord : orderOf ζ = m := by
    refine orderOf_eq_of_pow_and_pow_div_prime hm0 hζm fun p hp hpm => ?_
    have hpd : p ∈ divsOf m := by
      simp only [divsOf, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq]
      exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hm0 hpm), hp.two_le, Nat.mod_eq_zero_of_dvd hpm⟩
    obtain ⟨pw, -, -, hpw2⟩ := hbez p hpd
    have hd : m / p ≤ m := Nat.div_le_self _ _
    have hne : T.getD (m / p) [] ≠ [] := by
      intro h0
      have := (hT (m / p) hd).1
      rw [h0] at this
      simp at this
      omega
    have := congrArg (pEval ζ) hpw2
    rw [pEval_mulModP q ζ hq0 hf0 hζf _ _ (by rw [length_subOne]; exact (hT _ hd).1),
      pEval_subOne q ζ hq0 _ hne, (hT _ hd).2, pEval_oneP] at this
    intro h1
    rw [h1, sub_self, mul_zero] at this
    exact zero_ne_one this
  have he := addOK_spec hadd
  let ψ := expChar ζ m hm0 hζm e he
  have hψ : ∀ x : H, ψ (Multiplicative.ofAdd x) = ζ ^ e (Indexed.equiv x) := fun _ => rfl
  -- the character is nontrivial
  have hsum : ∑ x : H, ψ (Multiplicative.ofAdd x) = 0 := by
    set g0 : H := Indexed.equiv.symm ⟨g, hg⟩
    have hg0 : ψ (Multiplicative.ofAdd g0) ≠ 1 := by
      rw [hψ, show (Indexed.equiv g0 : ℕ) = g by simp [g0], ← pow_mod_eq hζm]
      exact pow_ne_one_of_lt_orderOf hgne (by rw [hord]; exact Nat.mod_lt _ hm0)
    have hshift : ∑ x : H, ψ (Multiplicative.ofAdd x) =
        ψ (Multiplicative.ofAdd g0) * ∑ x : H, ψ (Multiplicative.ofAdd x) := by
      rw [Finset.mul_sum]
      refine (Fintype.sum_equiv (Equiv.addLeft g0) _ _ fun x => ?_).symm
      simp only [Equiv.coe_addLeft, ofAdd_add, map_mul]
    have : (ψ (Multiplicative.ofAdd g0) - 1) * ∑ x : H, ψ (Multiplicative.ofAdd x) = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hg0)
  -- the rows of an exponent function
  have hrows : ∀ (E : ℕ → ℕ) (b : H → ℤ),
      ∑ i ∈ range (Indexed.size H), ((yOf b).getD i 0 : ACl q) * ζ ^ E i = 0 →
      ∀ r ∈ rowsOf q (Indexed.size H) cl E, (q : ℤ) ∣ dotZ r (fun i => (yOf b).getD i 0) := by
    intro E b h0 r hr
    obtain ⟨t, ht, hdot⟩ := dotZ_rowsOf hr b
    rw [hdot]
    set C : ℕ → ℤ := fun t => ∑ i ∈ range (Indexed.size H),
      (((T.getD (E i % m) []).getD t 0 : ℕ) : ℤ) * (yOf b).getD i 0
    refine dvd_of_frobenius hord hm0 hnd C ?_ t ht
    rw [← h0]
    simp only [C]
    push_cast
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have hEi : E i % m ≤ m := (Nat.mod_lt _ hm0).le
    rw [← pow_mod_eq hζm (E i), ← (hT _ hEi).2]
    have hlen := (hT _ hEi).1
    generalize T.getD (E i % m) [] = P at hlen
    have hP : pEval ζ P = ∑ t ∈ range f, (P.getD t 0 : ACl q) * ζ ^ t := by
      rw [← hlen]
      clear hlen
      induction P with
      | nil => simp [pEval]
      | cons a P ih =>
        rw [pEval, ih, List.length_cons, sum_range_succ', mul_sum]
        simp only [List.getD_cons_succ, List.getD_cons_zero, pow_succ, pow_zero, mul_one]
        rw [add_comm]
        congr 1
        exact sum_congr rfl fun t _ => by ring
    rw [hP, mul_sum]
    exact sum_congr rfl fun t _ => by ring
  -- characters on the numbering
  have hnum : ∀ b : H → ℤ, ∑ x, (b x : ACl q) * ψ (Multiplicative.ofAdd x) =
      ∑ i ∈ range (Indexed.size H), ((yOf b).getD i 0 : ACl q) * ζ ^ e i := by
    intro b
    have := sum_numbering (H := H) (fun i => ((yOf b).getD i 0 : ACl q) * ζ ^ e i)
    rw [← this]
    refine sum_congr rfl fun x _ => ?_
    rw [hψ, getD_yOf b (Indexed.equiv x).isLt]
    simp
  have hneg : ∀ x : H, ζ ^ e (Indexed.equiv (-x)) = ζ ^ (m - e (Indexed.equiv x) % m) := by
    intro x
    refine pow_eq_pow_sub_mod hζm hm0 ?_
    have h1 := he (-x) x
    rw [neg_add_cancel] at h1
    have h0 := he 0 0
    rw [add_zero] at h0
    rw [← pow_add, ← pow_mod_eq hζm, ← h1, mod_self_add hm0 h0, pow_zero]
  have hnumN : ∀ b : H → ℤ, ∑ x, (b (-x) : ACl q) * ψ (Multiplicative.ofAdd x) =
      ∑ i ∈ range (Indexed.size H), ((yOf b).getD i 0 : ACl q) * ζ ^ (m - e i % m) := by
    intro b
    have e1 : ∑ x, (b (-x) : ACl q) * ψ (Multiplicative.ofAdd x) =
        ∑ x, (b x : ACl q) * ψ (Multiplicative.ofAdd (-x)) :=
      Fintype.sum_equiv (Equiv.neg H) _ _ fun x => by simp
    rw [e1]
    have := sum_numbering (H := H) (fun i => ((yOf b).getD i 0 : ACl q) * ζ ^ (m - e i % m))
    rw [← this]
    refine sum_congr rfl fun x _ => ?_
    rw [hψ, hneg, getD_yOf b (Indexed.equiv x).isLt]
    simp
  refine ⟨ψ, hsum, fun b h0 => hrows e b (by rw [← hnum]; exact h0),
    fun b h0 => hrows _ b (by rw [← hnumN]; exact h0), fun hself b => ?_⟩
  -- self-inverse: `ψ(b^(−1)) = ψ(b)^{q^j}`
  simp only [selfOK, beq_iff_eq] at hself
  change (q ^ cl.j + 1) % m = 0 at hself
  rw [hnumN, hnum, sum_pow_char_pow]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_pow, ← pow_mul]
  congr 1
  · rw [← iterateFrobenius_def (R := ACl q) q cl.j, map_intCast]
  · symm
    refine pow_eq_pow_sub_mod hζm hm0 ?_
    rw [← pow_add, show e i * q ^ cl.j + e i = (q ^ cl.j + 1) * e i by ring, pow_mul,
      ← pow_mod_eq hζm (q ^ cl.j + 1), hself, pow_zero, one_pow]


/-! ### The branch lattice -/

/-- `r − r_col p`, entries mod `q`. -/
def elim (q col : ℕ) (p r : List ℤ) : List ℤ :=
  (addZ r (smulZ (-(r.getD col 0)) p)).map (· % (q : ℤ))

/-- `r` times the inverse of its entry at `col` (Fermat), entries mod `q`. -/
def normRow (q col : ℕ) (r : List ℤ) : List ℤ :=
  (smulZ ((((r.getD col 0) % q).toNat ^ (q - 2) % q : ℕ) : ℤ) r).map (· % (q : ℤ))

/-- The first row with a nonzero entry at `col` mod `q`, and the others. -/
def pick (q col : ℕ) : List (List ℤ) → Option (List ℤ × List (List ℤ))
  | [] => none
  | r :: rs => if r.getD col 0 % (q : ℤ) ≠ 0 then some (r, rs)
      else (pick q col rs).map fun pr => (pr.1, r :: pr.2)

/-- One column of the elimination: `(pivot rows, rows left)`. -/
def rrefStep (q : ℕ) (st : List (ℕ × List ℤ) × List (List ℤ)) (col : ℕ) :
    List (ℕ × List ℤ) × List (List ℤ) :=
  match pick q col st.2 with
  | none => st
  | some (r, rest) =>
    let p := normRow q col r
    (st.1.map (fun pr => (pr.1, elim q col p pr.2)) ++ [(col, p)], rest.map (elim q col p))

/-- The echelon form mod `q`: pivot columns with their rows. -/
def rref (q h : ℕ) (rows : List (List ℤ)) : List (ℕ × List ℤ) :=
  ((List.range h).foldl (rrefStep q) ([], rows)).1

theorem dvd_elim {q col : ℕ} {p r : List ℤ} {b : ℕ → ℤ} (hp : (q : ℤ) ∣ dotZ p b)
    (hr : (q : ℤ) ∣ dotZ r b) : (q : ℤ) ∣ dotZ (elim q col p r) b := by
  have h1 := dotZ_map_sub_dvd (m := (q : ℤ)) (g := (· % (q : ℤ)))
    (fun a => ⟨-(a / q), by rw [Int.emod_def]; ring⟩) (addZ r (smulZ (-(r.getD col 0)) p)) b
  rw [dotZ_addZ, dotZ_smulZ] at h1
  have h2 := dvd_add h1 (dvd_add hr (dvd_mul_of_dvd_right hp (-(r.getD col 0))))
  simp only [elim]
  simpa using h2

theorem dvd_scale {q : ℕ} {r : List ℤ} {b : ℕ → ℤ} (w : ℤ) (hr : (q : ℤ) ∣ dotZ r b) :
    (q : ℤ) ∣ dotZ ((smulZ w r).map (· % (q : ℤ))) b := by
  have h1 := dotZ_map_sub_dvd (m := (q : ℤ)) (g := (· % (q : ℤ)))
    (fun a => ⟨-(a / q), by rw [Int.emod_def]; ring⟩) (smulZ w r) b
  rw [dotZ_smulZ] at h1
  have h2 := dvd_add h1 (dvd_mul_of_dvd_right hr w)
  simpa using h2

theorem dvd_normRow {q col : ℕ} {r : List ℤ} {b : ℕ → ℤ} (hr : (q : ℤ) ∣ dotZ r b) :
    (q : ℤ) ∣ dotZ (normRow q col r) b := by
  unfold normRow
  exact dvd_scale _ hr

theorem pick_spec {q col : ℕ} : ∀ {rs : List (List ℤ)} {r : List ℤ} {rest : List (List ℤ)},
    pick q col rs = some (r, rest) → r ∈ rs ∧ ∀ x ∈ rest, x ∈ rs
  | [], _, _, h => by simp [pick] at h
  | r0 :: rs, r, rest, h => by
    simp only [pick] at h
    split_ifs at h with hc
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨List.mem_cons_self, fun x hx => List.mem_cons_of_mem _ hx⟩
    · cases hp : pick q col rs with
      | none => rw [hp] at h; simp at h
      | some pr =>
        rw [hp] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2⟩ := pick_spec hp
        refine ⟨List.mem_cons_of_mem _ h1, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h2 x hx)

/-- Every row of the echelon form is a consequence of the rows. -/
theorem rref_sound {q h : ℕ} {rows : List (List ℤ)} {b : ℕ → ℤ}
    (hb : ∀ r ∈ rows, (q : ℤ) ∣ dotZ r b) : ∀ pr ∈ rref q h rows, (q : ℤ) ∣ dotZ pr.2 b := by
  have hstep : ∀ (st : List (ℕ × List ℤ) × List (List ℤ)) (col : ℕ),
      ((∀ pr ∈ st.1, (q : ℤ) ∣ dotZ pr.2 b) ∧ ∀ r ∈ st.2, (q : ℤ) ∣ dotZ r b) →
      ((∀ pr ∈ (rrefStep q st col).1, (q : ℤ) ∣ dotZ pr.2 b) ∧
        ∀ r ∈ (rrefStep q st col).2, (q : ℤ) ∣ dotZ r b) := by
    intro st col hg
    cases hp : pick q col st.2 with
    | none =>
      simp only [rrefStep, hp]
      exact hg
    | some pr =>
      obtain ⟨r, rest⟩ := pr
      obtain ⟨hr, hrest⟩ := pick_spec hp
      have hpiv := dvd_normRow (col := col) (hg.2 r hr)
      simp only [rrefStep, hp]
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          exact dvd_elim hpiv (hg.1 y hy)
        · rw [List.mem_singleton] at hx
          subst hx
          exact hpiv
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact dvd_elim hpiv (hg.2 y (hrest y hy))
  have hfold : ∀ (cols : List ℕ) (st : List (ℕ × List ℤ) × List (List ℤ)),
      ((∀ pr ∈ st.1, (q : ℤ) ∣ dotZ pr.2 b) ∧ ∀ r ∈ st.2, (q : ℤ) ∣ dotZ r b) →
      ((∀ pr ∈ (cols.foldl (rrefStep q) st).1, (q : ℤ) ∣ dotZ pr.2 b) ∧
        ∀ r ∈ (cols.foldl (rrefStep q) st).2, (q : ℤ) ∣ dotZ r b) := by
    intro cols
    induction cols with
    | nil => intro st hg; exact hg
    | cons col cols ih => intro st hg; exact ih _ (hstep st col hg)
  exact (hfold (List.range h) ([], rows) ⟨by simp, hb⟩).1

/-- Pivots distinct and below `h`, rows of length `h`, `1` at their pivot and `0` at the others. -/
def echelonOK (h : ℕ) (E : List (ℕ × List ℤ)) : Bool :=
  decide (E.map (·.1)).Nodup &&
  E.all fun pr => decide (pr.1 < h) && pr.2.length == h && pr.2.getD pr.1 0 == 1 &&
    E.all fun pr' => pr'.1 == pr.1 || pr.2.getD pr'.1 0 == 0

/-- The row with pivot `k`. -/
def rowAt (E : List (ℕ × List ℤ)) (k : ℕ) : Option (List ℤ) := (E.find? (·.1 == k)).map (·.2)

/-- The generators of `{y : E y ≡ 0 (mod q)}`: `q e_i` at a pivot `i`, `e_i − Σ_p E_p[i] e_p`
at a free `i`. -/
def gammaRow (q h : ℕ) (E : List (ℕ × List ℤ)) (i : ℕ) : List ℤ :=
  (List.range h).map fun k =>
    if (rowAt E i).isSome then (if k = i then (q : ℤ) else 0)
    else if k = i then 1
    else if (rowAt E k).isSome then -(((rowAt E k).getD []).getD i 0) else 0

theorem rowAt_some {E : List (ℕ × List ℤ)} {k : ℕ} {r : List ℤ} (h : rowAt E k = some r) :
    (k, r) ∈ E := by
  simp only [rowAt, Option.map_eq_some_iff] at h
  obtain ⟨pr, hpr, rfl⟩ := h
  have hmem := List.mem_of_find?_eq_some hpr
  have hk := List.find?_some hpr
  simp only [beq_iff_eq] at hk
  rw [← hk]
  exact hmem

/-- Every `b` whose pivot rows vanish mod `q` is an integer combination of the generators. -/
theorem gamma_param {q h : ℕ} {E : List (ℕ × List ℤ)} (hE : echelonOK h E = true)
    {b : ℕ → ℤ} (hb : ∀ pr ∈ E, (q : ℤ) ∣ dotZ pr.2 b) :
    ∃ z : ℕ → ℤ, ∀ k < h, b k = ∑ i ∈ range h, z i * (gammaRow q h E i).getD k 0 := by
  simp only [echelonOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    Bool.or_eq_true] at hE
  obtain ⟨-, hrows⟩ := hE
  refine ⟨fun i => if (rowAt E i).isSome then dotZ ((rowAt E i).getD []) b / q else b i,
    fun k hk => ?_⟩
  have hΓ : ∀ i, (gammaRow q h E i).getD k 0 =
      if (rowAt E i).isSome then (if k = i then (q : ℤ) else 0)
      else if k = i then 1
      else if (rowAt E k).isSome then -(((rowAt E k).getD []).getD i 0) else 0 := by
    intro i
    rw [gammaRow, getD_map_range _ _ hk]
  simp only [hΓ]
  cases hkr : rowAt E k with
  | none =>
    rw [sum_eq_single k]
    · simp [hkr]
    · intro i _ hik
      by_cases hpi : (rowAt E i).isSome = true
      · simp [hpi, Ne.symm hik]
      · simp [hpi, Ne.symm hik]
    · intro hk'
      exact absurd (mem_range.2 hk) hk'
  | some r =>
    have hm := rowAt_some hkr
    obtain ⟨⟨⟨-, hlen⟩, hone⟩, hzero⟩ := hrows _ hm
    have hdvd := hb _ hm
    simp only at hlen hone hzero hdvd
    -- `Σᵢ rᵢ bᵢ = b_k + Σ_{i free} rᵢ bᵢ`
    have hsplit : ∀ i ∈ range h, r.getD i 0 * b i =
        (if k = i then b i else 0) + (if (rowAt E i).isSome then 0 else r.getD i 0 * b i) := by
      intro i _
      by_cases hik : k = i
      · subst hik
        rw [hkr, hone]
        simp
      · by_cases hpi : (rowAt E i).isSome = true
        · obtain ⟨ri, hri⟩ := Option.isSome_iff_exists.1 hpi
          have h0 := (hzero (i, ri) (rowAt_some hri)).resolve_left fun h => hik h.symm
          simp only at h0
          simp only [ite_eq_right hik, ite_eq_left hpi, h0, zero_mul, add_zero]
        · simp only [ite_eq_right hik, ite_eq_right hpi, zero_add]
    have hdot : dotZ r b = b k + ∑ i ∈ range h,
        (if (rowAt E i).isSome then 0 else r.getD i 0 * b i) := by
      rw [dotZ_eq_sum, hlen, sum_congr rfl hsplit, sum_add_distrib, sum_ite_eq,
        ite_eq_left (mem_range.2 hk)]
    rw [show b k = ∑ i ∈ range h, ((if k = i then dotZ r b else 0) -
        (if (rowAt E i).isSome then 0 else r.getD i 0 * b i)) by
      rw [sum_sub_distrib, sum_ite_eq, ite_eq_left (mem_range.2 hk), hdot]
      ring]
    refine sum_congr rfl fun i _ => ?_
    by_cases hpi : (rowAt E i).isSome = true
    · by_cases hki : k = i
      · subst hki
        rw [hkr]
        simp only [↓reduceIte, Option.isSome_some, Option.getD_some, sub_zero]
        exact (Int.ediv_mul_cancel hdvd).symm
      · simp only [ite_eq_left hpi, ite_eq_right hki, mul_zero, sub_zero]
    · have hki : k ≠ i := by
        rintro rfl
        rw [hkr] at hpi
        exact hpi rfl
      simp only [ite_eq_right hpi, ite_eq_right hki, ite_eq_left Option.isSome_some,
        Option.getD_some]
      ring

/-- One branch: the echelon form, `Γ = C B` and the search over `B`. -/
def branchOK (q h K : ℕ) (W s S : ℤ) (fails : List ℤ → Bool) (rows B C : List (List ℤ)) :
    Bool :=
  let E := rref q h rows
  echelonOK h E && C.length == h &&
    (List.range h).all (fun i => (C.getD i []).length == B.length &&
      gammaRow q h E i == Fincke.comb (C.getD i []) B) &&
    Fincke.fpOK K W s S h B fails

/-- `branchOK` without its search, for a search split over declarations. -/
def branchPre (q h : ℕ) (rows B C : List (List ℤ)) : Bool :=
  let E := rref q h rows
  echelonOK h E && C.length == h &&
    (List.range h).all (fun i => (C.getD i []).length == B.length &&
      gammaRow q h E i == Fincke.comb (C.getD i []) B)

theorem branchOK_of_parts {q h K : ℕ} {W s S : ℤ} {fails : List ℤ → Bool}
    {rows B C : List (List ℤ)} (h1 : branchPre q h rows B C = true)
    (h2 : Fincke.fpOK K W s S h B fails = true) : branchOK q h K W s S fails rows B C = true := by
  simp only [branchPre, Bool.and_eq_true] at h1
  simp only [branchOK, Bool.and_eq_true]
  exact ⟨h1, h2⟩

/-- The vector conditions a leaf tests: `h` entries in `[−c, c]` and C3's demands. -/
def vecOK (h : ℕ) (add : ℕ → ℕ → ℕ) (c S t k s : ℤ) (y : List ℤ) : Bool :=
  y.length == h && y.all (fun a => decide (|a| ≤ c)) &&
    SignedDifferenceSets.leafOK h add S t k s y y.sum (sqSum y) (absSum y)

/-- No vector meeting the demands satisfies the rows mod `q`. -/
def BConcl (q h : ℕ) (add : ℕ → ℕ → ℕ) (c S t k s : ℤ) (rows : List (List ℤ)) : Prop :=
  ∀ y : List ℤ, vecOK h add c S t k s y = true →
    (∀ r ∈ rows, (q : ℤ) ∣ dotZ r (fun i => y.getD i 0)) → False

theorem bconcl_of_branchOK {q h K : ℕ} {add : ℕ → ℕ → ℕ} {c S t k s W : ℤ}
    {rows B C : List (List ℤ)}
    (hok : branchOK q h K W s S (fun y => !vecOK h add c S t k s y) rows B C = true) :
    BConcl q h add c S t k s rows := by
  intro y hy hrows
  simp only [branchOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨hE, -⟩, hC⟩, hfp⟩ := hok
  have hy' := hy
  simp only [vecOK, SignedDifferenceSets.leafOK, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hy'
  obtain ⟨⟨hylen, -⟩, ⟨⟨⟨⟨hys, hysq⟩, -⟩, -⟩, -⟩⟩ := hy'
  obtain ⟨z, hz⟩ := gamma_param hE (rref_sound hrows)
  have hfp' := hfp
  simp only [Fincke.fpOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hfp'
  have hBpos : 0 < B.length := hfp'.1.1.1.2
  have hBlen : ∀ r ∈ B, r.length = h := hfp'.1.1.1.1
  let x : ℕ → ℤ := fun l => ∑ i ∈ range h, z i * (C.getD i []).getD l 0
  have hyx : ∀ k < h, y.getD k 0 = ∑ l ∈ range B.length, x l * (B.getD l []).getD k 0 := by
    intro k hk
    rw [hz k hk]
    have e1 : ∀ i ∈ range h, z i * (gammaRow q h (rref q h rows) i).getD k 0 =
        ∑ l ∈ range B.length, z i * (C.getD i []).getD l 0 * (B.getD l []).getD k 0 := by
      intro i hi
      rw [(hC i (mem_range.1 hi)).2, Fincke.getD_comb, (hC i (mem_range.1 hi)).1, min_self,
        mul_sum]
      exact sum_congr rfl fun l _ => by ring
    rw [sum_congr rfl e1, sum_comm]
    refine sum_congr rfl fun l _ => ?_
    simp only [x, sum_mul]
  have hQ : (∑ k ∈ range h, (∑ i ∈ range B.length, x i * (B.getD i []).getD k 0) ^ 2) +
      W * W * (∑ k ∈ range h, ∑ i ∈ range B.length, x i * (B.getD i []).getD k 0 - s) ^ 2 =
        S := by
    have e1 : ∑ k ∈ range h, (∑ i ∈ range B.length, x i * (B.getD i []).getD k 0) ^ 2 =
        ∑ k ∈ range h, y.getD k 0 ^ 2 :=
      sum_congr rfl fun k hk => by rw [hyx k (mem_range.1 hk)]
    have e2 : ∑ k ∈ range h, ∑ i ∈ range B.length, x i * (B.getD i []).getD k 0 =
        ∑ k ∈ range h, y.getD k 0 :=
      sum_congr rfl fun k hk => by rw [hyx k (mem_range.1 hk)]
    have e3 : ∑ k ∈ range h, y.getD k 0 = s := by
      rw [← hys, Fincke.sum_eq_range, hylen]
    have e4 : ∑ k ∈ range h, y.getD k 0 ^ 2 = S := by
      rw [← hysq, sqSum, Fincke.sum_eq_range, List.length_map, hylen]
      refine sum_congr rfl fun k hk => ?_
      have hk' : k < y.length := by rw [hylen]; exact mem_range.1 hk
      rw [List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ (by simpa using hk'),
        List.getElem_map, sq]
    rw [e1, e2, e3, e4, sub_self]
    ring
  have hfails := Fincke.fpOK_sound hfp x hQ
  have hcomb : Fincke.comb (Fincke.sfx x B.length 0) B = y := by
    refine List.ext_getElem ?_ fun k h1 h2 => ?_
    · have h0 : 0 < min (Fincke.sfx x B.length 0).length B.length := by
        rw [Fincke.length_sfx, Nat.sub_zero, min_self]
        exact hBpos
      rw [Fincke.length_comb _ _ hBlen h0, hylen]
    · rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, Fincke.getD_comb,
        Fincke.length_sfx, Nat.sub_zero, min_self]
      have hk : k < h := by rw [← hylen]; exact h2
      rw [hyx k hk]
      refine sum_congr rfl fun l hl => ?_
      rw [Fincke.getD_sfx x (by simpa using hl), zero_add]
  rw [hcomb, hy] at hfails
  exact absurd hfails (by decide)

/-- The tree of branches: each pair one side, `acc` the rows chosen so far. -/
def TConcl (q h : ℕ) (add : ℕ → ℕ → ℕ) (c S t k s : ℤ)
    (prs : List (List (List ℤ) × List (List ℤ))) (acc : List (List ℤ)) : Prop :=
  ∀ y : List ℤ, vecOK h add c S t k s y = true →
    (∀ r ∈ acc, (q : ℤ) ∣ dotZ r (fun i => y.getD i 0)) →
    (∀ p ∈ prs, (∀ r ∈ p.1, (q : ℤ) ∣ dotZ r (fun i => y.getD i 0)) ∨
      (∀ r ∈ p.2, (q : ℤ) ∣ dotZ r (fun i => y.getD i 0))) → False

theorem tconcl_nil {q h : ℕ} {add : ℕ → ℕ → ℕ} {c S t k s : ℤ} {acc : List (List ℤ)}
    (hb : BConcl q h add c S t k s acc) : TConcl q h add c S t k s [] acc :=
  fun y hy hacc _ => hb y hy hacc

theorem tconcl_cons {q h : ℕ} {add : ℕ → ℕ → ℕ} {c S t k s : ℤ}
    {A B : List (List ℤ)} {prs : List (List (List ℤ) × List (List ℤ))} {acc : List (List ℤ)}
    (h1 : TConcl q h add c S t k s prs (A ++ acc)) (h2 : TConcl q h add c S t k s prs (B ++ acc)) :
    TConcl q h add c S t k s ((A, B) :: prs) acc := by
  intro y hy hacc hprs
  rcases hprs (A, B) List.mem_cons_self with hA | hB
  · exact h1 y hy (fun r hr => (List.mem_append.1 hr).elim (hA r) (hacc r))
      fun p hp => hprs p (List.mem_cons_of_mem _ hp)
  · exact h2 y hy (fun r hr => (List.mem_append.1 hr).elim (hB r) (hacc r))
      fun p hp => hprs p (List.mem_cons_of_mem _ hp)

/-! ### The split on a quotient -/

section Main

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] [Indexed H]

omit [DecidableEq H] in
/-- A vector meeting the demands with sum `s` passes `vecOK`. -/
theorem vecOK_yOf {c k : ℕ} {lam s : ℤ} {b : H → ℤ} (hb : Demands c k lam b)
    (hs : ∑ x, b x = s) :
    vecOK (Indexed.size H) (Indexed.addIdx H) c (k + lam * ((c : ℤ) - 1)) (lam * c) k s (yOf b) =
      true := by
  set n := Indexed.size H
  set e : H ≃ Fin n := Indexed.equiv
  have hsum (f : ℤ → ℤ) : ((yOf b).map f).sum = ∑ x, f (b x) := by
    simp only [yOf]
    rw [List.map_ofFn, List.sum_ofFn]
    exact e.symm.sum_comp (fun x => f (b x))
  simp only [vecOK, SignedDifferenceSets.leafOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true]
  refine ⟨⟨length_yOf b, fun a ha => ?_⟩, ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    exact hb.bound _
  · rw [← hs]; simpa using hsum id
  · exact (hsum fun y => y * y).trans hb.sq
  · exact (hsum fun y => |y|).trans_le hb.abs
  · rw [show absSum (yOf b) = ∑ x, |b x| from hsum fun y => |y|]
    exact hb.parity
  · rw [shiftsOK, allTo_iff]
    intro g hg
    rcases Nat.eq_zero_or_pos g with rfl | hg0
    · simp
    set gH := e.symm ⟨g, hg⟩
    have hgH : (e gH : ℕ) = g := by simp [gH]
    have hgH0 : gH ≠ 0 := by
      intro h0
      have := hgH
      rw [h0, Indexed.equiv_zero] at this
      omega
    simp only [Bool.or_eq_true, beq_iff_eq]
    right
    rw [← hb.corr gH hgH0, sumTo_eq, ← sum_equiv (G := H)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← hgH, ← Indexed.equiv_add, getD_yOf b (e u).isLt, getD_yOf b (e (u + gH)).isLt]
    simp [e]

omit [DecidableEq H] in
/-- I25 on `H`: the classes check, every branch closes, so no vector meets the demands. -/
theorem no_vector_of_split {q : ℕ} [hq : Fact q.Prime] {c k : ℕ} {lam s : ℤ}
    (hqn : (q : ℤ) ∣ (k : ℤ) - lam) {ds : List ℕ} {c0 : Cls} {selfs pairs : List Cls}
    (hok : (c0 :: (selfs ++ pairs)).all
      (clsOK q (Indexed.size H) (Indexed.addIdx H) ds) = true)
    (hself : selfs.all (selfOK q) = true)
    (hT : TConcl q (Indexed.size H) (Indexed.addIdx H) c (k + lam * ((c : ℤ) - 1)) (lam * c) k s
      (pairs.map fun cl => (rowsE q (Indexed.size H) ds cl, rowsN q (Indexed.size H) ds cl))
      (rowsE q (Indexed.size H) ds c0 ++ selfs.flatMap (rowsE q (Indexed.size H) ds))) :
    ∀ b : H → ℤ, Demands c k lam b → ∑ x, b x = s → False := by
  intro b0 hb0 hs0
  simp only [List.all_eq_true, List.mem_cons, List.mem_append] at hok hself
  -- the first pair's side, by `b ↦ b ∘ neg`
  obtain ⟨ψ0, hψ0, hE0, -, -⟩ := cls_spec (H := H) (hok c0 (Or.inl rfl))
  have hc24 := hb0.charSum_mul_charSum_neg q hqn ψ0 hψ0
  obtain ⟨b, hb, hs, hb0'⟩ : ∃ b : H → ℤ, Demands c k lam b ∧ ∑ x, b x = s ∧
      (∑ x, (b x : ACl q) * ψ0 (Multiplicative.ofAdd x)) = 0 := by
    rcases mul_eq_zero.1 hc24 with h | h
    · exact ⟨b0, hb0, hs0, h⟩
    · refine ⟨fun x => b0 (-x), hb0.comp_neg, ?_, h⟩
      rw [← hs0]
      exact Fintype.sum_equiv (Equiv.neg H) _ _ fun _ => rfl
  refine hT (yOf b) (vecOK_yOf hb hs) (fun r hr => ?_) (fun p hp => ?_)
  · rcases List.mem_append.1 hr with hr | hr
    · exact hE0 b hb0' r hr
    · obtain ⟨cl, hcl, hr⟩ := List.mem_flatMap.1 hr
      obtain ⟨ψ, hψ, hE, -, hS⟩ := cls_spec (H := H) (hok cl (Or.inr (Or.inl hcl)))
      have h0 := hb.charSum_mul_charSum_neg q hqn ψ hψ
      rw [hS (hself cl hcl) b, ← pow_succ'] at h0
      exact hE b (pow_eq_zero_iff (by positivity) |>.1 h0) r hr
  · obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hp
    obtain ⟨ψ, hψ, hE, hN, -⟩ := cls_spec (H := H) (hok cl (Or.inr (Or.inr hcl)))
    rcases mul_eq_zero.1 (hb.charSum_mul_charSum_neg q hqn ψ hψ) with h | h
    · exact Or.inl (hE b h)
    · exact Or.inr (hN b h)

end Main

/-! ### Rows of the table -/

/-- `h` integers packed in base `B` with offset `o`, least significant first (certificate data). -/
def unpackRow (B o : ℕ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | h + 1, N => (((N % B : ℕ) : ℤ) - o) :: unpackRow B o h (N / B)

/-- Rows of `h` integers packed in base `B` with offset `o`. -/
def unpackRows (B o h : ℕ) (L : List ℕ) : List (List ℤ) := L.map (unpackRow B o h)


/-- The projection onto the second factor. -/
def projSnd (A B : Type*) [AddCommGroup A] [AddCommGroup B] : Proj (A × B) B :=
  ⟨AddMonoidHom.snd A B, Prod.snd_surjective⟩

/-- Two projections in a row. -/
def projComp {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (p : Proj A B) (p' : Proj B C) : Proj A C :=
  ⟨p'.hom.comp p.hom, p'.surj.comp p.surj⟩

/-- A row from its quotient: no vector on `H` meets the demands with sum `s`. -/
theorem not_hasSDS_of_quot {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H]
    [Fintype H] {k : ℕ} {lam : ℤ} (p : Proj G H) (c : ℕ) (s : ℤ)
    (hc : Fintype.card G = c * Fintype.card H)
    (hs : s * s = k + lam * ((Fintype.card G : ℤ) - 1))
    (hno : ∀ b : H → ℤ, Demands c k lam b → ∑ x, b x = s → False) : ¬ HasSDS G k lam := by
  classical
  rintro ⟨D, hD⟩
  have hfib := card_fibre_eq p.surj hc
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · have := (Fintype.card_pos : 0 < Fintype.card G)
      rw [hc, h0, zero_mul] at this
      omega
    · exact h0
  set a := contract p.hom D
  have hdem : Demands c k lam a :=
    { bound := fun h => by
        have := abs_contract_le p.hom D h
        rwa [hfib] at this
      sq := by rw [hD.contract_sq p.hom, hfib 0, Nat.cast_sub hc1, Nat.cast_one]
      corr := fun g hg => by rw [hD.contract_autocorr p.hom g hg, hfib]
      abs := hD.sum_abs_contract_le p.hom
      parity := hD.sum_abs_contract_parity p.hom }
  have hH1 : 1 ≤ Fintype.card H := Fintype.card_pos
  have hsq : (∑ h, a h) * (∑ h, a h) = s * s := by
    rw [sum_mul_sum_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    simp only [add_zero]
    rw [hdem.sq, Finset.sum_congr rfl fun g hg => hdem.corr g (Finset.ne_of_mem_erase hg),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hs, hc,
      nsmul_eq_mul, Nat.cast_sub hH1]
    push_cast
    ring
  rcases mul_self_eq_mul_self_iff.1 hsq with h1 | h1
  · exact hno a hdem h1
  · exact hno _ hdem.neg (by rw [Finset.sum_neg_distrib, h1, neg_neg])

end QuotSplit

end SignedDifferenceSets
