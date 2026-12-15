module

public import SignedDifferenceSets.ModQ
public import SignedDifferenceSets.MultiplierWitt
public import SignedDifferenceSets.OrbitSearch
public import SignedDifferenceSets.SelfConjugacyCheck

/-!
# I17's mod-`q` split with exact relations (C15x), checked by the kernel

Cyclic `G = ZMod v`, `gcd(v, n) = 1`: C9 makes a translate `E` of an SDS fixed by `x ↦ t x`.
`labs`, `exps`, `reps` give each `y < v` an orbit `c` with `y = t^e · rep_c` (`labelOK`), so `E`
is the vector `b c = E(rep_c)` on the orbits. For each pair, `f` (coefficients `fl` below the
leading `1`) has a root `ζ` in `AlgebraicClosure (ZMod q)`; `periodPass` computes the periods
`Σ_{labs y = c} X^y mod f`, which must be constants `ρ_c`, with `X^v ≡ 1` and `q ∣ Σ ρ_c`. C24
for `x ↦ ζ^x`: `q ∣ Σ_c ρ_c b_c` or, for `E(−x)`, `q ∣ Σ_c ρ_c b_{nidx c}` (`negRow`).
`treeOK` runs every choice of one row per pair; at a leaf (`leafOK`) each `C_k`, the centred
residue of `Σ_i Y_ki rowᵢ`, has `Σ_j |C_kj| < q`, so `C_k · b = 0` exactly, and
`X C ≡ e_j − e_{r−1} (mod P)`, `P ≥ 3`: `b` is constant. Then `|E| ∈ {0, v}`, not `k`
(`not_hasSDS_of_modQ`).
-/

@[expose] public section

namespace SignedDifferenceSets

namespace ModQSplit

/-! ### Polynomials mod `f`, coefficients mod `q` -/

section Poly

variable {K : Type*} [Field K]

/-- `Σᵢ aᵢ ζ^i` for the coefficients `a`, constant first. -/
def pEval (ζ : K) : List ℕ → K
  | [] => 0
  | a :: as => (a : K) + ζ * pEval ζ as

/-- Coefficientwise sum mod `q`, the shorter list padded with zeros. -/
def addP (q : ℕ) : List ℕ → List ℕ → List ℕ
  | [], b => b
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) % q :: addP q as bs

/-- `X · p` reduced by the monic `f = X^d + Σᵢ flᵢ X^i` (`d` the length of `fl` and of `p`),
coefficients mod `q`. -/
def mulX (q : ℕ) (fl p : List ℕ) : List ℕ :=
  List.zipWith (fun a c => (a + (q - p.getLastD 0 % q) * c) % q) (0 :: p.dropLast) fl

/-- The constant `1` with `d` coefficients. -/
def oneP (d : ℕ) : List ℕ := 1 :: List.replicate (d - 1) 0

variable (q : ℕ) [CharP K q] (ζ : K)

theorem cast_mod (a : ℕ) : (((a % q : ℕ)) : K) = a := (CharP.cast_eq_mod K q a).symm

theorem pEval_addP : ∀ a b : List ℕ, pEval ζ (addP q a b) = pEval ζ a + pEval ζ b
  | [], b => by simp [addP, pEval]
  | a :: as, [] => by simp [addP, pEval]
  | a :: as, b :: bs => by
    simp only [addP, pEval, cast_mod, pEval_addP as bs, Nat.cast_add]
    ring

theorem pEval_append_single (c : ℕ) : ∀ as : List ℕ,
    pEval ζ (as ++ [c]) = pEval ζ as + c * ζ ^ as.length
  | [] => by simp [pEval]
  | a :: as => by
    simp only [List.cons_append, pEval, pEval_append_single c as, List.length_cons, pow_succ]
    ring

theorem pEval_zipWith (m : ℕ) : ∀ l1 l2 : List ℕ, l1.length = l2.length →
    pEval ζ (List.zipWith (fun a c => (a + m * c) % q) l1 l2) =
      pEval ζ l1 + (m : K) * pEval ζ l2
  | [], [], _ => by simp [pEval]
  | a :: as, c :: cs, h => by
    simp only [List.zipWith_cons_cons, pEval, cast_mod, Nat.cast_add, Nat.cast_mul,
      pEval_zipWith m as cs (by simpa using h)]
    ring
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem length_mulX {fl p : List ℕ} (hp : p.length = fl.length) (h0 : 0 < fl.length) :
    (mulX q fl p).length = fl.length := by
  simp only [mulX, List.length_zipWith, List.length_cons, List.length_dropLast, hp]
  omega

theorem pEval_mulX {fl p : List ℕ} (hq : 0 < q) (hp : p.length = fl.length)
    (h0 : 0 < fl.length) (hf : ζ ^ fl.length + pEval ζ fl = 0) :
    pEval ζ (mulX q fl p) = ζ * pEval ζ p := by
  obtain ⟨l, c, rfl⟩ : ∃ l c, p = l ++ [c] := by
    rcases List.eq_nil_or_concat p with h | ⟨l, c, h⟩
    · subst h; simp at hp; omega
    · exact ⟨l, c, by rw [h, List.concat_eq_append]⟩
  have hl : l.length + 1 = fl.length := by simpa using hp
  have hm : (((q - c % q : ℕ)) : K) = -c := by
    rw [Nat.cast_sub (Nat.mod_lt c hq).le, CharP.cast_eq_zero, cast_mod, zero_sub]
  simp only [mulX, List.getLastD_concat, List.dropLast_concat]
  rw [pEval_zipWith q ζ _ (0 :: l) fl (by simp; omega), hm, pEval_append_single, pEval]
  have hfl : pEval ζ fl = -ζ ^ fl.length := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hf
  rw [hfl, ← hl, pow_succ]
  push_cast
  ring

theorem pEval_oneP {d : ℕ} : pEval ζ (oneP d) = 1 := by
  have h : ∀ n, pEval ζ (List.replicate n 0) = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, pEval, ih]
  simp [oneP, pEval, h]

theorem pEval_of_tail {p : List ℕ} (h : p.tail.all (· == 0) = true) :
    pEval ζ p = (p.headD 0 : K) := by
  have hz : ∀ l : List ℕ, l.all (· == 0) = true → pEval ζ l = 0 := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro hl
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hl
      simp [pEval, hl.1, ih hl.2]
  cases p with
  | nil => simp [pEval]
  | cons a l => simp [pEval, hz l h]

end Poly

/-! ### Periods -/

section Periods

/-- Adds `T` to entry `c` of `acc`. -/
def addAt (q : ℕ) (T : List ℕ) : ℕ → List (List ℕ) → List (List ℕ)
  | _, [] => []
  | 0, a :: as => addP q a T :: as
  | c + 1, a :: as => a :: addAt q T c as

/-- `T ↦ X · T` along `labs` (the orbit of `0, 1, …`), adding each `T` to its orbit's entry:
from `T = 1`, entry `c` ends as `Σ_{labs y = c} X^y` and `T` as `X^(length labs)`. -/
def periodPass (q : ℕ) (fl : List ℕ) : List ℕ → List ℕ → List (List ℕ) →
    List ℕ × List (List ℕ)
  | [], T, acc => (T, acc)
  | c :: labs, T, acc => periodPass q fl labs (mulX q fl T) (addAt q T c acc)

theorem length_addAt (q : ℕ) (T : List ℕ) : ∀ (c : ℕ) (acc : List (List ℕ)),
    (addAt q T c acc).length = acc.length
  | c, [] => by cases c <;> rfl
  | 0, _ :: _ => rfl
  | c + 1, _ :: as => by simp [addAt, length_addAt q T c as]

variable {K : Type*} [Field K] (q : ℕ) [CharP K q] (ζ : K)

theorem pEval_addAt (T : List ℕ) : ∀ (c' : ℕ) (acc : List (List ℕ)), c' < acc.length →
    ∀ c, pEval ζ ((addAt q T c' acc).getD c []) =
      pEval ζ (acc.getD c []) + if c = c' then pEval ζ T else 0
  | _, [], h, _ => by simp at h
  | 0, a :: as, _, c => by
    cases c with
    | zero => simp [addAt, pEval_addP]
    | succ c => simp [addAt]
  | c' + 1, a :: as, h, c => by
    cases c with
    | zero => simp [addAt]
    | succ c =>
      simp only [addAt, List.getD_cons_succ]
      rw [pEval_addAt T c' as (by simpa using h) c]
      simp

theorem periodPass_spec {fl : List ℕ} (hq : 0 < q) (h0 : 0 < fl.length)
    (hf : ζ ^ fl.length + pEval ζ fl = 0) : ∀ (labs T : List ℕ) (acc : List (List ℕ)),
    T.length = fl.length → (∀ c ∈ labs, c < acc.length) →
    pEval ζ (periodPass q fl labs T acc).1 = ζ ^ labs.length * pEval ζ T ∧
      ∀ c, pEval ζ ((periodPass q fl labs T acc).2.getD c []) = pEval ζ (acc.getD c []) +
        ∑ i ∈ Finset.range labs.length,
          if labs.getD i 0 = c then ζ ^ i * pEval ζ T else 0
  | [], T, acc, _, _ => by simp [periodPass]
  | c0 :: labs, T, acc, hT, hl => by
    have hc0 : c0 < acc.length := hl c0 List.mem_cons_self
    have ih := periodPass_spec hq h0 hf labs (mulX q fl T) (addAt q T c0 acc)
      (length_mulX q hT h0) (fun c hc => by
        rw [length_addAt]; exact hl c (List.mem_cons_of_mem _ hc))
    have hX := pEval_mulX q ζ hq hT h0 hf
    refine ⟨?_, fun c => ?_⟩
    · simp only [periodPass, ih.1, hX, List.length_cons, pow_succ]
      ring
    · simp only [periodPass, ih.2 c, pEval_addAt q ζ T c0 acc hc0 c, hX, List.length_cons,
        Finset.sum_range_succ', List.getD_cons_succ, List.getD_cons_zero, pow_zero, one_mul]
      have : ∀ i ∈ Finset.range labs.length,
          (if labs.getD i 0 = c then ζ ^ i * (ζ * pEval ζ T) else 0) =
            if labs.getD i 0 = c then ζ ^ (i + 1) * pEval ζ T else 0 := by
        intro i _
        split_ifs <;> ring
      rw [Finset.sum_congr rfl this]
      by_cases h : c = c0
      · subst h; simp; ring
      · simp [h, Ne.symm h]

end Periods

/-! ### Integer rows -/

section Rows

/-- `Σⱼ aⱼ b(j)`. -/
def dotZ : List ℤ → (ℕ → ℤ) → ℤ
  | [], _ => 0
  | a :: as, b => a * b 0 + dotZ as (fun j => b (j + 1))

/-- Coefficientwise sum, the shorter list padded with zeros. -/
def addZ : List ℤ → List ℤ → List ℤ
  | [], w => w
  | a :: as, [] => a :: as
  | a :: as, c :: cs => (a + c) :: addZ as cs

/-- `x · u`. -/
def smulZ (x : ℤ) (u : List ℤ) : List ℤ := u.map (x * ·)

/-- `Σₖ xₖ Cₖ`. -/
def combZ : List ℤ → List (List ℤ) → List ℤ
  | x :: xs, c :: cs => addZ (smulZ x c) (combZ xs cs)
  | _, _ => []

/-- `Σⱼ |uⱼ|`. -/
def l1Z (u : List ℤ) : ℕ := (u.map Int.natAbs).sum

theorem dotZ_addZ : ∀ (u w : List ℤ) (b : ℕ → ℤ), dotZ (addZ u w) b = dotZ u b + dotZ w b
  | [], w, b => by simp [addZ, dotZ]
  | a :: as, [], b => by simp [addZ, dotZ]
  | a :: as, c :: cs, b => by
    simp only [addZ, dotZ, dotZ_addZ as cs]
    ring

theorem dotZ_smulZ (x : ℤ) : ∀ (u : List ℤ) (b : ℕ → ℤ), dotZ (smulZ x u) b = x * dotZ u b
  | [], b => by simp [smulZ, dotZ]
  | a :: as, b => by
    have := dotZ_smulZ x as (fun j => b (j + 1))
    simp only [smulZ, List.map_cons, dotZ] at this ⊢
    rw [this]
    ring

theorem dvd_dotZ_combZ {m : ℤ} {b : ℕ → ℤ} : ∀ (xs : List ℤ) (C : List (List ℤ)),
    (∀ c ∈ C, m ∣ dotZ c b) → m ∣ dotZ (combZ xs C) b
  | x :: xs, c :: cs, h => by
    rw [combZ, dotZ_addZ, dotZ_smulZ]
    exact dvd_add (dvd_mul_of_dvd_right (h c List.mem_cons_self) x)
      (dvd_dotZ_combZ xs cs fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
  | [], _, _ => by simp [combZ, dotZ]
  | _ :: _, [], _ => by simp [combZ, dotZ]

/-- Entries all divisible by `m` give a dot product divisible by `m`. -/
theorem dvd_dotZ {m : ℤ} : ∀ (u : List ℤ) (b : ℕ → ℤ), (∀ z ∈ u, z % m = 0) →
    m ∣ dotZ u b
  | [], _, _ => by simp [dotZ]
  | a :: as, b, h => by
    exact dvd_add (dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero (h a List.mem_cons_self)) _)
      (dvd_dotZ as _ fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem dotZ_map_sub_dvd {m : ℤ} {g : ℤ → ℤ} (hg : ∀ a, m ∣ g a - a) :
    ∀ (u : List ℤ) (b : ℕ → ℤ), m ∣ dotZ (u.map g) b - dotZ u b
  | [], _ => by simp [dotZ]
  | a :: as, b => by
    have h := dotZ_map_sub_dvd hg as (fun j => b (j + 1))
    simp only [List.map_cons, dotZ]
    have : g a * b 0 + dotZ (as.map g) (fun j => b (j + 1)) - (a * b 0 + dotZ as fun j =>
        b (j + 1)) = (g a - a) * b 0 + (dotZ (as.map g) (fun j => b (j + 1)) -
          dotZ as fun j => b (j + 1)) := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left (hg a) _) h

theorem abs_dotZ_le : ∀ (u : List ℤ) (b : ℕ → ℤ), (∀ j, |b j| ≤ 1) →
    |dotZ u b| ≤ (l1Z u : ℤ)
  | [], _, _ => by simp [dotZ, l1Z]
  | a :: as, b, hb => by
    have ih := abs_dotZ_le as (fun j => b (j + 1)) fun j => hb (j + 1)
    simp only [dotZ, l1Z, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
    calc |a * b 0 + dotZ as fun j => b (j + 1)|
        ≤ |a * b 0| + |dotZ as fun j => b (j + 1)| := abs_add_le _ _
      _ ≤ (a.natAbs : ℤ) + ((as.map Int.natAbs).sum : ℕ) := by
        refine add_le_add ?_ ih
        rw [abs_mul, Int.natCast_natAbs]
        exact mul_le_of_le_one_right (abs_nonneg a) (hb 0)

theorem dotZ_eq_sum : ∀ (u : List ℤ) (b : ℕ → ℤ),
    dotZ u b = ∑ j ∈ Finset.range u.length, u.getD j 0 * b j
  | [], _ => by simp [dotZ]
  | a :: as, b => by
    rw [dotZ, dotZ_eq_sum as, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

/-- `e_j − e_{r−1}` on `r` coordinates. -/
def target (r j : ℕ) : List ℤ :=
  (List.range r).map fun i => if i = j then 1 else if i = r - 1 then -1 else 0

theorem dotZ_target {r j : ℕ} (hj : j < r - 1) (b : ℕ → ℤ) :
    dotZ (target r j) b = b j - b (r - 1) := by
  rw [dotZ_eq_sum, target, List.length_map, List.length_range]
  have hne : j ≠ r - 1 := by omega
  have : ∀ i ∈ Finset.range r, ((List.range r).map fun i =>
      if i = j then (1 : ℤ) else if i = r - 1 then -1 else 0).getD i 0 * b i =
      (if i = j then b j else 0) + (if i = r - 1 then -b (r - 1) else 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    by_cases h1 : i = j
    · subst h1; simp [hne]
    · by_cases h2 : i = r - 1
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp only [Finset.mem_range, show j < r by omega, show r - 1 < r by omega, ↓reduceIte]
  ring

end Rows

theorem getD_map_range {α : Type*} (f : ℕ → α) {r c : ℕ} (d : α) (hc : c < r) :
    ((List.range r).map f).getD c d = f c := by
  simp [List.getD_eq_getElem?_getD, hc]

/-! ### Leaves and branches -/

section Tree

/-- `a mod q` in `(−q/2, q/2]`. -/
def centerZ (q : ℕ) (a : ℤ) : ℤ :=
  if 2 * (a % (q : ℤ)) > q then a % (q : ℤ) - q else a % (q : ℤ)

theorem centerZ_sub_dvd (q : ℕ) (a : ℤ) : (q : ℤ) ∣ centerZ q a - a := by
  unfold centerZ
  split_ifs
  · rw [Int.emod_def]; exact ⟨-(a / q) - 1, by ring⟩
  · rw [Int.emod_def]; exact ⟨-(a / q), by ring⟩

/-- `Σᵢ dᵢ Bⁱ`. -/
def pk (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + B * pk B ds

/-- The `n` lowest base-`B` digits of `N`. -/
def unpk (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, N => N % B :: unpk B n (N / B)

/-- `Σᵢ yᵢ Nᵢ`. -/
def combP : List ℕ → List ℕ → ℕ
  | y :: ys, N :: Ns => y * N + combP ys Ns
  | _, _ => 0

/-- Coefficientwise sum, the shorter list padded with zeros. -/
def addN : List ℕ → List ℕ → List ℕ
  | [], w => w
  | a :: as, [] => a :: as
  | a :: as, c :: cs => (a + c) :: addN as cs

/-- `Σᵢ yᵢ rowᵢ` coefficientwise. -/
def combN : List ℕ → List (List ℕ) → List ℕ
  | y :: ys, row :: rows => addN (row.map (y * ·)) (combN ys rows)
  | _, _ => []

theorem pk_addN (B : ℕ) : ∀ u w : List ℕ, pk B (addN u w) = pk B u + pk B w
  | [], w => by simp [addN, pk]
  | a :: as, [] => by simp [addN, pk]
  | a :: as, c :: cs => by simp only [addN, pk, pk_addN B as cs]; ring

theorem pk_map_mul (B y : ℕ) : ∀ row : List ℕ, pk B (row.map (y * ·)) = y * pk B row
  | [] => by simp [pk]
  | a :: as => by simp only [List.map_cons, pk, pk_map_mul B y as]; ring

theorem combP_map_pk (B : ℕ) : ∀ (ys : List ℕ) (rows : List (List ℕ)),
    combP ys (rows.map (pk B)) = pk B (combN ys rows)
  | y :: ys, row :: rows => by
    simp only [List.map_cons, combP, combN, pk_addN, pk_map_mul, combP_map_pk B ys rows]
  | [], _ => by simp [combP, combN, pk]
  | _ :: _, [] => by simp [combP, combN, pk]

theorem length_unpk (B : ℕ) : ∀ n N, (unpk B n N).length = n
  | 0, _ => rfl
  | n + 1, N => by simp [unpk, length_unpk B n]

theorem unpk_zero (B : ℕ) : ∀ n, unpk B n 0 = List.replicate n 0
  | 0 => rfl
  | n + 1 => by simp [unpk, unpk_zero B n, List.replicate_succ]

theorem unpk_pk {B : ℕ} (hB : 0 < B) : ∀ (n : ℕ) (ds : List ℕ), ds.length ≤ n →
    (∀ d ∈ ds, d < B) → unpk B n (pk B ds) = ds ++ List.replicate (n - ds.length) 0
  | n, [], _, _ => by simp [pk, unpk_zero]
  | 0, _ :: _, h, _ => by simp at h
  | n + 1, d :: ds, h, hd => by
    have hd0 : d < B := hd d List.mem_cons_self
    have h1 : (d + B * pk B ds) % B = d := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0]
    have h2 : (d + B * pk B ds) / B = pk B ds := by
      rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hd0, zero_add]
    simp only [pk, unpk, h1, h2, List.cons_append, List.length_cons, Nat.add_sub_add_right]
    rw [unpk_pk hB n ds (by simpa using h) fun d' hd' => hd d' (List.mem_cons_of_mem _ hd')]

theorem dotZ_replicate_zero : ∀ (m : ℕ) (b : ℕ → ℤ),
    dotZ ((List.replicate m (0 : ℕ)).map (fun n : ℕ => (n : ℤ))) b = 0
  | 0, _ => rfl
  | m + 1, b => by
    simp only [List.replicate_succ, List.map_cons, dotZ, Nat.cast_zero, zero_mul, zero_add]
    exact dotZ_replicate_zero m _

theorem dotZ_append_zeros : ∀ (ds : List ℕ) (m : ℕ) (b : ℕ → ℤ),
    dotZ ((ds ++ List.replicate m 0).map (fun n : ℕ => (n : ℤ))) b =
      dotZ (ds.map (fun n : ℕ => (n : ℤ))) b
  | [], m, b => by
    simp only [List.nil_append, List.map_nil]
    rw [dotZ_replicate_zero]; rfl
  | d :: ds, m, b => by
    simp only [List.cons_append, List.map_cons, dotZ]
    rw [dotZ_append_zeros ds m]

theorem addN_cast : ∀ u w : List ℕ,
    (addN u w).map (fun n : ℕ => (n : ℤ)) = addZ (u.map (↑)) (w.map (↑))
  | [], w => by simp [addN, addZ]
  | a :: as, [] => by simp [addN, addZ]
  | a :: as, c :: cs => by simp [addN, addZ, addN_cast as cs]

theorem combN_cast : ∀ (ys : List ℕ) (rows : List (List ℕ)),
    (combN ys rows).map (fun n : ℕ => (n : ℤ)) =
      combZ (ys.map (↑)) (rows.map (·.map (↑)))
  | y :: ys, row :: rows => by
    simp only [combN, addN_cast, combN_cast ys rows, List.map_cons, combZ, smulZ, List.map_map]
    rfl
  | [], _ => by simp [combN, combZ]
  | _ :: _, [] => by simp [combN, combZ]

theorem le_of_mem_addN {m1 m2 : ℕ} : ∀ u w : List ℕ, (∀ e ∈ u, e ≤ m1) → (∀ e ∈ w, e ≤ m2) →
    ∀ e ∈ addN u w, e ≤ m1 + m2
  | [], w, _, hw, e, he => le_add_left (hw e he)
  | a :: as, [], hu, _, e, he => le_add_right (hu e (by simpa [addN] using he))
  | a :: as, c :: cs, hu, hw, e, he => by
    simp only [addN, List.mem_cons] at he
    rcases he with rfl | he
    · exact add_le_add (hu a List.mem_cons_self) (hw c List.mem_cons_self)
    · exact le_of_mem_addN as cs (fun e he => hu e (List.mem_cons_of_mem _ he))
        (fun e he => hw e (List.mem_cons_of_mem _ he)) e he

theorem le_of_mem_combN {a m : ℕ} : ∀ (ys : List ℕ) (rows : List (List ℕ)),
    (∀ y ∈ ys, y ≤ a) → (∀ row ∈ rows, ∀ e ∈ row, e ≤ m) →
      ∀ e ∈ combN ys rows, e ≤ rows.length * (a * m)
  | y :: ys, row :: rows, hy, hr, e, he => by
    have h := le_of_mem_addN (m1 := a * m) (m2 := rows.length * (a * m)) _ _ (fun e he => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
      exact Nat.mul_le_mul (hy y List.mem_cons_self) (hr row List.mem_cons_self x hx))
      (le_of_mem_combN ys rows (fun y hy' => hy y (List.mem_cons_of_mem _ hy'))
        (fun row hr' => hr row (List.mem_cons_of_mem _ hr'))) e he
    simp only [List.length_cons]; linarith
  | [], _, _, _, e, he => by simp [combN] at he
  | _ :: _, [], _, _, e, he => by simp [combN] at he

theorem length_addN : ∀ u w : List ℕ, (addN u w).length = max u.length w.length
  | [], w => by simp [addN]
  | a :: as, [] => by simp [addN]
  | a :: as, c :: cs => by simp [addN, length_addN as cs, Nat.succ_max_succ]

theorem length_combN_le {r : ℕ} : ∀ (ys : List ℕ) (rows : List (List ℕ)),
    (∀ row ∈ rows, row.length ≤ r) → (combN ys rows).length ≤ r
  | y :: ys, row :: rows, h => by
    rw [combN, length_addN, List.length_map]
    exact max_le (h row List.mem_cons_self)
      (length_combN_le ys rows fun row' hr => h row' (List.mem_cons_of_mem _ hr))
  | [], _, _ => by simp [combN]
  | _ :: _, [], _ => by simp [combN]

/-- The centred residues of `Σᵢ yᵢ rowᵢ`, the rows packed in base `B`. -/
def relP (q r B : ℕ) (accP : List ℕ) (y : List ℕ) : List ℤ :=
  (unpk B r (combP y accP)).map fun s : ℕ => centerZ q (s : ℤ)

/-- `−(e_j − e_{r−1}) mod P` at `i`. -/
def tcl (r P j : ℕ) : List ℕ :=
  (List.range r).map fun i => if i = j then P - 1 else if i = r - 1 then 1 else 0

/-- A leaf on the rows `acc`: each `C_k = relP … Y_k` has `Σⱼ |C_kj| < q`, so `C_k · b = 0`;
for `j < r − 1`, `Σₖ X_jk C_k ≡ e_j − e_{r−1} (mod P)`, `P ≥ 3`; base `B` leaves no carries. -/
def leafOK (q r P B : ℕ) (acc Ys Xs : List (List ℕ)) : Bool :=
  let Cs := Ys.map (relP q r B (acc.map (pk B)))
  let Ms := Cs.map fun c => pk B (c.map fun z => (z % (P : ℤ)).toNat)
  decide (acc.length * (q * q) < B) && acc.all (fun row => decide (row.length ≤ r) &&
    row.all (· < q)) && Ys.all (·.all (· < q)) && Cs.all (fun c => decide (l1Z c < q)) &&
    decide (3 ≤ P) && decide (Ys.length * (P * P) < B) && Xs.length == r - 1 &&
    Xs.all (·.all (· < P)) &&
    ((List.range (r - 1)).zip Xs).all fun jx =>
      (addN (unpk B r (combP jx.2 Ms)) (tcl r P jx.1)).all fun z => z % P == 0

theorem dotZ_tcl {r P j : ℕ} (hj : j < r - 1) (b : ℕ → ℤ) :
    dotZ ((tcl r P j).map (↑)) b = ((P - 1 : ℕ) : ℤ) * b j + b (r - 1) := by
  rw [dotZ_eq_sum, List.length_map, tcl, List.length_map, List.length_range]
  have hne : j ≠ r - 1 := by omega
  have : ∀ i ∈ Finset.range r, (((List.range r).map fun i =>
      if i = j then P - 1 else if i = r - 1 then 1 else 0).map (fun n : ℕ => (n : ℤ))).getD i 0
        * b i = (if i = j then ((P - 1 : ℕ) : ℤ) * b j else 0) +
          (if i = r - 1 then b (r - 1) else 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [List.map_map, getD_map_range _ _ hi]
    by_cases h1 : i = j
    · subst h1; simp [hne]
    · by_cases h2 : i = r - 1
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp only [Finset.mem_range, show j < r by omega, show r - 1 < r by omega, ↓reduceIte]

theorem leafOK_sound {q r P B : ℕ} {acc Ys Xs : List (List ℕ)}
    (h : leafOK q r P B acc Ys Xs = true) {b : ℕ → ℤ} (hb : ∀ j, |b j| ≤ 1)
    (hrows : ∀ row ∈ acc, (q : ℤ) ∣ dotZ (row.map (↑)) b) :
    ∀ j < r - 1, b j = b (r - 1) := by
  simp only [leafOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hB, hacc⟩, hY⟩, hl1⟩, hP⟩, hBP⟩, hXlen⟩, hXP⟩, hX⟩ := h
  have hB0 : 0 < B := by omega
  -- each relation is exact
  have hrel : ∀ y ∈ Ys, (unpk B r (combP y (acc.map (pk B)))) =
      combN y acc ++ List.replicate (r - (combN y acc).length) 0 := by
    intro y hy
    rw [combP_map_pk]
    refine unpk_pk hB0 r _ (length_combN_le y acc fun row hr => (hacc row hr).1) fun d hd => ?_
    have := le_of_mem_combN (a := q - 1) (m := q - 1) y acc
      (fun y' hy' => Nat.le_sub_one_of_lt (hY y hy y' hy'))
      (fun row hr e he => Nat.le_sub_one_of_lt ((hacc row hr).2 e he)) d hd
    calc d ≤ acc.length * ((q - 1) * (q - 1)) := this
      _ ≤ acc.length * (q * q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
      _ < B := hB
  have hC : ∀ c ∈ Ys.map (relP q r B (acc.map (pk B))), dotZ c b = 0 := by
    intro c hc
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc
    have e1 : relP q r B (acc.map (pk B)) y = ((combN y acc ++
        List.replicate (r - (combN y acc).length) 0).map (fun n : ℕ => (n : ℤ))).map
          (centerZ q) := by
      rw [relP, hrel y hy, List.map_map]; rfl
    have h1 := dotZ_map_sub_dvd (centerZ_sub_dvd q) ((combN y acc ++
        List.replicate (r - (combN y acc).length) 0).map (fun n : ℕ => (n : ℤ))) b
    rw [← e1, dotZ_append_zeros, combN_cast] at h1
    have h2 : (q : ℤ) ∣ dotZ (combZ (y.map (↑)) (acc.map (·.map (↑)))) b :=
      dvd_dotZ_combZ _ _ fun c hc => by
        obtain ⟨row, hr, rfl⟩ := List.mem_map.1 hc
        exact hrows row hr
    have h3 : (q : ℤ) ∣ dotZ (relP q r B (acc.map (pk B)) y) b := by
      have := dvd_add h1 h2; rwa [sub_add_cancel] at this
    have h4 := abs_dotZ_le (relP q r B (acc.map (pk B)) y) b hb
    have h5 : (l1Z (relP q r B (acc.map (pk B)) y) : ℤ) < q := by exact_mod_cast hl1 _ hc
    exact Int.eq_zero_of_abs_lt_dvd h3 (by omega)
  intro j hj
  have hjX : j < Xs.length := by omega
  have hmem : (j, Xs[j]) ∈ (List.range (r - 1)).zip Xs := by
    rw [List.mem_iff_getElem]; exact ⟨j, by simp; omega, by simp⟩
  have hx := hX _ hmem
  simp only at hx
  set Cs := Ys.map (relP q r B (acc.map (pk B))) with hCs
  set MsL : List (List ℕ) := Cs.map fun c => c.map fun z => (z % (P : ℤ)).toNat with hMsL
  have hMs : (Cs.map fun c => pk B (c.map fun z => (z % (P : ℤ)).toNat)) = MsL.map (pk B) := by
    simp only [hMsL, List.map_map, Function.comp_def]
  have hP0 : (P : ℤ) ≠ 0 := by omega
  have hMbound : ∀ row ∈ MsL, ∀ e ∈ row, e ≤ P - 1 := by
    intro row hr e he
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hr
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 he
    have := Int.emod_lt_of_pos z (show (0 : ℤ) < P by omega)
    have := Int.emod_nonneg z hP0
    omega
  have hW : unpk B r (combP Xs[j] (Cs.map fun c => pk B (c.map fun z => (z % (P : ℤ)).toNat)))
      = combN Xs[j] MsL ++ List.replicate (r - (combN Xs[j] MsL).length) 0 := by
    rw [hMs, combP_map_pk]
    refine unpk_pk hB0 r _ (length_combN_le _ _ fun row hr => ?_) fun d hd => ?_
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hc
      simp [relP, length_unpk]
    · have := le_of_mem_combN (a := P - 1) (m := P - 1) Xs[j] MsL (fun x hx' =>
        Nat.le_sub_one_of_lt (hXP _ (List.getElem_mem hjX) x hx')) hMbound d hd
      have hlen : MsL.length = Ys.length := by simp [hMsL, hCs]
      calc d ≤ MsL.length * ((P - 1) * (P - 1)) := this
        _ ≤ Ys.length * (P * P) := by
          rw [hlen]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
        _ < B := hBP
  rw [hW] at hx
  have hdiv := dvd_dotZ (m := (P : ℤ)) ((addN (combN Xs[j] MsL ++
    List.replicate (r - (combN Xs[j] MsL).length) 0) (tcl r P j)).map (↑)) b (fun z hz => by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hz
      have := hx n hn
      exact_mod_cast congrArg (fun m : ℕ => (m : ℤ)) this)
  rw [addN_cast, dotZ_addZ, dotZ_append_zeros, combN_cast, dotZ_tcl hj] at hdiv
  have hM : (P : ℤ) ∣ dotZ (combZ (Xs[j].map (↑)) (MsL.map (·.map (↑)))) b :=
    dvd_dotZ_combZ _ _ fun m hm => by
      obtain ⟨row, hr, rfl⟩ := List.mem_map.1 hm
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
      have hg : ∀ z : ℤ, (P : ℤ) ∣ (((z % (P : ℤ)).toNat : ℕ) : ℤ) - z := fun z => by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg z hP0), Int.emod_def]
        exact ⟨-(z / P), by ring⟩
      have := dotZ_map_sub_dvd hg c b
      rw [hC c hc, sub_zero] at this
      simpa only [List.map_map, Function.comp_def] using this
  have hlast : (P : ℤ) ∣ ((P - 1 : ℕ) : ℤ) * b j + b (r - 1) := by
    exact (Int.dvd_add_right hM).1 hdiv
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hlast
  have hd : (P : ℤ) ∣ b (r - 1) - b j := by
    have : b (r - 1) - b j = ((P : ℤ) - 1) * b j + b (r - 1) - P * b j := by ring
    rw [this]; exact dvd_sub hlast (dvd_mul_right _ _)
  have hbj := hb j
  have hbr := hb (r - 1)
  rw [abs_le] at hbj hbr
  have habs : |b (r - 1) - b j| < P := by rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hd habs
  omega

/-- `n` rows of `m` entries from the front of `l`. -/
def chunks (m : ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, _ => []
  | n + 1, l => l.take m :: chunks m n (l.drop m)

/-- A numeral in base-`10^80` limbs, most significant first. -/
def ofLimbs80 (ds : List ℕ) : ℕ := ds.foldl (fun a d => a * 10 ^ 80 + d) 0

/-- A leaf's data: `Y` (digits base `256`) and `X` (digits base `P`), row by row. -/
structure Leaf where
  ys : ℕ
  xs : ℕ
  P : ℕ

/-- The branches: one row of each pair, chosen in order. -/
inductive Tree where
  | leaf (L : Leaf)
  | node (t0 t1 : Tree)

/-- Every branch's leaf holds. -/
def treeOK (q r B : ℕ) : List (List ℕ × List ℕ) → List (List ℕ) → Tree → Bool
  | [], acc, .leaf L => leafOK q r L.P B acc
    (chunks acc.length (r - 1) (unpk 256 ((r - 1) * acc.length) L.ys))
    (chunks (r - 1) (r - 1) (unpk L.P ((r - 1) * (r - 1)) L.xs))
  | p :: ps, acc, .node t0 t1 =>
    treeOK q r B ps (p.1 :: acc) t0 && treeOK q r B ps (p.2 :: acc) t1
  | _, _, _ => false

/-- Every `b` in the box that meets the rows `acc` and one row of each pair of `ps` is constant
on `0, …, r − 1`. -/
def Concl (q r : ℕ) (ps : List (List ℕ × List ℕ)) (acc : List (List ℕ)) : Prop :=
  ∀ b : ℕ → ℤ, (∀ j, |b j| ≤ 1) → (∀ row ∈ acc, (q : ℤ) ∣ dotZ (row.map (↑)) b) →
    (∀ p ∈ ps, (q : ℤ) ∣ dotZ (p.1.map (↑)) b ∨ (q : ℤ) ∣ dotZ (p.2.map (↑)) b) →
      ∀ j < r - 1, b j = b (r - 1)

theorem concl_cons {q r : ℕ} {a a' : List ℕ} {ps : List (List ℕ × List ℕ)}
    {acc : List (List ℕ)} (h0 : Concl q r ps (a :: acc)) (h1 : Concl q r ps (a' :: acc)) :
    Concl q r ((a, a') :: ps) acc := by
  intro b hb hacc hps
  rcases hps (a, a') List.mem_cons_self with h | h
  · exact h0 b hb (fun row hr => by
      rcases List.mem_cons.1 hr with rfl | hr
      · exact h
      · exact hacc row hr) (fun p hp => hps p (List.mem_cons_of_mem _ hp))
  · exact h1 b hb (fun row hr => by
      rcases List.mem_cons.1 hr with rfl | hr
      · exact h
      · exact hacc row hr) (fun p hp => hps p (List.mem_cons_of_mem _ hp))

theorem concl_of_treeOK {q r B : ℕ} : ∀ (ps : List (List ℕ × List ℕ)) (acc : List (List ℕ))
    (t : Tree), treeOK q r B ps acc t = true → Concl q r ps acc
  | [], acc, .leaf L, h => fun _ hb hacc _ => leafOK_sound h hb hacc
  | (a, a') :: ps, acc, .node t0 t1, h => by
    simp only [treeOK, Bool.and_eq_true] at h
    exact concl_cons (concl_of_treeOK ps _ t0 h.1) (concl_of_treeOK ps _ t1 h.2)
  | [], _, .node _ _, h => by simp [treeOK] at h
  | _ :: _, _, .leaf _, h => by simp [treeOK] at h

end Tree

/-! ### Orbits -/

section Orbits

/-- Each `y` from `y₀` on is `t^e · rep (mod v)` for its exponent `e` and its orbit's `rep`. -/
def labelOK (v t : ℕ) (reps : List ℕ) : ℕ → List ℕ → List ℕ → Bool
  | _, [], [] => true
  | y, c :: labs, e :: exps =>
    decide (c < reps.length) && (t ^ e * reps.getD c 0) % v == y &&
      labelOK v t reps (y + 1) labs exps
  | _, _, _ => false

theorem labelOK_spec {v t : ℕ} {reps : List ℕ} : ∀ (y₀ : ℕ) (labs exps : List ℕ),
    labelOK v t reps y₀ labs exps = true → ∀ i < labs.length,
      labs.getD i 0 < reps.length ∧ ∃ e, (t ^ e * reps.getD (labs.getD i 0) 0) % v = y₀ + i
  | _, [], [], _, i, hi => by simp at hi
  | y₀, c :: labs, e :: exps, h, i, hi => by
    simp only [labelOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    cases i with
    | zero => exact ⟨h.1.1, e, by simpa using h.1.2⟩
    | succ i =>
      obtain ⟨h1, e', he'⟩ := labelOK_spec (y₀ + 1) labs exps h.2 i (by simpa using hi)
      exact ⟨by simpa using h1, e', by simp only [List.getD_cons_succ]; rw [he']; ring⟩
  | _, [], _ :: _, h, _, _ => by simp [labelOK] at h
  | _, _ :: _, [], h, _, _ => by simp [labelOK] at h

/-- A function fixed by `x ↦ t x` takes at `y` its value at `y`'s orbit representative. -/
theorem eq_rep_of_labelOK {v t : ℕ} {reps labs exps : List ℕ} {α : Type*}
    (h : labelOK v t reps 0 labs exps = true) {g : ZMod v → α} (hg : ∀ x, g (t • x) = g x)
    {y : ℕ} (hy : y < labs.length) :
    g (y : ZMod v) = g ((reps.getD (labs.getD y 0) 0 : ℕ) : ZMod v) := by
  obtain ⟨-, e, he⟩ := labelOK_spec 0 labs exps h y hy
  have hpow : ∀ (e : ℕ) (x : ZMod v), g ((t ^ e) • x) = g x := by
    intro e; induction e with
    | zero => intro x; simp
    | succ e ih => intro x; rw [pow_succ', mul_smul, hg, ih]
  generalize reps.getD (labs.getD y 0) 0 = rep at he ⊢
  rw [zero_add] at he
  have hy' : ((y : ℕ) : ZMod v) = (t ^ e) • ((rep : ℕ) : ZMod v) := by
    rw [← he, ZMod.natCast_mod, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  rw [hy']
  exact hpow e _

end Orbits

/-! ### Characters of `ZMod v` -/

section Chars

variable {K : Type*} [Field K]

theorem pow_mod_eq {ζ : K} {v : ℕ} (hζ : ζ ^ v = 1) (m : ℕ) : ζ ^ (m % v) = ζ ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m v, pow_add, pow_mul, hζ, one_pow, mul_one]

/-- `x ↦ ζ^x` on `ZMod v` for `ζ^v = 1`. -/
def zchar (v : ℕ) [NeZero v] (ζ : K) (hζ : ζ ^ v = 1) : Multiplicative (ZMod v) →* K where
  toFun x := ζ ^ (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, ZMod.val_add]
    rw [pow_mod_eq hζ, pow_add]

theorem sum_zmod (v : ℕ) [NeZero v] (g : ℕ → K) :
    ∑ x : ZMod v, g x.val = ∑ i ∈ Finset.range v, g i := by
  have := Equiv.sum_comp (Indexed.equiv (G := ZMod v)) (fun i : Fin (Indexed.size (ZMod v)) =>
    g (i : ℕ))
  rw [Fin.sum_univ_eq_sum_range] at this
  exact this

end Chars

/-! ### Rows of the table -/

/-- `Σ_{c < r, nidx c = c'} ρ_c` for each `c' < r`: the row of `b ↦ Σ_c ρ_c b(nidx c)`. -/
def negRow (r : ℕ) (rho nidx : List ℕ) : List ℕ :=
  (List.range r).map fun c' => ((List.range r).map fun c =>
    if nidx.getD c 0 = c' then rho.getD c 0 else 0).sum

/-- The orbit of `−rep_c`. -/
def nidxOf (v : ℕ) (labs reps : List ℕ) : List ℕ :=
  reps.map fun rep => labs.getD ((v - rep) % v) 0

/-- One pair's periods: `X^v ≡ 1`, each period `≡ ρ_c` (a constant), `q ∣ Σ ρ`. -/
def pairOK (q r : ℕ) (labs : List ℕ) (fl rho : List ℕ) : Bool :=
  let res := periodPass q fl labs (oneP fl.length) (List.replicate r [])
  decide (0 < fl.length) && res.1 == oneP fl.length && res.2.all (·.tail.all (· == 0)) &&
    res.2.map (·.headD 0) == rho && rho.sum % q == 0

/-- The pairs of rows `(ρ, negRow ρ)`. -/
def pairsOf (v : ℕ) (labs reps : List ℕ) (rhos : List (List ℕ)) : List (List ℕ × List ℕ) :=
  rhos.map fun rho => (rho, negRow reps.length rho (nidxOf v labs reps))

/-- The row's arithmetic: `0 < k < v`, `n = k − λ > 0` prime to `v`, `q ∣ n`, `t` a C9 multiplier,
the orbit labels, every pair's periods, and `prs` the pairs of rows. -/
def RowOK (v k : ℕ) (lam : ℤ) (t q : ℕ) (labs exps reps : List ℕ) (fls rhos : List (List ℕ))
    (prs : List (List ℕ × List ℕ)) : Prop :=
  0 < k ∧ k < v ∧ 0 < (k : ℤ) - lam ∧ Nat.Coprime v ((k : ℤ) - lam).toNat ∧
    ((k : ℤ) - lam).toNat % q = 0 ∧ Nat.Coprime t v ∧
    (∀ p ∈ List.range (((k : ℤ) - lam).toNat + 1), ((k : ℤ) - lam).toNat % p = 0 →
      IsPrimeTD p → ∃ f ∈ List.range v, t % v = p ^ f % v) ∧
    labs.length = v ∧ labelOK v t reps 0 labs exps = true ∧ (∀ rep ∈ reps, rep < v) ∧
    fls.length = rhos.length ∧
    (fls.zip rhos).all (fun fr => pairOK q reps.length labs fr.1 fr.2) = true ∧
    pairsOf v labs reps rhos = prs

instance (v k : ℕ) (lam : ℤ) (t q : ℕ) (labs exps reps : List ℕ) (fls rhos : List (List ℕ))
    (prs : List (List ℕ × List ℕ)) :
    Decidable (RowOK v k lam t q labs exps reps fls rhos prs) := by
  unfold RowOK; infer_instance

/-! ### Soundness -/

section Main

open Polynomial

variable {K : Type*} [Field K]

/-- `Σᵢ aᵢ X^i` in `K[X]`. -/
noncomputable def polyOf : List ℕ → K[X]
  | [] => 0
  | a :: as => C (a : K) + X * polyOf as

theorem eval_polyOf (ζ : K) : ∀ l : List ℕ, (polyOf l).eval ζ = pEval ζ l
  | [] => by simp [polyOf, pEval]
  | a :: as => by simp [polyOf, pEval, eval_polyOf ζ as]

theorem coeff_polyOf : ∀ (l : List ℕ) (m : ℕ), (polyOf (K := K) l).coeff m = (l.getD m 0 : K)
  | [], m => by simp [polyOf]
  | a :: as, 0 => by simp [polyOf]
  | a :: as, m + 1 => by simp [polyOf, coeff_X_mul, coeff_polyOf as m]

theorem degree_polyOf_lt (l : List ℕ) : (polyOf (K := K) l).degree < l.length := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_polyOf]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show l.length ≤ m by omega)]

/-- A monic `f = X^d + Σᵢ flᵢ X^i` with `d ≥ 1` has a root in an algebraically closed field. -/
theorem exists_root_fl [IsAlgClosed K] {fl : List ℕ} (h0 : 0 < fl.length) :
    ∃ ζ : K, ζ ^ fl.length + pEval ζ fl = 0 := by
  have hdeg : (X ^ fl.length + polyOf (K := K) fl).degree = (fl.length : WithBot ℕ) := by
    rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_polyOf_lt fl),
      degree_X_pow]
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (X ^ fl.length + polyOf (K := K) fl)
    (by rw [hdeg]; exact_mod_cast h0.ne')
  refine ⟨ζ, ?_⟩
  have := hζ.eq_zero
  rwa [eval_add, eval_pow, eval_X, eval_polyOf] at this

theorem sum_getD (l : List ℕ) : ∑ c ∈ Finset.range l.length, l.getD c 0 = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih]
    ring

theorem sum_map_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (r : ℕ) :
    ((List.range r).map f).sum = ∑ c ∈ Finset.range r, f c := by
  induction r with
  | zero => simp
  | succ r ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

theorem dotZ_cast_eq_sum {r : ℕ} {rho : List ℕ} (hr : rho.length = r) (b : ℕ → ℤ) :
    dotZ (rho.map (↑)) b = ∑ c ∈ Finset.range r, (rho.getD c 0 : ℤ) * b c := by
  rw [dotZ_eq_sum, List.length_map, hr]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Finset.mem_range] at hc
  simp [List.getD_eq_getElem?_getD, hr ▸ hc]

/-- The periods of one pair at a root `ζ` of its `f`: `ζ^v = 1` and
`Σ_{y < v, labs y = c} ζ^y = ρ_c`. -/
theorem periods_of_pairOK {q r : ℕ} [CharP K q] (hq : 0 < q) {labs fl rho : List ℕ}
    (h : pairOK q r labs fl rho = true) (hlab : ∀ c ∈ labs, c < r) {ζ : K}
    (hf : ζ ^ fl.length + pEval ζ fl = 0) :
    ζ ^ labs.length = 1 ∧ rho.length = r ∧ (q ∣ rho.sum) ∧
      ∀ c < r, ∑ i ∈ Finset.range labs.length,
        (if labs.getD i 0 = c then ζ ^ i else 0) = (rho.getD c 0 : K) := by
  simp only [pairOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h0, hT⟩, htail⟩, hhead⟩, hsum⟩ := h
  have hone : (oneP fl.length).length = fl.length := by simp [oneP]; omega
  have spec := periodPass_spec q ζ hq h0 hf labs (oneP fl.length) (List.replicate r [])
    hone (by simpa using hlab)
  set res := periodPass q fl labs (oneP fl.length) (List.replicate r [])
  have hlen : res.2.length = r := by
    have : ∀ (labs T : List ℕ) (acc : List (List ℕ)),
        (periodPass q fl labs T acc).2.length = acc.length := by
      intro labs; induction labs with
      | nil => intro T acc; rfl
      | cons c labs ih => intro T acc; rw [periodPass, ih, length_addAt]
    simp [res, this]
  refine ⟨?_, ?_, Nat.dvd_of_mod_eq_zero hsum, fun c hc => ?_⟩
  · have h1 := spec.1
    rw [hT, pEval_oneP, mul_one] at h1
    exact h1.symm
  · rw [← hhead, List.length_map, hlen]
  · have h2 := spec.2 c
    have hc' : c < res.2.length := hlen ▸ hc
    have hmem : res.2.getD c [] ∈ res.2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc', Option.getD_some]
      exact List.getElem_mem hc'
    have hrho : (res.2.getD c []).headD 0 = rho.getD c 0 := by
      rw [← hhead]; simp [List.getD_eq_getElem?_getD, hc']
    rw [pEval_of_tail ζ (List.all_eq_true.1 htail _ hmem), hrho, pEval_oneP] at h2
    rw [h2]
    simp [pEval, List.getD_eq_getElem?_getD]

theorem pos_of_pairOK {q r : ℕ} {labs fl rho : List ℕ} (h : pairOK q r labs fl rho = true) :
    0 < fl.length := by
  simp only [pairOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1

/-- `Σₓ g(x) ζ^x` for `g` fixed by `x ↦ t x`, through the periods. -/
theorem charSum_of_fixed {v t r : ℕ} [NeZero v] {labs exps reps rho : List ℕ}
    (hlab : labelOK v t reps 0 labs exps = true) (hlen : labs.length = v)
    (hr : reps.length = r) {ζ : K} (hζ : ζ ^ v = 1)
    (hper : ∀ c < r, ∑ i ∈ Finset.range v,
      (if labs.getD i 0 = c then ζ ^ i else 0) = (rho.getD c 0 : K))
    {g : ZMod v → SignType} (hg : ∀ x, g (t • x) = g x) :
    charSumMod (zchar v ζ hζ) g = ∑ c ∈ Finset.range r,
      ((g ((reps.getD c 0 : ℕ) : ZMod v) : ℤ) : K) * (rho.getD c 0 : K) := by
  have hl : ∀ i < v, labs.getD i 0 < r := fun i hi =>
    hr ▸ (labelOK_spec 0 labs exps hlab i (hlen ▸ hi)).1
  unfold charSumMod
  simp only [zchar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  have h1 : ∀ x : ZMod v, ((g x : ℤ) : K) * ζ ^ x.val =
      (fun i : ℕ => ((g (i : ZMod v) : ℤ) : K) * ζ ^ i) x.val := by
    intro x; simp
  rw [Finset.sum_congr rfl fun x _ => h1 x,
    sum_zmod v (fun i : ℕ => ((g (i : ZMod v) : ℤ) : K) * ζ ^ i)]
  have h2 : ∀ i ∈ Finset.range v, ((g (i : ZMod v) : ℤ) : K) * ζ ^ i =
      ∑ c ∈ Finset.range r, if labs.getD i 0 = c then
        ((g ((reps.getD c 0 : ℕ) : ZMod v) : ℤ) : K) * ζ ^ i else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (hl i hi)),
      eq_rep_of_labelOK hlab hg (hlen ▸ hi)]
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [← hper c (Finset.mem_range.1 hc), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem neg_natCast_zmod {v rep : ℕ} (h : rep < v) :
    -((rep : ℕ) : ZMod v) = (((v - rep) % v : ℕ) : ZMod v) := by
  rw [ZMod.natCast_mod, Nat.cast_sub h.le, ZMod.natCast_self, zero_sub]

/-- The row of `b ↦ Σ_c ρ_c b(nidx c)`. -/
theorem dotZ_negRow {r : ℕ} {rho nidx : List ℕ}
    (hn : ∀ c < r, nidx.getD c 0 < r) (b : ℕ → ℤ) :
    dotZ ((negRow r rho nidx).map (↑)) b =
      ∑ c ∈ Finset.range r, (rho.getD c 0 : ℤ) * b (nidx.getD c 0) := by
  rw [dotZ_cast_eq_sum (r := r) (by simp [negRow])]
  have : ∀ c' ∈ Finset.range r, ((negRow r rho nidx).getD c' 0 : ℤ) * b c' =
      ∑ c ∈ Finset.range r, if nidx.getD c 0 = c' then (rho.getD c 0 : ℤ) * b c' else 0 := by
    intro c' hc'
    rw [negRow, getD_map_range _ _ (Finset.mem_range.1 hc'), sum_map_range, Nat.cast_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (hn c (Finset.mem_range.1 hc)))]

end Main

/-- I17's split on a row: `RowOK` and every branch closed (`Concl`) leave no SDS. -/
theorem not_hasSDS_of_modQ {v k : ℕ} [NeZero v] {lam : ℤ} {t q : ℕ} [hq : Fact q.Prime]
    {labs exps reps : List ℕ} {fls rhos : List (List ℕ)} {prs : List (List ℕ × List ℕ)}
    (h : RowOK v k lam t q labs exps reps fls rhos prs) (hc : Concl q reps.length prs []) :
    ¬ HasSDS (ZMod v) k lam := by
  obtain ⟨hk0, hkv, hn, hcop, hqn, htv, hpf, hlen, hlab, hreps, hfr, hpairs, rfl⟩ := h
  rintro ⟨D, hD⟩
  have hnz : (k : ℤ) - lam = (((k : ℤ) - lam).toNat : ℤ) := (Int.toNat_of_nonneg hn.le).symm
  have hpos : 0 < ((k : ℤ) - lam).toNat := by omega
  have hcard : Fintype.card (ZMod v) = v := ZMod.card v
  have hcopZ : IsCoprime (Fintype.card (ZMod v) : ℤ) ((k : ℤ) - lam) := by
    rw [hcard, hnz]; exact Nat.isCoprime_iff_coprime.2 hcop
  obtain ⟨a, ha⟩ := hD.exists_translate_fixed' hn.ne' hcopZ
  have hfix := ha t (by rw [hcard]; exact htv) fun p hp hpn => by
    rw [hnz, Int.natCast_dvd_natCast] at hpn
    obtain ⟨f, -, hf⟩ := hpf p (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hpos hpn)))
      (Nat.mod_eq_zero_of_dvd hpn) (isPrimeTD_of_prime hp)
    exact ⟨f, fun x => zmod_nsmul_eq_of_mod hf x⟩
  set E : ZMod v → SignType := fun x => D (x + a) with hEdef
  have hE : IsSDS k lam E := hD.translate a
  have hEfix : ∀ x, E (t • x) = E x := hfix
  clear_value E
  have hEneg : ∀ x, (fun y => E (-y)) (t • x) = (fun y => E (-y)) x := by
    intro x
    change E (-(t • x)) = E (-x)
    rw [← smul_neg, hEfix]
  set r := reps.length with hrdef
  have hq0 : 0 < q := hq.out.pos
  have hqnZ : (q : ℤ) ∣ (k : ℤ) - lam := by
    rw [hnz]; exact Int.natCast_dvd_natCast.2 (Nat.dvd_of_mod_eq_zero hqn)
  have hlabr' : ∀ i < v, labs.getD i 0 < r := fun i hi =>
    (labelOK_spec 0 labs exps hlab i (hlen ▸ hi)).1
  have hlabr : ∀ c ∈ labs, c < r := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have := hlabr' i (hlen ▸ hi)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
  let b : ℕ → ℤ := fun c => (E ((reps.getD c 0 : ℕ) : ZMod v) : ℤ)
  have hb : ∀ j, |b j| ≤ 1 := fun j => by
    simp only [b]; cases E ((reps.getD j 0 : ℕ) : ZMod v) <;> simp
  have hpairs' : ∀ p ∈ pairsOf v labs reps rhos,
      (q : ℤ) ∣ dotZ (p.1.map (↑)) b ∨ (q : ℤ) ∣ dotZ (p.2.map (↑)) b := by
    intro p hp
    obtain ⟨rho, hrho, rfl⟩ := List.mem_map.1 hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrho
    have hi' : i < fls.length := hfr ▸ hi
    have hfl : (fls[i], rhos[i]) ∈ fls.zip rhos := by
      rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩
    have hok := List.all_eq_true.1 hpairs _ hfl
    obtain ⟨ζ, hζf⟩ := exists_root_fl (K := AlgebraicClosure (ZMod q)) (pos_of_pairOK hok)
    obtain ⟨hζv, hrl, hqs, hper⟩ := periods_of_pairOK hq0 hok hlabr hζf
    rw [hlen] at hζv hper
    have hψ : ∑ x : ZMod v, zchar v ζ hζv (Multiplicative.ofAdd x) = 0 := by
      simp only [zchar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      rw [sum_zmod v (fun i => ζ ^ i)]
      have : ∀ i ∈ Finset.range v, ζ ^ i =
          ∑ c ∈ Finset.range r, if labs.getD i 0 = c then ζ ^ i else 0 := by
        intro i hi
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (hlabr' i (Finset.mem_range.1 hi)))]
      rw [Finset.sum_congr rfl this, Finset.sum_comm,
        Finset.sum_congr rfl fun c hc => hper c (Finset.mem_range.1 hc), ← Nat.cast_sum,
        ← hrl, sum_getD]
      exact (CharP.cast_eq_zero_iff _ q _).2 hqs
    rcases hE.charSum_eq_zero_or q hqnZ (zchar v ζ hζv) hψ with h0 | h0
    · left
      rw [charSum_of_fixed hlab hlen rfl hζv hper hEfix] at h0
      refine (CharP.intCast_eq_zero_iff (AlgebraicClosure (ZMod q)) q _).1 ?_
      rw [dotZ_cast_eq_sum hrl, Int.cast_sum, ← h0]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [b]
      push_cast; ring
    · right
      rw [charSum_of_fixed hlab hlen rfl hζv hper hEneg] at h0
      have hn' : ∀ c < r, (nidxOf v labs reps).getD c 0 < r := by
        intro c hc
        simp only [nidxOf, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hc, Option.map_some, Option.getD_some]
        exact hlabr' _ (Nat.mod_lt _ (by omega))
      refine (CharP.intCast_eq_zero_iff (AlgebraicClosure (ZMod q)) q _).1 ?_
      rw [dotZ_negRow hn', Int.cast_sum, ← h0]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc' := Finset.mem_range.1 hc
      have hrep : reps.getD c 0 < v := by
        apply hreps
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc', Option.getD_some]
        exact List.getElem_mem hc'
      have hnc : (nidxOf v labs reps).getD c 0 = labs.getD ((v - reps.getD c 0) % v) 0 := by
        simp only [nidxOf, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hc', Option.map_some, Option.getD_some]
      have hE' : E (-((reps.getD c 0 : ℕ) : ZMod v)) =
          E ((reps.getD ((nidxOf v labs reps).getD c 0) 0 : ℕ) : ZMod v) := by
        rw [neg_natCast_zmod hrep, hnc, eq_rep_of_labelOK hlab hEfix
          (hlen ▸ Nat.mod_lt _ (by omega))]
      simp only [b, hE']
      push_cast; ring
  have hconst := hc b hb (fun row hr => by simp at hr) hpairs'
  have hr0 : 0 < r := by have := hlabr' 0 (by omega); omega
  have hall : ∀ y : ZMod v, E y = E ((reps.getD (r - 1) 0 : ℕ) : ZMod v) := by
    intro y
    have hy := ZMod.val_lt y
    rw [← ZMod.natCast_zmod_val y, eq_rep_of_labelOK hlab hEfix (hlen ▸ hy)]
    have hl := hlabr' y.val hy
    have : b (labs.getD y.val 0) = b (r - 1) := by
      rcases Nat.lt_or_ge (labs.getD y.val 0) (r - 1) with h1 | h1
      · exact hconst _ h1
      · rw [show labs.getD y.val 0 = r - 1 by omega]
    exact sign_eq_of_cast_eq this
  have hk := hE.1
  have hfilt : (Finset.univ.filter fun x => E x ≠ 0) =
      if E ((reps.getD (r - 1) 0 : ℕ) : ZMod v) = 0 then ∅ else Finset.univ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hall x]
    split_ifs with hβ
    · exact iff_of_false (fun h => h hβ) (by simp)
    · exact iff_of_true hβ (Finset.mem_univ x)
  rw [hfilt] at hk
  split_ifs at hk with hβ
  · rw [Finset.card_empty] at hk; omega
  · rw [Finset.card_univ, ZMod.card] at hk; omega

end ModQSplit

end SignedDifferenceSets
