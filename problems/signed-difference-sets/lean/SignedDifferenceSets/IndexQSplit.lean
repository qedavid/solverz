module

public import SignedDifferenceSets.IndexQ
public import SignedDifferenceSets.VectorSearch

/-!
# F4's index-q reduction, split case `q = 2` (H133)

For an SDS `D`, `p` with `p + p = 0` and `w x = D x − D (x + p)` (`shiftDiff`),
`∑ₓ w x w (x + g) = 2 n ([g = 0] − [g + p = 0])` (`sum_shiftDiff_mul`). Let `ψ : H →+ G` be
injective with `p ∉ ψ(H)` and `D (x + p) = D x` off `ψ(H) ∪ (ψ(H) + p)` (C9's `t ≡ 1 mod e/2`
gives this off the index-2 subgroup). Then `W = w ∘ ψ` has `|W| ≤ 2` and autocorrelation
`n [h = 0]` (`autocorr_split`), and is fixed by every C9 multiplier `t` with `t p = p`.

`splitCheck` rules such `W` out on `H = L × K` when `t` fixes `K`: the contraction `R` of `W` to
`L` is fixed by `t`, with autocorrelation `n [g = 0]` (`sum_contract_mul`). `rGo` lists `R`'s
values on the classes of `t` on `L`; for each `R` passing its correlations, `go` lists `W`'s
values on the classes over each class of `L`, block by block, each block summing to `R` there,
pruned by the remaining square sum (`loSq`: Cauchy–Schwarz; `hiSq`: `c² m`, less `2c − 1` for
even `c` and odd sum). Every leaf must miss the autocorrelation at some shift
(`false_of_splitCheck`).
-/

@[expose] public section

namespace SignedDifferenceSets

namespace IndexQSplit

open OrbitSearch

/-! ### The reduction -/

section Reduction

variable {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- `w x = D x − D (x + p)`. -/
def shiftDiff (D : G → SignType) (p x : G) : ℤ := (D x : ℤ) - D (x + p)

omit [Fintype G] in
theorem abs_shiftDiff_le (D : G → SignType) (p x : G) : |shiftDiff D p x| ≤ 2 := by
  unfold shiftDiff
  generalize D x = a
  generalize D (x + p) = b
  cases a <;> cases b <;> decide

theorem sum_shiftDiff_mul [DecidableEq G] (hD : IsSDS k lam D) {p : G} (hp2 : p + p = 0)
    (g : G) : ∑ x, shiftDiff D p x * shiftDiff D p (x + g) =
      2 * ((if g = 0 then (k : ℤ) - lam else 0) - if g + p = 0 then (k : ℤ) - lam else 0) := by
  have h1 : ∑ x, (D (x + p) : ℤ) * D (x + g + p) = ∑ x, (D x : ℤ) * D (x + g) :=
    Fintype.sum_equiv (Equiv.addRight p) _ _ fun x => by
      simp only [Equiv.coe_addRight, add_right_comm x g p]
  have h2 : ∑ x, (D (x + p) : ℤ) * D (x + g) = ∑ x, (D x : ℤ) * D (x + (g + p)) :=
    Fintype.sum_equiv (Equiv.addRight p) _ _ fun x => by
      have : x + p + (g + p) = x + g := by
        rw [show x + p + (g + p) = x + g + (p + p) by abel, hp2, add_zero]
      simp only [Equiv.coe_addRight, this]
  have h3 : ∑ x, (D x : ℤ) * D (x + g + p) = ∑ x, (D x : ℤ) * D (x + (g + p)) := by
    simp only [add_assoc]
  have e : ∀ x, shiftDiff D p x * shiftDiff D p (x + g) =
      (D x : ℤ) * D (x + g) - (D x : ℤ) * D (x + g + p) - (D (x + p) : ℤ) * D (x + g) +
        (D (x + p) : ℤ) * D (x + g + p) := fun x => by
    unfold shiftDiff
    ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h3, h2, hD.autocorr, hD.autocorr]
  ring

/-- A sum over `G` of a function vanishing off `ψ(H) ∪ (ψ(H) + p)`. -/
theorem sum_split {H : Type*} [AddCommGroup H] [Fintype H] (ψ : H →+ G)
    (hψ : Function.Injective ψ) {p : G} (hpψ : ∀ h, ψ h ≠ p) (f : G → ℤ)
    (hf : ∀ x, (∀ h, ψ h ≠ x) → (∀ h, ψ h + p ≠ x) → f x = 0) :
    ∑ x, f x = ∑ z, f (ψ z) + ∑ z, f (ψ z + p) := by
  classical
  let e : H ⊕ H → G := Sum.elim ψ fun z => ψ z + p
  have he : Function.Injective e := by
    rintro (a | a) (b | b) h <;> simp only [e, Sum.elim_inl, Sum.elim_inr] at h
    · rw [hψ h]
    · exact absurd (show ψ (a - b) = p by rw [map_sub, h]; abel) (hpψ _)
    · exact absurd (show ψ (b - a) = p by rw [map_sub, ← h]; abel) (hpψ _)
    · rw [hψ (add_right_cancel h)]
  have hsplit : ∑ u, f (e u) = ∑ z, f (ψ z) + ∑ z, f (ψ z + p) := Fintype.sum_sum_type _
  rw [← hsplit, ← Finset.sum_image fun a _ b _ h => he h]
  refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx =>
    hf x (fun h hh => hx ?_) (fun h hh => hx ?_)).symm
  · exact Finset.mem_image.2 ⟨Sum.inl h, Finset.mem_univ _, hh⟩
  · exact Finset.mem_image.2 ⟨Sum.inr h, Finset.mem_univ _, hh⟩

/-- `W = w ∘ ψ` has autocorrelation `n [h = 0]`. -/
theorem autocorr_split {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (hD : IsSDS k lam D) {p : G} (hp2 : p + p = 0) (ψ : H →+ G) (hψ : Function.Injective ψ)
    (hpψ : ∀ h, ψ h ≠ p) (hcov : ∀ x, D (x + p) = D x ∨ (∃ h, ψ h = x) ∨ ∃ h, ψ h + p = x)
    (h : H) : ∑ z, shiftDiff D p (ψ z) * shiftDiff D p (ψ (z + h)) =
      if h = 0 then (k : ℤ) - lam else 0 := by
  classical
  have hw0 : ∀ x, D (x + p) = D x → shiftDiff D p x = 0 := fun x hx => by
    simp [shiftDiff, hx]
  have hwp : ∀ x, shiftDiff D p (x + p) = -shiftDiff D p x := fun x => by
    simp only [shiftDiff, add_assoc, hp2, add_zero]
    ring
  have hf : ∀ x, (∀ h', ψ h' ≠ x) → (∀ h', ψ h' + p ≠ x) →
      shiftDiff D p x * shiftDiff D p (x + ψ h) = 0 := by
    intro x h1 h2
    rcases hcov x with hx | ⟨h', hx⟩ | ⟨h', hx⟩
    · rw [hw0 x hx, zero_mul]
    · exact absurd hx (h1 h')
    · exact absurd hx (h2 h')
  have hmain := sum_shiftDiff_mul hD hp2 (ψ h)
  rw [sum_split ψ hψ hpψ (fun x => shiftDiff D p x * shiftDiff D p (x + ψ h)) hf] at hmain
  have e1 : ∑ z, shiftDiff D p (ψ z) * shiftDiff D p (ψ z + ψ h) =
      ∑ z, shiftDiff D p (ψ z) * shiftDiff D p (ψ (z + h)) :=
    Finset.sum_congr rfl fun z _ => by rw [map_add]
  have e2 : ∑ z, shiftDiff D p (ψ z + p) * shiftDiff D p (ψ z + p + ψ h) =
      ∑ z, shiftDiff D p (ψ z) * shiftDiff D p (ψ (z + h)) :=
    Finset.sum_congr rfl fun z _ => by
      rw [add_right_comm, hwp, hwp, map_add]
      ring
  rw [e1, e2] at hmain
  have hhp : ψ h + p ≠ 0 := fun h0 => hpψ h (by
    have := congrArg (· + p) h0
    simpa only [add_assoc, hp2, add_zero, zero_add] using this)
  have hh : ψ h = 0 ↔ h = 0 := by
    rw [← map_zero ψ]
    exact hψ.eq_iff
  have e3 : (if ψ h + p = 0 then (k : ℤ) - lam else 0) = 0 := by simp [hhp]
  have hif : (if ψ h = 0 then (k : ℤ) - lam else 0) = if h = 0 then (k : ℤ) - lam else 0 := by
    simp only [hh]
  rw [e3, hif] at hmain
  linarith

omit [Fintype G] in
/-- `W` is fixed by a multiplier `t` of `D` with `t p = p`. -/
theorem shiftDiff_nsmul {t : ℕ} (ht : ∀ x, D (t • x) = D x) {p : G} (htp : t • p = p) (x : G) :
    shiftDiff D p (t • x) = shiftDiff D p x := by
  have : t • x + p = t • (x + p) := by rw [smul_add, htp]
  rw [shiftDiff, shiftDiff, this, ht, ht]

end Reduction

/-! ### The contraction to `L` -/

theorem sum_contract_mul {L K : Type*} [AddCommGroup L] [Fintype L] [AddCommGroup K] [Fintype K]
    (W : L × K → ℤ) (g : L) :
    ∑ b, (∑ a, W (b, a)) * ∑ a, W (b + g, a) = ∑ h : K, ∑ z, W z * W (z + (g, h)) := by
  calc ∑ b, (∑ a, W (b, a)) * ∑ a, W (b + g, a)
      = ∑ b, ∑ a, ∑ h : K, W (b, a) * W (b + g, a + h) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Fintype.sum_equiv (Equiv.subRight a) _ _ fun a' => by simp
    _ = ∑ b, ∑ h : K, ∑ a, W (b, a) * W (b + g, a + h) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ h : K, ∑ b, ∑ a, W (b, a) * W (b + g, a + h) := Finset.sum_comm
    _ = ∑ h : K, ∑ z, W z * W (z + (g, h)) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Fintype.sum_prod_type]
        rfl

/-! ### Square-sum bounds -/

section Bounds

/-- `⌈d² / m⌉`, and `0` for `m = 0`. -/
def loSq (m : ℕ) (d : ℤ) : ℤ := if m = 0 then 0 else (d * d + m - 1) / m

/-- `c² m`, less `2c − 1` for even `c` and odd `d`. -/
def hiSq (c : ℤ) (m : ℕ) (d : ℤ) : ℤ := c * c * m - (2 * c - 1) * ((1 - c % 2) * (d % 2))

theorem loSq_le (ys : List ℤ) : loSq ys.length ys.sum ≤ sqSum ys := by
  unfold loSq
  split_ifs with h
  · exact sqSum_nonneg ys
  · have hm : (0 : ℤ) < ys.length := by exact_mod_cast Nat.pos_of_ne_zero h
    have hcs := sum_mul_sum_le ys
    rw [Int.ediv_le_iff_le_mul hm]
    nlinarith

theorem sq_le_of_odd {c y : ℤ} (hy : |y| ≤ c) (hc : c % 2 = 0) (hyo : y % 2 = 1) :
    y * y ≤ (c - 1) * (c - 1) := by
  have h1 : |y| ≤ c - 1 := by
    rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have h2 : 0 ≤ |y| := abs_nonneg y
  rw [← abs_mul_abs_self y]
  nlinarith

theorem sqSum_le_hiSq {c : ℤ} (hc : 0 ≤ c) :
    ∀ ys : List ℤ, (∀ y ∈ ys, |y| ≤ c) → sqSum ys ≤ hiSq c ys.length ys.sum
  | [], _ => by
    simp only [sqSum, hiSq, List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, mul_zero,
      Int.zero_emod, sub_zero, le_refl]
  | y :: ys, h => by
    have ih := sqSum_le_hiSq hc ys fun z hz => h z (List.mem_cons_of_mem _ hz)
    have hy := h y List.mem_cons_self
    have hyy : y * y ≤ c * c := by
      rw [← abs_mul_abs_self y]
      exact mul_le_mul hy hy (abs_nonneg y) hc
    have hodd : c % 2 = 0 → y % 2 = 1 → y * y ≤ (c - 1) * (c - 1) := fun h1 h2 =>
      sq_le_of_odd hy h1 h2
    have hc1 : y % 2 = 1 → 1 ≤ c := fun h2 => by
      have hy0 : y ≠ 0 := by
        rintro rfl
        simp at h2
      have := abs_pos.2 hy0
      linarith
    simp only [sqSum, hiSq, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    push_cast
    rcases Int.emod_two_eq_zero_or_one c with hc2 | hc2 <;>
    rcases Int.emod_two_eq_zero_or_one y with hy2 | hy2 <;>
    rcases Int.emod_two_eq_zero_or_one ys.sum with hs2 | hs2 <;>
    · rw [Int.add_emod y, hc2, hy2, hs2]
      rw [hc2, hs2] at ih
      norm_num at ih ⊢
      first
        | done
        | nlinarith [hodd hc2 hy2, hc1 hy2]
        | nlinarith

end Bounds

/-! ### The block search -/

section Search

/-- Blocks `(f, m, d)`: factor `f`, `m` coordinates, coordinate sum `d`. The lower bound for
`∑ f · Σ y²`. -/
def loB : List (ℤ × ℕ × ℤ) → ℤ
  | [] => 0
  | (f, m, d) :: bs => f * loSq m d + loB bs

/-- The upper bound for `∑ f · Σ y²` with coordinates in `[−c, c]`. -/
def hiB (c : ℤ) : List (ℤ × ℕ × ℤ) → ℤ
  | [] => 0
  | (f, m, d) :: bs => f * hiSq c m d + hiB c bs

/-- Every block sum is within reach: `|d| ≤ m c`. -/
def reachB (c : ℤ) : List (ℤ × ℕ × ℤ) → Bool
  | [] => true
  | (_, m, d) :: bs => decide (|d| ≤ m * c) && reachB c bs

/-- The blocks can still be completed with weighted square sum `rest`. -/
def feas (c : ℤ) (bs : List (ℤ × ℕ × ℤ)) (rest : ℤ) : Bool :=
  reachB c bs && decide (loB bs ≤ rest) && decide (rest ≤ hiB c bs)

/-- `xs` fills the blocks in order: `m` coordinates in `[−c, c]` with sum `d` each. -/
def Fits (c : ℤ) : List (ℤ × ℕ × ℤ) → List ℤ → Prop
  | [], xs => xs = []
  | (_, m, d) :: bs, xs => (xs.take m).length = m ∧ (xs.take m).sum = d ∧
      (∀ y ∈ xs.take m, |y| ≤ c) ∧ Fits c bs (xs.drop m)

/-- The weighted square sum `∑ f · Σ y²` of `xs` over the blocks. -/
def wsum : List (ℤ × ℕ × ℤ) → List ℤ → ℤ
  | [], _ => 0
  | (f, m, _) :: bs, xs => f * sqSum (xs.take m) + wsum bs (xs.drop m)

theorem feas_of_fits {c : ℤ} (hc : 0 ≤ c) : ∀ bs xs, Fits c bs xs → (∀ b ∈ bs, 0 ≤ b.1) →
    feas c bs (wsum bs xs) = true := by
  suffices H : ∀ bs xs, Fits c bs xs → (∀ b ∈ bs, 0 ≤ b.1) →
      reachB c bs = true ∧ loB bs ≤ wsum bs xs ∧ wsum bs xs ≤ hiB c bs by
    intro bs xs hx hf
    obtain ⟨h1, h2, h3⟩ := H bs xs hx hf
    simp [feas, h1, h2, h3]
  intro bs
  induction bs with
  | nil =>
    intro xs _ _
    simp [reachB, loB, hiB, wsum]
  | cons b bs ih =>
    obtain ⟨f, m, d⟩ := b
    intro xs hx hf
    obtain ⟨hlen, hsum, hbox, hrest⟩ := hx
    obtain ⟨i1, i2, i3⟩ := ih _ hrest fun b hb => hf b (List.mem_cons_of_mem _ hb)
    have hf0 : 0 ≤ f := hf _ List.mem_cons_self
    have hlo := loSq_le (xs.take m)
    have hhi := sqSum_le_hiSq hc (xs.take m) hbox
    have habs := abs_sum_le (xs.take m) hbox
    rw [hlen, hsum] at hlo hhi habs
    simp only [reachB, loB, hiB, wsum, i1, Bool.and_true, decide_eq_true_eq]
    exact ⟨habs, by nlinarith, by nlinarith⟩

/-- Every completion of the blocks `bs` (the head block partly filled) that keeps the weighted
square sum `rest` reaches `leaf` with the coordinates in reverse order; `true` when all pass. -/
def go (c : ℤ) (leaf : List ℤ → Bool) : ℕ → List (ℤ × ℕ × ℤ) → ℤ → List ℤ → Bool
  | _, [], rest, pre => !(rest == 0) || leaf pre
  | 0, _ :: _, _, _ => false
  | fuel + 1, (_, 0, d) :: bs, rest, pre => !(d == 0) || go c leaf fuel bs rest pre
  | fuel + 1, (f, m + 1, d) :: bs, rest, pre =>
    allRange (fun x => !feas c ((f, m, d - x) :: bs) (rest - f * x * x) ||
      go c leaf fuel ((f, m, d - x) :: bs) (rest - f * x * x) (x :: pre)) (-c)
      (2 * c + 1).toNat

theorem go_nil (c : ℤ) (leaf : List ℤ → Bool) (fuel : ℕ) (rest : ℤ) (pre : List ℤ) :
    go c leaf fuel [] rest pre = (!(rest == 0) || leaf pre) := by
  cases fuel <;> rfl

theorem go_sound {c : ℤ} (hc : 0 ≤ c) {leaf : List ℤ → Bool} (fuel : ℕ) :
    ∀ bs rest pre, go c leaf fuel bs rest pre = true → ∀ xs, Fits c bs xs →
      (∀ b ∈ bs, 0 ≤ b.1) → rest = wsum bs xs → leaf (xs.reverse ++ pre) = true := by
  induction fuel with
  | zero =>
    intro bs rest pre h xs hx _ hr
    cases bs with
    | nil =>
      simp only [Fits] at hx
      subst hx
      simp only [wsum] at hr
      subst hr
      simpa [go_nil] using h
    | cons b bs => simp [go] at h
  | succ fuel ih =>
    intro bs rest pre h xs hx hf hr
    rcases bs with _ | ⟨⟨f, m, d⟩, bs⟩
    · simp only [Fits] at hx
      subst hx
      simp only [wsum] at hr
      subst hr
      simpa [go_nil] using h
    · have hf' : ∀ b ∈ bs, 0 ≤ b.1 := fun b hb => hf b (List.mem_cons_of_mem _ hb)
      cases m with
      | zero =>
        obtain ⟨-, hs, -, hx'⟩ := hx
        simp only [List.take_zero, List.sum_nil, List.drop_zero] at hs hx'
        simp only [go, ← hs, beq_self_eq_true, Bool.not_true, Bool.false_or] at h
        refine ih bs rest pre h xs hx' hf' ?_
        simpa [wsum, sqSum] using hr
      | succ m =>
        obtain ⟨hlen, hs, hbox, hx'⟩ := hx
        cases xs with
        | nil => simp at hlen
        | cons x xs' =>
          simp only [List.take_succ_cons, List.length_cons, List.sum_cons, List.drop_succ_cons,
            List.mem_cons, forall_eq_or_imp] at hlen hs hbox hx'
          have hfits : Fits c ((f, m, d - x) :: bs) xs' :=
            ⟨by omega, by linarith, hbox.2, hx'⟩
          have hr' : rest - f * x * x = wsum ((f, m, d - x) :: bs) xs' := by
            simp only [wsum, sqSum, List.take_succ_cons, List.drop_succ_cons, List.map_cons,
              List.sum_cons] at hr ⊢
            rw [hr]
            ring
          have hfe := feas_of_fits hc _ _ hfits (by
            intro b hb
            rcases List.mem_cons.1 hb with rfl | hb
            · exact hf (f, m + 1, d) List.mem_cons_self
            · exact hf' b hb)
          rw [← hr'] at hfe
          simp only [go] at h
          have hx := allRange_abs h hbox.1
          simp only [hfe, Bool.not_true, Bool.false_or] at hx
          have := ih _ _ _ hx xs' hfits (by
            intro b hb
            rcases List.mem_cons.1 hb with rfl | hb
            · exact hf (f, m + 1, d) List.mem_cons_self
            · exact hf' b hb) hr'
          simpa [List.reverse_cons, List.append_assoc] using this

theorem zipWith_sq_nonneg : ∀ (zs ρs : List ℤ), (∀ z ∈ zs, 0 ≤ z) →
    0 ≤ (List.zipWith (fun z ρ => z * ρ * ρ) zs ρs).sum
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | z :: zs, ρ :: ρs, h => by
    simp only [List.zipWith_cons_cons, List.sum_cons]
    have h1 := zipWith_sq_nonneg zs ρs fun z' hz' => h z' (List.mem_cons_of_mem _ hz')
    have h2 := h z List.mem_cons_self
    nlinarith [mul_self_nonneg ρ]

/-- Every value list `ρs` on the classes (sizes `zs`), in `[−B, B]`, with weighted square sum
`n` reaches `leafR`; `true` when all pass. -/
def rGo (B n : ℤ) (leafR : List ℤ → Bool) : List ℤ → List ℤ → ℤ → Bool
  | [], pre, wt => !(wt == n) || leafR pre.reverse
  | z :: zs, pre, wt =>
    allRange (fun x => decide (n < wt + z * x * x) || rGo B n leafR zs (x :: pre) (wt + z * x * x))
      (-B) (2 * B + 1).toNat

theorem rGo_sound {B n : ℤ} {leafR : List ℤ → Bool} : ∀ (zs pre : List ℤ) (wt : ℤ),
    rGo B n leafR zs pre wt = true → ∀ ρs : List ℤ, ρs.length = zs.length →
      (∀ ρ ∈ ρs, |ρ| ≤ B) → (∀ z ∈ zs, 0 ≤ z) →
      wt + (List.zipWith (fun z ρ => z * ρ * ρ) zs ρs).sum = n → leafR (pre.reverse ++ ρs) = true
  | [], pre, wt, h, ρs, hl, _, _, hw => by
    obtain rfl : ρs = [] := List.eq_nil_of_length_eq_zero hl
    simp only [List.zipWith_nil_left, List.sum_nil, add_zero] at hw
    simpa [rGo, hw] using h
  | z :: zs, pre, wt, h, ρs, hl, hb, hz, hw => by
    obtain ⟨ρ, ρs', rfl⟩ : ∃ ρ ρs', ρs = ρ :: ρs' := by
      cases ρs with
      | nil => simp at hl
      | cons ρ ρs' => exact ⟨ρ, ρs', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.zipWith_cons_cons, List.sum_cons] at hw
    have hrest : 0 ≤ (List.zipWith (fun z ρ => z * ρ * ρ) zs ρs').sum :=
      zipWith_sq_nonneg zs ρs' fun z' hz' => hz z' (List.mem_cons_of_mem _ hz')
    simp only [rGo] at h
    have hx := allRange_abs h (hb ρ List.mem_cons_self)
    have hn : ¬ n < wt + z * ρ * ρ := by linarith
    simp only [hn, decide_false, Bool.false_or] at hx
    have := rGo_sound zs (ρ :: pre) (wt + z * ρ * ρ) hx ρs' hl
      (fun r hr => hb r (List.mem_cons_of_mem _ hr))
      (fun z' hz' => hz z' (List.mem_cons_of_mem _ hz')) (by linarith)
    simpa [List.reverse_cons, List.append_assoc] using this

end Search

/-! ### The search on `L × K` -/

section Check

/-- The split search on the numbers `y = b m + a` of `L × K` (`m = |K|`, `l = |L|`): `t`'s
classes on `L` (`OrbitSearch`'s labels, roots in reverse order), `R`'s class values by `rGo`
(radius `m c`) with their correlations on `L`, then `go` over the classes `(r, a)` of `L × K`,
one block per root `r` of `L`. -/
def splitCheck (l m : ℕ) (addL addH : ℕ → ℕ → ℕ) (t : ℕ) (n c : ℤ) : Bool :=
  let sc := fun y => mulIdx addL y t t
  let b := Nat.log2 l + 1
  match scan l b sc l 0 (0, 0, 0) with
  | (_, Lb, Ds) =>
    let lab := field b Lb
    let rs := (roots l (field b Ds)).reverse
    let szs := rs.map fun r => (countTo (fun y => lab y == r) l : ℤ)
    let labH := fun y => lab (y / m) * m + y % m
    let rsH := rs.flatMap fun r => (List.range m).map fun a => r * m + a
    let WsL := ((List.range l).filter (· != 0)).map (weights l addL lab rs)
    let WsH := ((List.range (l * m)).filter (· != 0)).map (weights (l * m) addH labH rsH)
    labelsOK l sc lab (field b Ds) && decide rsH.Nodup &&
      allTo (fun y => rsH.contains (labH y)) (l * m) &&
      rGo (m * c) n (fun ρs => !(WsL.all fun W => corrW W ρs == 0) ||
        go c (fun pre => leafKilled WsH 0 pre.reverse) (l * m + l + 1)
          (List.zipWith (fun z ρ => (z, m, ρ)) szs ρs) n []) szs [] 0

theorem list_sum_range (m : ℕ) (f : ℕ → ℤ) :
    ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

/-- Counting the labels: `∑_r #{y < l : lab y = r} F r = ∑_{y < l} F (lab y)`. -/
theorem sum_count_mul {l : ℕ} {lab : ℕ → ℕ} {rs : List ℕ} (hnd : rs.Nodup)
    (hlab : ∀ y < l, lab y ∈ rs) (F : ℕ → ℤ) :
    (rs.map fun r => (countTo (fun y => lab y == r) l : ℤ) * F r).sum =
      ∑ y ∈ Finset.range l, F (lab y) := by
  rw [← List.sum_toFinset _ hnd, ← Finset.sum_fiberwise_of_maps_to (g := lab)
    (t := rs.toFinset) fun y hy => List.mem_toFinset.2 (hlab y (Finset.mem_range.1 hy))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2], Finset.sum_const,
    nsmul_eq_mul, countTo_eq]
  congr 2

theorem fits_flatMap {c : ℤ} {m : ℕ} (F : ℕ → List ℤ) (hlen : ∀ r, (F r).length = m)
    (hbox : ∀ r, ∀ y ∈ F r, |y| ≤ c) (sz : ℕ → ℤ) : ∀ rs : List ℕ,
    Fits c (rs.map fun r => (sz r, m, (F r).sum)) (rs.flatMap F) ∧
      wsum (rs.map fun r => (sz r, m, (F r).sum)) (rs.flatMap F) =
        (rs.map fun r => sz r * sqSum (F r)).sum
  | [] => by simp [Fits, wsum]
  | r :: rs => by
    obtain ⟨h1, h2⟩ := fits_flatMap F hlen hbox sz rs
    have ht : (F r ++ rs.flatMap F).take m = F r := List.take_left' (hlen r)
    have hd : (F r ++ rs.flatMap F).drop m = rs.flatMap F := List.drop_left' (hlen r)
    refine ⟨?_, ?_⟩
    · change ((F r ++ rs.flatMap F).take m).length = m ∧
        ((F r ++ rs.flatMap F).take m).sum = (F r).sum ∧
        (∀ y ∈ (F r ++ rs.flatMap F).take m, |y| ≤ c) ∧
        Fits c (rs.map fun r => (sz r, m, (F r).sum)) ((F r ++ rs.flatMap F).drop m)
      rw [ht, hd]
      exact ⟨hlen r, rfl, hbox r, h1⟩
    · change sz r * sqSum ((F r ++ rs.flatMap F).take m) +
          wsum (rs.map fun r => (sz r, m, (F r).sum)) ((F r ++ rs.flatMap F).drop m) =
        sz r * sqSum (F r) + (rs.map fun r => sz r * sqSum (F r)).sum
      rw [ht, hd, h2]

variable {L K : Type*} [AddCommGroup L] [Indexed L] [Fintype L] [AddCommGroup K] [Indexed K]
  [Fintype K]

omit [Fintype L] [Fintype K] in
/-- The numbering of `L × K`: `(b, a) ↦ a + |K| b`. -/
theorem equiv_prod (b : L) (a : K) :
    (Indexed.equiv ((b, a) : L × K) : ℕ) = Indexed.equiv a + Indexed.size K * Indexed.equiv b :=
  rfl

/-- `splitCheck` rules out `W` on `L × K` in `[−c, c]`, fixed by `t` (`t` trivial on `K`), with
autocorrelation `n [h = 0]`. -/
theorem false_of_splitCheck [DecidableEq L] [DecidableEq K] {t : ℕ} {n c : ℤ} (hc : 0 ≤ c)
    (h : splitCheck (Indexed.size L) (Indexed.size K) (Indexed.addIdx L)
      (Indexed.addIdx (L × K)) t n c = true)
    (W : L × K → ℤ) (hbox : ∀ z, |W z| ≤ c) (hinv : ∀ z, W (t • z) = W z)
    (htK : ∀ a : K, t • a = a) (hcorr : ∀ h, ∑ z, W z * W (z + h) = if h = 0 then n else 0) :
    False := by
  set l := Indexed.size L with hl
  set m := Indexed.size K with hm
  have hv : Indexed.size (L × K) = l * m := rfl
  let fH : ℕ → ℤ := fun y => if hy : y < l * m then W (Indexed.equiv.symm ⟨y, hy⟩) else 0
  have hfH (z : L × K) : fH (Indexed.equiv z) = W z := by
    have := (Indexed.equiv z).isLt
    simp only [fH]
    split_ifs with hh
    · simp
    · exact absurd this hh
  have hfH2 (b : L) (a : K) : fH (Indexed.equiv b * m + Indexed.equiv a) = W (b, a) := by
    rw [← hfH (b, a), equiv_prod, add_comm, mul_comm]
  have hfbox : ∀ y, |fH y| ≤ c := fun y => by
    simp only [fH]
    split_ifs
    · exact hbox _
    · simpa using hc
  have hsurjL (i : ℕ) (hi : i < l) : ∃ b : L, (Indexed.equiv b : ℕ) = i :=
    ⟨Indexed.equiv.symm ⟨i, hi⟩, by simp⟩
  have hsurjK (j : ℕ) (hj : j < m) : ∃ a : K, (Indexed.equiv a : ℕ) = j :=
    ⟨Indexed.equiv.symm ⟨j, hj⟩, by simp⟩
  simp only [splitCheck] at h
  generalize scan _ _ _ _ _ _ = res at h
  obtain ⟨_, Lb, Ds⟩ := res
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hlab, hnd⟩, hcont⟩, hr⟩ := h
  set lab := field (Nat.log2 l + 1) Lb with hlabdef
  set dist := field (Nat.log2 l + 1) Ds with hdistdef
  set rs := (roots l dist).reverse with hrs
  -- `t` on `L`'s numbers
  have hsc (b : L) : mulIdx (Indexed.addIdx L) (Indexed.equiv b) t t = Indexed.equiv (t • b) :=
    (Indexed.equiv_nsmul b t t le_rfl).symm
  have hcols (j : ℕ) (hj : j < m) : ∀ i < l, lab i < l ∧ dist (lab i) = 0 ∧
      fH (i * m + j) = fH (lab i * m + j) := by
    obtain ⟨a, rfl⟩ := hsurjK j hj
    refine labelsOK_spec hlab (f := fun i => fH (i * m + Indexed.equiv a)) fun i hi => ?_
    obtain ⟨b, rfl⟩ := hsurjL i hi
    simp only [hsc, hfH2]
    rw [← hinv (b, a), Prod.smul_mk, htK]
  have hlabL : ∀ i < l, lab i < l ∧ dist (lab i) = 0 := fun i hi => by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · -- `K` is empty: impossible, it has `0`
      exact absurd h0 (Nat.pos_iff_ne_zero.1 (Indexed.equiv (0 : K)).pos)
    · exact ⟨(hcols 0 h0 i hi).1, (hcols 0 h0 i hi).2.1⟩
  have hmpos : 0 < m := (Indexed.equiv (0 : K)).pos
  have hrsnd : rs.Nodup := List.nodup_reverse.2 (List.nodup_range.filter _)
  have hmem : ∀ i < l, lab i ∈ rs := fun i hi => by
    simp only [hrs, List.mem_reverse, roots, List.mem_filter, List.mem_range, beq_iff_eq]
    exact ⟨(hlabL i hi).1, (hlabL i hi).2⟩
  -- the contraction `R` on `L`'s numbers
  let F : ℕ → List ℤ := fun r => (List.range m).map fun j => fH (r * m + j)
  let RL : ℕ → ℤ := fun r => (F r).sum
  have hRL (b : L) : RL (Indexed.equiv b) = ∑ a, W (b, a) := by
    simp only [RL, F, list_sum_range]
    rw [← sum_equiv (G := K) fun j => fH (Indexed.equiv b * m + j)]
    simp only [hfH2]
  have hFlab : ∀ i < l, F (lab i) = F i := fun i hi => by
    simp only [F]
    exact List.map_congr_left fun j hj => ((hcols j (List.mem_range.1 hj) i hi).2.2).symm
  have hRLlab : ∀ i < l, RL i = RL (lab i) := fun i hi => by
    simp only [RL, hFlab i hi]
  -- `R`'s correlations
  have hRcorr (g : L) : ∑ i ∈ Finset.range l, RL i * RL (Indexed.addIdx L i (Indexed.equiv g)) =
      if g = 0 then n else 0 := by
    rw [← sum_equiv (G := L) fun i => RL i * RL (Indexed.addIdx L i (Indexed.equiv g))]
    simp only [← Indexed.equiv_add, hRL]
    rw [sum_contract_mul]
    by_cases hg : g = 0
    · subst hg
      rw [Finset.sum_eq_single (0 : K) (fun h _ hh => by rw [hcorr]; simp [hh]) (by simp)]
      simp [hcorr]
    · simp only [hg, ite_false]
      exact Finset.sum_eq_zero fun h _ => by
        rw [hcorr]
        simp [hg]
  -- the class values of `R` pass `rGo`'s correlation test
  have hRall : ∀ W' ∈ ((List.range l).filter (· != 0)).map
      (weights l (Indexed.addIdx L) lab rs), corrW W' (rs.map RL) = 0 := by
    intro W' hW'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hW'
    simp only [List.mem_filter, List.mem_range, bne_iff_ne, ne_eq] at hg
    obtain ⟨gL, rfl⟩ := hsurjL g hg.1
    have hg0 : gL ≠ 0 := fun h0 => hg.2 (by rw [h0, Indexed.equiv_zero])
    have hadd : ∀ y < l, lab (Indexed.addIdx L y (Indexed.equiv gL)) ∈ rs := fun y hy => by
      obtain ⟨b, rfl⟩ := hsurjL y hy
      rw [← Indexed.equiv_add]
      exact hmem _ (Indexed.equiv _).isLt
    calc corrW _ (rs.map RL)
        = ∑ y ∈ Finset.range l, RL (lab y) * RL (lab (Indexed.addIdx L y (Indexed.equiv gL))) :=
          corrW_weights hrsnd hmem hadd RL
      _ = ∑ y ∈ Finset.range l, RL y * RL (Indexed.addIdx L y (Indexed.equiv gL)) :=
          Finset.sum_congr rfl fun y hy => by
            have hy' := Finset.mem_range.1 hy
            obtain ⟨b, rfl⟩ := hsurjL y hy'
            rw [← hRLlab _ hy', ← Indexed.equiv_add, ← hRLlab _ (Indexed.equiv _).isLt]
      _ = 0 := by rw [hRcorr]; simp [hg0]
  -- the weighted square sums
  have hsq0 : ∑ y ∈ Finset.range l, RL y * RL y = n := by
    have h0 := hRcorr 0
    simp only [ite_true] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨b, rfl⟩ := hsurjL y (Finset.mem_range.1 hy)
    rw [← Indexed.equiv_add, add_zero]
  have hRw : (List.zipWith (fun z ρ => z * ρ * ρ)
      (rs.map fun r => (countTo (fun y => lab y == r) l : ℤ)) (rs.map RL)).sum = n := by
    rw [List.zipWith_map, List.zipWith_self]
    simp only [mul_assoc]
    rw [sum_count_mul hrsnd hmem fun r => RL r * RL r, ← hsq0]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [← hRLlab y (Finset.mem_range.1 hy)]
  have hFlen : ∀ r, (F r).length = m := fun r => by simp [F]
  have hFbox : ∀ r, ∀ y ∈ F r, |y| ≤ c := fun r y hy => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
    exact hfbox _
  have hleafR := rGo_sound _ [] 0 hr (rs.map RL) (by simp)
    (fun ρ hρ => by
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hρ
      have := abs_sum_le (F r) (hFbox r)
      rwa [hFlen] at this)
    (fun z hz => by
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hz
      positivity)
    (by rw [zero_add]; exact hRw)
  simp only [List.reverse_nil, List.nil_append, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_false] at hleafR
  rcases hleafR with ⟨W', hW', hne⟩ | hgo
  · exact absurd (hRall W' hW') (by simpa using hne)
  -- the inner search
  have hblocks : List.zipWith (fun z ρ => (z, m, ρ))
      (rs.map fun r => (countTo (fun y => lab y == r) l : ℤ)) (rs.map RL) =
      rs.map fun r => ((countTo (fun y => lab y == r) l : ℤ), m, (F r).sum) := by
    rw [List.zipWith_map, List.zipWith_self]
  rw [hblocks] at hgo
  obtain ⟨hfits, hwsum⟩ := fits_flatMap F hFlen hFbox
    (fun r => (countTo (fun y => lab y == r) l : ℤ)) rs
  have hsqF : ∀ r, sqSum (F r) = ∑ j ∈ Finset.range m, fH (r * m + j) * fH (r * m + j) :=
    fun r => by simp only [sqSum, F, List.map_map, Function.comp_def, list_sum_range]
  have hwn : wsum (rs.map fun r => ((countTo (fun y => lab y == r) l : ℤ), m, (F r).sum))
      (rs.flatMap F) = n := by
    rw [hwsum, sum_count_mul hrsnd hmem fun r => sqSum (F r)]
    have h0 := hcorr 0
    simp only [ite_true] at h0
    rw [← h0, Fintype.sum_prod_type, ← sum_equiv (G := L) fun i => sqSum (F (lab i))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hFlab _ (Indexed.equiv b).isLt, hsqF, ← sum_equiv (G := K)
      fun j => fH (Indexed.equiv b * m + j) * fH (Indexed.equiv b * m + j)]
    simp only [hfH2, add_zero]
  have hgo' := go_sound hc _ _ _ _ hgo (rs.flatMap F) hfits (fun b hb => by
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hb
      positivity) hwn.symm
  simp only [List.append_nil, List.reverse_reverse, leafKilled, List.any_eq_true, List.mem_map,
    bne_iff_ne, ne_eq] at hgo'
  obtain ⟨_, ⟨g, hgm, rfl⟩, hne⟩ := hgo'
  simp only [List.mem_filter, List.mem_range, bne_iff_ne, ne_eq] at hgm
  obtain ⟨gz, rfl⟩ : ∃ gz : L × K, (Indexed.equiv gz : ℕ) = g :=
    ⟨Indexed.equiv.symm ⟨g, hgm.1⟩, by simp⟩
  have hgz0 : gz ≠ 0 := fun h0 => hgm.2 (by rw [h0, Indexed.equiv_zero])
  apply hne
  have hxs : (rs.flatMap fun r => (List.range m).map fun a => r * m + a).map fH =
      rs.flatMap F := by
    rw [List.map_flatMap]
    simp [F, List.map_map, Function.comp_def]
  rw [← hxs]
  have hlabH : ∀ y < l * m, lab (y / m) * m + y % m ∈
      rs.flatMap fun r => (List.range m).map fun a => r * m + a := fun y hy => by
    simpa using (allTo_iff _ _).1 hcont y hy
  have haddH : ∀ y < l * m, Indexed.addIdx (L × K) y (Indexed.equiv gz) < l * m := fun y hy => by
    obtain ⟨z, rfl⟩ : ∃ z : L × K, (Indexed.equiv z : ℕ) = y :=
      ⟨Indexed.equiv.symm ⟨y, hy⟩, by simp⟩
    rw [← Indexed.equiv_add]
    exact (Indexed.equiv _).isLt
  have hfl : ∀ y < l * m, fH (lab (y / m) * m + y % m) = fH y := fun y hy => by
    have hi : y / m < l := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hy)
    have hj : y % m < m := Nat.mod_lt _ hmpos
    have hy' : y / m * m + y % m = y := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod y m
    rw [← (hcols _ hj _ hi).2.2, hy']
  rw [corrW_weights hnd hlabH (fun y hy => hlabH _ (haddH y hy)) fH]
  calc _ = ∑ y ∈ Finset.range (l * m), fH y * fH (Indexed.addIdx (L × K) y (Indexed.equiv gz)) :=
        Finset.sum_congr rfl fun y hy => by
          have hy' := Finset.mem_range.1 hy
          rw [hfl y hy', hfl _ (haddH y hy')]
    _ = ∑ z, W z * W (z + gz) := by
        rw [← hv, ← sum_equiv (G := L × K)
          fun y => fH y * fH (Indexed.addIdx (L × K) y (Indexed.equiv gz))]
        simp only [← Indexed.equiv_add, hfH]
    _ = 0 := by rw [hcorr]; simp [hgz0]

end Check

end IndexQSplit

end SignedDifferenceSets
