module

public import SignedDifferenceSets.SelfConjValue
public import SignedDifferenceSets.CyclicSearch
public import SignedDifferenceSets.Square

/-!
# Quotient images in the self-conjugate class, as a kernel search (H132, H141)

`D` an SDS on `G`, `π : G →+ Q` onto with fibres of `w`, `Y = contract π D`, `Q` numbered by
`Indexed`. A class is a table `tab` of a homomorphism `ψ : Q →+ ZMod d` (`HomOK`, `psiHom`);
its vector is the convolution `tv c Y x = ∑_q Y q · c_d(ψ (x − q))`, `c_d` the Ramanujan table
`ct` (`cTab`, `ram d 0`). By linearity it is the primitive part of the coset sums along `ψ ∘ π`
(`prim_csum`), so the value lemma (`SelfConjValue.exists_prim_eq_ram`) makes it
`ε m c_d(ψ x − i)` for every self-conjugate class (`DecompTD n d (d − 1)`). Translations of `D`
move the indices `i`; witnesses in the certificate (`witOK`) normalise them class by class to the
listed `reps` (`exists_norm`), so the true vectors lie in the listed candidates (`cands`).

Fourier inversion without characters: for classes `S` the kernel checks
`b(g) = 1 + ∑_{c ∈ S} c_d(ψ_c g) ∈ {0, M}` at every `g` (`chkStatic`); then
`s + ∑_{c ∈ S} tv c Y x = M ∑_{b(x − q) = M} Y q` (`sum_add_tv`), so `M` divides it and its size
is at most `M w #{b = M}`. With all classes `b = N [g = 0]` (`finalOK`) it is `N Y(x)`; the leaf
tests `∑ |Y| ≤ k` and that at most `v − k` cosets have `w − Y` odd (each holds a zero of `D`).
`go` runs over the candidates class by class with these checks; `not_hasSDS_of_imageSearch`.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace ImageSearch

open CyclicSpectrum SelfConjValue

/-! ### The Ramanujan table as the kernel computes it -/

/-- `primV` with a fuel bound, over the listed proper divisors. -/
def primL (pv : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | fuel + 1, d => d * pv d - ((CyclicSearch.properDivsL d).map (primL pv fuel)).sum

theorem primL_eq (pv : ℕ → ℤ) : ∀ fuel d, d ≤ fuel → primL pv fuel d = primV pv d
  | 0, d, h => by
    obtain rfl : d = 0 := by omega
    rw [primV_eq]
    simp [primL]
  | fuel + 1, d, h => by
    rw [primL, primV_eq, CyclicSearch.sum_properDivsL]
    congr 1
    exact Finset.sum_congr rfl fun e he => primL_eq pv fuel e (by
      have := (Nat.mem_properDivisors.1 he).2
      omega)

/-- `c_d(z)`. -/
def ramZ (d z : ℕ) : ℤ := primL (fun e => if z % e = 0 then 1 else 0) d d

/-- `c_d(0), …, c_d(d − 1)`. -/
def cTab (d : ℕ) : List ℤ := (List.range d).map (ramZ d)

theorem sum_range_dvd (n' q : ℕ) [NeZero n'] :
    ∑ w ∈ Finset.range n', (if n' ∣ q + w then (1 : ℤ) else 0) = 1 := by
  set w0 := (-(q : ZMod n')).val with hw0
  rw [Finset.sum_eq_single_of_mem w0 (Finset.mem_range.2 (ZMod.val_lt _))]
  · split_ifs with h
    · rfl
    · exact absurd ((ZMod.natCast_eq_zero_iff _ _).1 (by
        push_cast
        rw [hw0, ZMod.natCast_zmod_val]
        ring)) h
  · intro w hw hne
    split_ifs with hdvd
    · exfalso
      apply hne
      have h1 : ((q + w : ℕ) : ZMod n') = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
      push_cast at h1
      have h2 : (w : ZMod n') = -(q : ZMod n') := by linear_combination h1
      rw [hw0, ← h2, ZMod.val_cast_of_lt (Finset.mem_range.1 hw)]
    · rfl

theorem per_delta_zero {d e : ℕ} [NeZero d] (he : e ∣ d) (y : ZMod d) :
    per e (delta (0 : ZMod d)) y = if y.val % e = 0 then 1 else 0 := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨n', hn'⟩ := he
  have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hn0 : 0 < n' := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have : NeZero n' := ⟨hn0.ne'⟩
  have hdiv : d / e = n' := by rw [hn', Nat.mul_div_cancel_left n' he0]
  have hterm : ∀ w : ℕ, delta (0 : ZMod d) (y + ((e * w : ℕ) : ZMod d)) =
      if d ∣ y.val + e * w then 1 else 0 := by
    intro w
    unfold delta
    have h1 : y + ((e * w : ℕ) : ZMod d) = ((y.val + e * w : ℕ) : ZMod d) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [h1]
    simp only [ZMod.natCast_eq_zero_iff]
  unfold per
  rw [hdiv]
  simp only [hterm]
  split_ifs with hy
  · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hy
    have h2 : ∀ w, (d ∣ y.val + e * w ↔ n' ∣ q + w) := fun w => by
      rw [hq, hn', ← mul_add]
      exact Nat.mul_dvd_mul_iff_left he0
    simp only [h2]
    exact sum_range_dvd n' q
  · refine Finset.sum_eq_zero fun w _ => ?_
    split_ifs with h
    · exfalso
      exact hy (Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_left (dvd_mul_right e w)).1
        (dvd_trans ⟨n', hn'⟩ h)))
    · rfl

theorem ram_zero_eq {d : ℕ} [NeZero d] (y : ZMod d) : ram d 0 y = ramZ d y.val := by
  unfold ram prim ramZ
  rw [primL_eq _ d d le_rfl]
  exact primV_congr (NeZero.ne d) fun e he => per_delta_zero (Nat.dvd_of_mem_divisors he) y

theorem ram_eq {d : ℕ} [NeZero d] (i y : ZMod d) : ram d i y = ram d 0 (y - i) := by
  have h : delta i = fun x => delta (0 : ZMod d) (x + -i) := funext fun x => by
    unfold delta
    simp only [add_neg_eq_zero]
  unfold ram
  rw [h, prim_translate, sub_eq_add_neg]

theorem ram_add {d : ℕ} [NeZero d] (i y a : ZMod d) : ram d i (y + a) = ram d (i - a) y := by
  rw [ram_eq i (y + a), ram_eq (i - a) y]
  congr 1
  ring

theorem cTab_getD {d z : ℕ} (hz : z < d) : (cTab d).getD z 0 = ramZ d z :=
  CyclicSearch.getD_map_range _ hz

/-! ### Linearity: the primitive part as a convolution -/

theorem primV_sum {ι : Type*} (s : Finset ι) (c : ι → ℤ) (pv : ι → ℕ → ℤ) (d : ℕ) :
    primV (fun e => ∑ j ∈ s, c j * pv j e) d = ∑ j ∈ s, c j * primV (pv j) d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  rw [primV_eq, Finset.sum_congr rfl fun e he => ih e (Nat.mem_properDivisors.1 he).2]
  have h2 : ∀ j ∈ s, c j * primV (pv j) d =
      d * (c j * pv j d) - ∑ e ∈ d.properDivisors, c j * primV (pv j) e := fun j _ => by
    rw [primV_eq, mul_sub, Finset.mul_sum]
    ring
  rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, Finset.sum_comm (s := s),
    ← Finset.mul_sum]

theorem sum_mul_delta {v : ℕ} [NeZero v] (f : ZMod v → ℤ) (x : ZMod v) :
    ∑ z, f z * delta z x = f x := by
  unfold delta
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

theorem per_eq_sum {v : ℕ} [NeZero v] (e : ℕ) (f : ZMod v → ℤ) (w : ZMod v) :
    per e f w = ∑ z, f z * per e (delta z) w := by
  unfold per
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => (sum_mul_delta f _).symm

theorem prim_eq_sum {v : ℕ} [NeZero v] (f : ZMod v → ℤ) (d : ℕ) (w : ZMod v) :
    prim f d w = ∑ z, f z * prim (delta z) d w := by
  unfold prim
  rw [show (fun e => per e f w) = fun e => ∑ z, f z * per e (delta z) w from
    funext fun e => per_eq_sum e f w]
  exact primV_sum Finset.univ f (fun z e => per e (delta z) w) d

/-- The primitive part of the coset sums along `ψ` is the convolution with `c_d ∘ ψ`. -/
theorem prim_csum {Q : Type*} [AddCommGroup Q] [Fintype Q] {d : ℕ} [NeZero d]
    (ψ : Q →+ ZMod d) (Y : Q → ℤ) (x : Q) :
    prim (csum ψ Y) d (ψ x) = ∑ q, Y q * ram d 0 (ψ (x - q)) := by
  classical
  rw [prim_eq_sum]
  have h : ∀ z, csum ψ Y z * prim (delta z) d (ψ x) =
      ∑ q ∈ Finset.univ.filter (fun q => ψ q = z), Y q * ram d 0 (ψ (x - q)) := by
    intro z
    unfold csum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hz := (Finset.mem_filter.1 hq).2
    rw [map_sub, ← hz, show prim (delta (ψ q)) d (ψ x) = ram d (ψ q) (ψ x) from rfl, ram_eq]
  rw [Finset.sum_congr rfl fun z _ => h z, Finset.sum_fiberwise]

/-! ### Classes from tables -/

variable {Q : Type*} [AddCommGroup Q] [Indexed Q]

/-- The point numbered `j` (`0` past the end). -/
def pt (j : ℕ) : Q := if h : j < Indexed.size Q then Indexed.equiv.symm ⟨j, h⟩ else 0

theorem idx_pt {j : ℕ} (hj : j < Indexed.size Q) : (Indexed.equiv (pt j : Q) : ℕ) = j := by
  simp [pt, hj]

theorem pt_idx (q : Q) : pt (Indexed.equiv q : ℕ) = q := by
  simp [pt, (Indexed.equiv q).isLt]

/-- `ψ q` read off the table. -/
def psiN (tab : List ℕ) (q : Q) : ℕ := tab.getD (Indexed.equiv q) 0

/-- `tab` lists a homomorphism to `ZMod d` on the numbered points. -/
def HomOK (N d : ℕ) (add : ℕ → ℕ → ℕ) (tab : List ℕ) : Bool :=
  tab.length == N && tab.all (· < d) &&
    allTo (fun a => allTo (fun b => tab.getD (add a b) 0 == (tab.getD a 0 + tab.getD b 0) % d) N) N

theorem homOK_spec {N d : ℕ} {add : ℕ → ℕ → ℕ} {tab : List ℕ} (h : HomOK N d add tab = true) :
    tab.length = N ∧ (∀ x ∈ tab, x < d) ∧
      ∀ a < N, ∀ b < N, tab.getD (add a b) 0 = (tab.getD a 0 + tab.getD b 0) % d := by
  simp only [HomOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    allTo_iff] at h
  exact ⟨h.1.1, h.1.2, fun a ha b hb => h.2 a ha b hb⟩

theorem psiN_lt {d : ℕ} {tab : List ℕ}
    (h : HomOK (Indexed.size Q) d (Indexed.addIdx Q) tab = true) (q : Q) : psiN tab q < d := by
  obtain ⟨hl, hlt, -⟩ := homOK_spec h
  unfold psiN
  have hi : (Indexed.equiv q : ℕ) < tab.length := by
    rw [hl]
    exact (Indexed.equiv q).isLt
  rw [List.getD_eq_getElem tab 0 hi]
  exact hlt _ (List.getElem_mem hi)

theorem psiN_add {d : ℕ} {tab : List ℕ}
    (h : HomOK (Indexed.size Q) d (Indexed.addIdx Q) tab = true) (a b : Q) :
    psiN tab (a + b) = (psiN tab a + psiN tab b) % d := by
  obtain ⟨-, -, hadd⟩ := homOK_spec h
  unfold psiN
  rw [Indexed.equiv_add]
  exact hadd _ (Indexed.equiv a).isLt _ (Indexed.equiv b).isLt

/-- The homomorphism a table lists. -/
def psiHom (d : ℕ) (tab : List ℕ) (h : HomOK (Indexed.size Q) d (Indexed.addIdx Q) tab = true) :
    Q →+ ZMod d :=
  AddMonoidHom.mk' (fun q => (psiN tab q : ZMod d)) fun a b => by
    rw [psiN_add h, ZMod.natCast_mod, Nat.cast_add]

theorem psiHom_apply {d : ℕ} {tab : List ℕ}
    (h : HomOK (Indexed.size Q) d (Indexed.addIdx Q) tab = true) (q : Q) :
    psiHom d tab h q = (psiN tab q : ZMod d) := rfl

theorem psiHom_surjective {d : ℕ} [NeZero d] {tab : List ℕ}
    (h : HomOK (Indexed.size Q) d (Indexed.addIdx Q) tab = true) {one : ℕ}
    (hone : one < Indexed.size Q) (h1 : tab.getD one 0 = 1) :
    Function.Surjective (psiHom d tab h) := by
  intro z
  refine ⟨z.val • (pt one : Q), ?_⟩
  rw [map_nsmul, psiHom_apply, psiN, idx_pt hone, h1, Nat.cast_one, nsmul_eq_mul, mul_one,
    ZMod.natCast_zmod_val]

/-! ### The search -/

/-- A check: the stack positions `sub` (`0` the latest class), modulus `M`, bound `B` on the
quotient; tested at every point. -/
structure Chk where
  sub : List ℕ
  M : ℕ
  B : ℕ
deriving Inhabited

/-- Pointwise sum, the shorter list padded with zeros. -/
def addL : List ℤ → List ℤ → List ℤ
  | a :: as, b :: bs => (a + b) :: addL as bs
  | as, [] => as
  | [], bs => bs

/-- `s + ∑_{j ∈ sub} st[j]` on the points `0, …, N − 1`. -/
def sumCols (st : List (List ℤ)) (sub : List ℕ) (s : ℤ) (N : ℕ) : List ℤ :=
  sub.foldl (fun acc j => addL acc (st.getD j [])) (List.replicate N s)

/-- `∑_{j ∈ sub} st[j][x]`. -/
def colSum (st : List (List ℤ)) (sub : List ℕ) (x : ℕ) : ℤ :=
  (sub.map fun j => (st.getD j []).getD x 0).sum

/-- `M ∣ v` and `|v| ≤ M B`. -/
def okVal (M B : ℕ) (v : ℤ) : Bool := v % (M : ℤ) == 0 && decide (v.natAbs ≤ M * B)

/-- `okVal` of `s + ∑ vs` at the points `0, …, n − 1`, stopping at the first failure. -/
def colOK (M B : ℕ) (s : ℤ) : ℕ → List (List ℤ) → Bool
  | 0, _ => true
  | n + 1, vs => okVal M B (s + (vs.map fun v => v.headD 0).sum) && colOK M B s n (vs.map List.tail)

def chkOK (s : ℤ) (N : ℕ) (st : List (List ℤ)) (c : Chk) : Bool :=
  colOK c.M c.B s N (c.sub.map fun j => st.getD j [])

/-- The leaf: `F = N Y`; `∑ |Y| ≤ k` and at most `vk` points with `w − Y` odd. -/
def leafOK (N w k vk : ℕ) (Fl : List ℤ) : Bool :=
  decide ((Fl.map fun f => |f / (N : ℤ)|).sum ≤ k) &&
    decide ((Fl.filter fun f => ((w : ℤ) - f / N) % 2 != 0).length ≤ vk)

/-- The search over the classes' candidates; `true` when no path passes. -/
def go (s : ℤ) (N w k vk : ℕ) (all : List ℕ) :
    List (List (List ℤ) × List Chk) → List (List ℤ) → Bool
  | [], st => !leafOK N w k vk (sumCols st all s N)
  | (cands, chks) :: rest, st =>
    cands.all fun V => !(chks.all (chkOK s N (V :: st))) || go s N w k vk all rest (V :: st)

/-- A path through the search that passes every check and the leaf. -/
def Passes (s : ℤ) (N w k vk : ℕ) (all : List ℕ) :
    List (List (List ℤ) × List Chk) → List (List ℤ) → List (List ℤ) → Prop
  | [], st, [] => leafOK N w k vk (sumCols st all s N) = true
  | (cands, chks) :: rest, st, V :: Vs =>
    V ∈ cands ∧ chks.all (chkOK s N (V :: st)) = true ∧ Passes s N w k vk all rest (V :: st) Vs
  | _, _, _ => False

theorem go_eq_false {s : ℤ} {N w k vk : ℕ} {all : List ℕ} :
    ∀ rest st Vs, Passes s N w k vk all rest st Vs → go s N w k vk all rest st = false
  | [], st, [], h => by
    simp only [Passes] at h
    simp [go, h]
  | (cands, chks) :: rest, st, V :: Vs, h => by
    obtain ⟨hV, hc, hp⟩ := h
    rw [go]
    by_contra hne
    have h1 := (List.all_eq_true.1 (Bool.not_eq_false _ ▸ hne)) V hV
    rw [hc, go_eq_false rest (V :: st) Vs hp] at h1
    simp at h1
  | [], _, _ :: _, h => by simp [Passes] at h
  | _ :: _, _, [], h => by simp [Passes] at h

theorem getD_addL : ∀ (a b : List ℤ) (x : ℕ), (addL a b).getD x 0 = a.getD x 0 + b.getD x 0
  | _ :: _, _ :: _, 0 => by simp [addL]
  | _ :: as, _ :: bs, x + 1 => getD_addL as bs x
  | [], [], x => by simp [addL]
  | _ :: _, [], x => by simp [addL]
  | [], _ :: _, x => by simp [addL]

theorem length_addL : ∀ (a b : List ℤ), (addL a b).length = max a.length b.length
  | _ :: as, _ :: bs => by simp [addL, length_addL as bs, Nat.succ_max_succ]
  | [], [] => rfl
  | _ :: _, [] => by simp [addL]
  | [], _ :: _ => by simp [addL]

theorem foldl_addL (st : List (List ℤ)) {N : ℕ} :
    ∀ (sub : List ℕ) (acc : List ℤ), acc.length = N → (∀ j ∈ sub, (st.getD j []).length ≤ N) →
      sub.foldl (fun acc j => addL acc (st.getD j [])) acc =
        (List.range N).map fun x => acc.getD x 0 + colSum st sub x
  | [], acc, hl, _ => by
    simp only [List.foldl_nil, colSum, List.map_nil, List.sum_nil, add_zero]
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem acc 0 h1]
  | j :: sub, acc, hl, h => by
    have hl' : (addL acc (st.getD j [])).length = N := by
      rw [length_addL, hl]
      exact max_eq_left (h j List.mem_cons_self)
    rw [List.foldl_cons,
      foldl_addL st sub _ hl' fun j' hj' => h j' (List.mem_cons_of_mem _ hj')]
    refine List.map_congr_left fun x _ => ?_
    rw [getD_addL]
    simp only [colSum, List.map_cons, List.sum_cons]
    ring

theorem sumCols_eq (st : List (List ℤ)) (sub : List ℕ) (s : ℤ) (N : ℕ)
    (h : ∀ j ∈ sub, (st.getD j []).length ≤ N) :
    sumCols st sub s N = (List.range N).map fun x => s + colSum st sub x := by
  rw [sumCols, foldl_addL st sub _ (List.length_replicate) h]
  refine List.map_congr_left fun x hx => ?_
  rw [List.getD_eq_getElem (List.replicate N s) 0 (by simpa using List.mem_range.1 hx),
    List.getElem_replicate]

theorem colOK_of {M B : ℕ} {s : ℤ} : ∀ (n : ℕ) (vs : List (List ℤ)),
    (∀ x < n, okVal M B (s + (vs.map fun v => v.getD x 0).sum) = true) → colOK M B s n vs = true
  | 0, _, _ => rfl
  | n + 1, vs, h => by
    have h0 := h 0 (Nat.succ_pos n)
    have hv : (vs.map fun v => v.headD 0) = vs.map fun v => v.getD 0 0 :=
      List.map_congr_left fun v _ => by cases v <;> rfl
    rw [colOK, hv, h0, Bool.true_and]
    refine colOK_of n _ fun x hx => ?_
    have hx' := h (x + 1) (by omega)
    rwa [List.map_map, show ((fun v : List ℤ => v.getD x 0) ∘ List.tail) =
      fun v : List ℤ => v.getD (x + 1) 0 from funext fun v => by cases v <;> simp]

theorem chkOK_of {s : ℤ} {N : ℕ} {st : List (List ℤ)} {c : Chk}
    (h : ∀ x < N, okVal c.M c.B (s + colSum st c.sub x) = true) : chkOK s N st c = true := by
  refine colOK_of N _ fun x hx => ?_
  rw [List.map_map]
  exact h x hx

/-! ### The search on natural numbers

The kernel runs the search on natural numbers: every candidate entry shifted by `K`, the sum by
`Ks`, so that a check of `v = s + ∑ V` reads `u = v + Ks + |sub| K` (`okValN`), with `Nat.add`,
`Nat.mod` and `Nat.ble` only. `go_of_goN`: it passes exactly when the search on integers does. -/

/-- `e + K` as a natural number, entry by entry. -/
def shiftV (K : ℕ) (V : List ℤ) : List ℕ := V.map fun e : ℤ => (e + (K : ℤ)).toNat

/-- `∑`, by `Nat.add`. -/
def sumN : List ℕ → ℕ
  | [] => 0
  | a :: as => Nat.add a (sumN as)

/-- `okVal` of `v`, read from `u = v + C`. -/
def okValN (M B C u : ℕ) : Bool :=
  Nat.beq (Nat.mod u M) (Nat.mod C M) && Nat.ble (Nat.sub C (Nat.mul M B)) u &&
    Nat.ble u (Nat.add C (Nat.mul M B))

/-- `okValN` of `s' + ∑ vs` at the points `0, …, n − 1`, stopping at the first failure. -/
def colOKN (M B C s' : ℕ) : ℕ → List (List ℕ) → Bool
  | 0, _ => true
  | n + 1, vs => okValN M B C (Nat.add s' (sumN (vs.map fun v => v.headD 0))) &&
      colOKN M B C s' n (vs.map List.tail)

/-- A check on the shifted stack (`sN = s + Ks`; past the stack, `K` everywhere). -/
def chkOKN (sN Ks K N : ℕ) (st : List (List ℕ)) (c : Chk) : Bool :=
  colOKN c.M c.B (Ks + c.sub.length * K) sN N (c.sub.map fun j => st.getD j (List.replicate N K))

/-- `go` on the shifted candidates. -/
def goN (sN Ks K N w k vk : ℕ) (all : List ℕ) :
    List (List (List ℕ) × List Chk) → List (List ℕ) → Bool
  | [], st => !leafOK N w k vk ((List.range N).map fun x =>
      ((sN + sumN ((all.map fun j => st.getD j (List.replicate N K)).map fun v => v.getD x 0) :
        ℕ) : ℤ) - ((Ks + all.length * K : ℕ) : ℤ))
  | (cands, chks) :: rest, st =>
    cands.all fun V => !(chks.all (chkOKN sN Ks K N (V :: st))) ||
      goN sN Ks K N w k vk all rest (V :: st)

theorem sumN_eq : ∀ l : List ℕ, sumN l = l.sum
  | [] => rfl
  | a :: as => by rw [sumN, sumN_eq as, List.sum_cons]; rfl

theorem getD_tail {α : Type*} (l : List α) (x : ℕ) (d : α) :
    l.tail.getD x d = l.getD (x + 1) d := by
  cases l <;> simp

theorem headD_eq_getD {α : Type*} (l : List α) (d : α) : l.headD d = l.getD 0 d := by
  cases l <;> rfl

theorem colOK_spec {M B : ℕ} {s : ℤ} : ∀ (n : ℕ) (vs : List (List ℤ)), colOK M B s n vs = true →
    ∀ x < n, okVal M B (s + (vs.map fun v => v.getD x 0).sum) = true
  | 0, _, _, x, hx => absurd hx (Nat.not_lt_zero x)
  | n + 1, vs, h, x, hx => by
    simp only [colOK, Bool.and_eq_true] at h
    rcases x with _ | x
    · have hv : (vs.map fun v => v.headD 0) = vs.map fun v => v.getD 0 0 :=
        List.map_congr_left fun v _ => headD_eq_getD v 0
      rw [hv] at h
      exact h.1
    · have := colOK_spec n _ h.2 x (by omega)
      rwa [List.map_map, show ((fun v : List ℤ => v.getD x 0) ∘ List.tail) =
        fun v : List ℤ => v.getD (x + 1) 0 from funext fun v => getD_tail v x 0] at this

theorem colOKN_of {M B C s' : ℕ} : ∀ (n : ℕ) (vs : List (List ℕ)),
    (∀ x < n, okValN M B C (s' + sumN (vs.map fun v => v.getD x 0)) = true) →
      colOKN M B C s' n vs = true
  | 0, _, _ => rfl
  | n + 1, vs, h => by
    have h0 := h 0 (Nat.succ_pos n)
    have hv : (vs.map fun v => v.headD 0) = vs.map fun v => v.getD 0 0 :=
      List.map_congr_left fun v _ => headD_eq_getD v 0
    rw [colOKN, hv]
    refine Bool.and_eq_true_iff.2 ⟨h0, colOKN_of n _ fun x hx => ?_⟩
    have hx' := h (x + 1) (by omega)
    rwa [List.map_map, show ((fun v : List ℕ => v.getD x 0) ∘ List.tail) =
      fun v : List ℕ => v.getD (x + 1) 0 from funext fun v => getD_tail v x 0]

/-- `okValN` reads `okVal` off `u = v + C`. -/
theorem okValN_eq {M B C u : ℕ} {v : ℤ} (h : (u : ℤ) = v + C) : okValN M B C u = okVal M B v := by
  have h1 : u % M = C % M ↔ v % (M : ℤ) = 0 := by
    rw [← Int.natCast_inj, Int.natCast_mod, Int.natCast_mod, Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show (u : ℤ) - C = v by rw [h]; ring]
  have h2 : (C - M * B ≤ u ∧ u ≤ C + M * B) ↔ v.natAbs ≤ M * B := by
    rw [show v.natAbs ≤ M * B ↔ |v| ≤ ((M * B : ℕ) : ℤ) by
      rw [← Int.natCast_natAbs, Int.ofNat_le], abs_le]
    generalize M * B = P at *
    constructor
    · rintro ⟨h3, h4⟩
      constructor <;> omega
    · rintro ⟨h3, h4⟩
      constructor <;> omega
  unfold okValN okVal
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, beq_iff_eq, decide_eq_true_eq]
  change (u % M = C % M ∧ C - M * B ≤ u) ∧ u ≤ C + M * B ↔ _
  rw [and_assoc, h1, h2]

theorem shift_point {K N : ℕ} {st : List (List ℤ)} (hst : ∀ V ∈ st, V.length = N ∧
    ∀ e ∈ V, -(K : ℤ) ≤ e) {x : ℕ} (hx : x < N) :
    ∀ sub : List ℕ, ((sumN ((sub.map fun j => (st.map (shiftV K)).getD j (List.replicate N K)).map
      fun v => v.getD x 0) : ℕ) : ℤ) = colSum st sub x + sub.length * K
  | [] => by simp [sumN, colSum]
  | j :: sub => by
    rw [List.map_cons, List.map_cons, sumN, Nat.add_eq, Nat.cast_add, shift_point hst hx sub]
    simp only [colSum, List.map_cons, List.sum_cons, List.length_cons]
    by_cases hj : j < st.length
    · have hV := hst _ (List.getElem_mem hj)
      have hxj : x < st[j].length := by omega
      rw [List.getD_eq_getElem (st.map (shiftV K)) _ (by simpa using hj), List.getElem_map,
        List.getD_eq_getElem st [] hj, shiftV,
        List.getD_eq_getElem (st[j].map fun e : ℤ => (e + (K : ℤ)).toNat) 0 (by simpa using hxj),
        List.getElem_map, List.getD_eq_getElem st[j] 0 hxj]
      have he := hV.2 _ (List.getElem_mem hxj)
      rw [Int.toNat_of_nonneg (by omega)]
      push_cast
      ring
    · rw [List.getD_eq_default (st.map (shiftV K)) (List.replicate N K) (by simpa using hj),
        List.getD_eq_default st [] (by omega),
        List.getD_eq_getElem _ 0 (by simpa using hx), List.getElem_replicate]
      simp only [List.getD_nil]
      push_cast
      ring

/-- A check passing on the integers passes on the shifted stack. -/
theorem chkOKN_of {s : ℤ} {sN Ks K N : ℕ} (hs : (sN : ℤ) = s + Ks) {st : List (List ℤ)}
    (hst : ∀ V ∈ st, V.length = N ∧ ∀ e ∈ V, -(K : ℤ) ≤ e) {c : Chk}
    (h : chkOK s N st c = true) : chkOKN sN Ks K N (st.map (shiftV K)) c = true := by
  have h1 := colOK_spec N _ h
  refine colOKN_of N _ fun x hx => ?_
  rw [okValN_eq (v := s + colSum st c.sub x)]
  · have := h1 x hx
    rwa [List.map_map] at this
  · push_cast
    rw [shift_point hst hx, hs]
    ring

theorem leafList {s : ℤ} {sN Ks K N : ℕ} (hs : (sN : ℤ) = s + Ks) {st : List (List ℤ)}
    (hst : ∀ V ∈ st, V.length = N ∧ ∀ e ∈ V, -(K : ℤ) ≤ e) (all : List ℕ) :
    ((List.range N).map fun x =>
      ((sN + sumN ((all.map fun j => (st.map (shiftV K)).getD j (List.replicate N K)).map
        fun v => v.getD x 0) : ℕ) : ℤ) - ((Ks + all.length * K : ℕ) : ℤ)) =
      sumCols st all s N := by
  have hl : ∀ j ∈ all, (st.getD j []).length ≤ N := fun j _ => by
    by_cases hj : j < st.length
    · rw [List.getD_eq_getElem st [] hj, (hst _ (List.getElem_mem hj)).1]
    · rw [List.getD_eq_default st [] (by omega)]
      simp
  rw [sumCols_eq st all s N hl]
  refine List.map_congr_left fun x hx => ?_
  push_cast
  rw [shift_point hst (List.mem_range.1 hx), hs]
  ring

/-- The search on the shifted candidates passes exactly when the search on integers does. -/
theorem go_of_goN {s : ℤ} {sN Ks K N w k vk : ℕ} (hs : (sN : ℤ) = s + Ks) {all : List ℕ} :
    ∀ (R : List (List (List ℤ) × List Chk)) (st : List (List ℤ)),
      (∀ p ∈ R, ∀ V ∈ p.1, V.length = N ∧ ∀ e ∈ V, -(K : ℤ) ≤ e) →
      (∀ V ∈ st, V.length = N ∧ ∀ e ∈ V, -(K : ℤ) ≤ e) →
      goN sN Ks K N w k vk all (R.map fun p => (p.1.map (shiftV K), p.2)) (st.map (shiftV K)) =
        true → go s N w k vk all R st = true
  | [], st, _, hst, h => by
    rw [List.map_nil, goN, leafList hs hst] at h
    rw [go]
    exact h
  | (cands, chks) :: rest, st, hR, hst, h => by
    rw [List.map_cons, goN, List.all_map, List.all_eq_true] at h
    rw [go, List.all_eq_true]
    intro V hV
    have hV' := hR _ List.mem_cons_self V hV
    have hst' : ∀ V' ∈ V :: st, V'.length = N ∧ ∀ e ∈ V', -(K : ℤ) ≤ e := by
      intro V' hV''
      rcases List.mem_cons.1 hV'' with rfl | hV''
      · exact hV'
      · exact hst V' hV''
    have h1 := h V hV
    simp only [Function.comp_apply] at h1
    by_cases hc : chks.all (chkOK s N (V :: st)) = true
    · have hcN : chks.all (chkOKN sN Ks K N (shiftV K V :: st.map (shiftV K))) = true := by
        rw [List.all_eq_true] at hc ⊢
        intro ch hch
        exact chkOKN_of hs hst' (hc ch hch)
      rw [hcN, Bool.not_true, Bool.false_or] at h1
      rw [hc, Bool.not_true, Bool.false_or]
      exact go_of_goN hs rest (V :: st) (fun p hp => hR p (List.mem_cons_of_mem _ hp)) hst' h1
    · rw [Bool.not_eq_true] at hc
      rw [hc]
      rfl

/-! ### Splitting the search into separate kernel checks -/

/-- The stack reached by the candidate numbers `path` (latest first) through the lists `CL`. -/
def stackAt (CL : List (List (List ℕ))) : List ℕ → List (List ℕ)
  | [] => []
  | i :: path => (CL.getD path.length []).getD i [] :: stackAt CL path

/-- `f` holds at every entry, numbered from `i`. -/
def allIdx (f : List ℕ → ℕ → Bool) : List (List ℕ) → ℕ → Bool
  | [], _ => true
  | V :: Vs, i => f V i && allIdx f Vs (i + 1)

theorem allIdx_spec {f : List ℕ → ℕ → Bool} :
    ∀ (l : List (List ℕ)) (i : ℕ), allIdx f l i = true → ∀ j (hj : j < l.length),
      f l[j] (i + j) = true
  | [], _, _, j, hj => absurd hj (by simp)
  | V :: Vs, i, h, j, hj => by
    simp only [allIdx, Bool.and_eq_true] at h
    rcases j with _ | j
    · simpa using h.1
    · have := allIdx_spec Vs (i + 1) h.2 j (by simpa using hj)
      rw [show i + (j + 1) = i + 1 + j by omega]
      simpa using this

/-- `goN`'s top `t` classes; the node with candidate numbers `path` at depth `t` is left to `P`. -/
def goTop (sN Ks K N w k vk : ℕ) (all : List ℕ) (P : List (List ℕ)) :
    ℕ → List (List (List ℕ) × List Chk) → List (List ℕ) → List ℕ → Bool
  | 0, _, _, path => P.contains path
  | _ + 1, [], st, _ => goN sN Ks K N w k vk all [] st
  | t + 1, (cands, chks) :: rest, st, path =>
    allIdx (fun V i => !(chks.all (chkOKN sN Ks K N (V :: st))) ||
      goTop sN Ks K N w k vk all P t rest (V :: st) (i :: path)) cands 0

/-- `goN` from its top levels and the checks of the nodes they leave to `P`. -/
theorem go_of_top {sN Ks K N w k vk : ℕ} {all : List ℕ} {P : List (List ℕ)}
    (R : List (List (List ℕ) × List Chk))
    (hP : ∀ p ∈ P, goN sN Ks K N w k vk all (R.drop p.length) (stackAt (R.map Prod.fst) p) =
      true) :
    ∀ t rest st path, rest = R.drop path.length → st = stackAt (R.map Prod.fst) path →
      goTop sN Ks K N w k vk all P t rest st path = true → goN sN Ks K N w k vk all rest st = true
  | 0, rest, st, path, hr, hs, h => by
    simp only [goTop, List.contains_iff_mem] at h
    rw [hr, hs]
    exact hP path h
  | _ + 1, [], st, _, _, _, h => by simpa [goTop] using h
  | t + 1, (cands, chks) :: rest, st, path, hr, hs, h => by
    simp only [goTop] at h
    simp only [goN, List.all_eq_true]
    intro V hV
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hV
    have h1 := allIdx_spec cands 0 h j hj
    simp only [zero_add, Bool.or_eq_true] at h1 ⊢
    rcases h1 with h1 | h1
    · exact Or.inl h1
    · right
      have hR : R.drop path.length = (cands, chks) :: rest := hr.symm
      have hlen : path.length < R.length := by
        by_contra hc
        rw [List.drop_eq_nil_of_le (by omega)] at hR
        exact List.cons_ne_nil _ _ hR.symm
      have hget : R[path.length] = (cands, chks) := by
        have h2 := congrArg (fun l => l[0]?) hR
        simp only [List.getElem?_drop, add_zero, List.getElem?_cons_zero] at h2
        rw [List.getElem?_eq_getElem hlen] at h2
        exact Option.some.inj h2
      refine go_of_top R hP t rest (cands[j] :: st) (j :: path) ?_ ?_ h1
      · rw [List.length_cons, ← List.drop_drop, hR]
        rfl
      · rw [stackAt, hs]
        congr 1
        rw [List.getD_eq_getElem (R.map Prod.fst) [] (by simpa using hlen), List.getElem_map,
          hget]
        exact (List.getD_eq_getElem cands [] hj).symm

/-! ### The certificate -/

/-- A class: order `d`, table `tab` of `ψ`, a point `one` with `ψ = 1`, the Ramanujan table `ct`,
the signs `sg` searched (`[1]` for even `d`), the indices `reps`, per residue `j < d` a witness
`(rep, g)` normalising index `j` to `rep`, the candidates shifted by `K` (`candsN`), the checks
`chks`. -/
structure Cls where
  d : ℕ
  tab : List ℕ
  one : ℕ
  ct : List ℤ
  sg : List ℤ
  reps : List ℕ
  wit : List (ℕ × ℕ)
  candsN : List (List ℕ)
  chks : List Chk
deriving Inhabited

/-- `ε m c_d(ψ x − i)` on the points. -/
def vecOf (m d : ℕ) (tab : List ℕ) (ct : List ℤ) (ε : ℤ) (i : ℕ) : List ℤ :=
  tab.map fun t => ε * m * ct.getD ((t + d - i) % d) 0

/-- The candidates: `ε m c_d(ψ x − i)` for the signs `sg` and the indices `reps`. -/
def candsOf (m : ℕ) (c : Cls) : List (List ℤ) :=
  c.sg.flatMap fun ε => c.reps.map fun i => vecOf m c.d c.tab c.ct ε i

/-- `c_d(z + d/2) = −c_d(z)` (`d` even). -/
def halfOK (d : ℕ) (ct : List ℤ) : Bool :=
  d % 2 == 0 && (List.range d).all fun z => ct.getD ((z + d / 2) % d) 0 == -ct.getD z 0

/-- Translating by the point `g` of `wit[j] = (rep, g)` moves index `j` to `rep`, keeping the
earlier classes. -/
def witOK (N d : ℕ) (tab : List ℕ) (prev : List Cls) (reps : List ℕ) (wit : List (ℕ × ℕ)) :
    Bool :=
  (List.range d).all fun j =>
    reps.contains (wit.getD j (0, 0)).1 && decide ((wit.getD j (0, 0)).1 < d) &&
      decide ((wit.getD j (0, 0)).2 < N) &&
      (tab.getD (wit.getD j (0, 0)).2 0 + (wit.getD j (0, 0)).1) % d == j &&
      prev.all fun c => c.tab.getD (wit.getD j (0, 0)).2 0 == 0

/-- `1 + ∑_{j ∈ sub} c_d(ψ_j g)` over the stack's classes. -/
def brVal (cs : List Cls) (sub : List ℕ) (g : ℕ) : ℤ :=
  1 + (sub.map fun j => (cs.getD j default).ct.getD ((cs.getD j default).tab.getD g 0) 0).sum

/-- `c_d(ψ g)` on the points, from the tables. -/
def kernL (c : Cls) : List ℤ := c.tab.map fun t => c.ct.getD t 0

/-- `brVal` on the points `0, …, N − 1`, as the kernel computes it. -/
def brVec (cs : List Cls) (sub : List ℕ) (N : ℕ) : List ℤ := sumCols (cs.map kernL) sub 1 N

def chkStatic (N w : ℕ) (cs : List Cls) (c : Chk) : Bool :=
  decide (0 < c.M) && c.sub.all (· < cs.length) &&
    (brVec cs c.sub N).all (fun b : ℤ => b == 0 || b == (c.M : ℤ)) &&
    decide (w * ((brVec cs c.sub N).filter fun b : ℤ => b == (c.M : ℤ)).length ≤ c.B)

def clsOK (N w m n K : ℕ) (add : ℕ → ℕ → ℕ) (prev : List Cls) (c : Cls) : Bool :=
  decide (1 < c.d) && HomOK N c.d add c.tab && decide (c.one < N) && c.tab.getD c.one 0 == 1 &&
    c.ct == cTab c.d && decide (CyclicSearch.DecompTD n c.d (c.d - 1)) &&
    (c.sg == [1] && halfOK c.d c.ct || c.sg == [1, -1]) &&
    witOK N c.d c.tab prev c.reps c.wit &&
    c.candsN == (candsOf m c).map (shiftV K) &&
    c.chks.all (chkStatic N w (c :: prev)) && c.ct.all fun e => decide (m * e.natAbs ≤ K)

/-- Every class in order, `prev` the earlier ones (latest first). -/
def allOK (N w m n K : ℕ) (add : ℕ → ℕ → ℕ) : List Cls → List Cls → Bool
  | _, [] => true
  | prev, c :: cs => clsOK N w m n K add prev c && allOK N w m n K add (c :: prev) cs

/-- With all classes, `1 + ∑ c_d(ψ g) = N [g = 0]`. -/
def finalOK (N : ℕ) (cs : List Cls) : Bool :=
  brVec cs (List.range cs.length) N == (List.range N).map fun g => if g = 0 then (N : ℤ) else 0

theorem allOK_nil {N w m n K : ℕ} {add : ℕ → ℕ → ℕ} {prev : List Cls} :
    allOK N w m n K add prev [] = true := rfl

theorem allOK_cons {N w m n K : ℕ} {add : ℕ → ℕ → ℕ} {prev cs : List Cls} {c : Cls}
    (h1 : clsOK N w m n K add prev c = true) (h2 : allOK N w m n K add (c :: prev) cs = true) :
    allOK N w m n K add prev (c :: cs) = true := by
  simp only [allOK, h1, h2, Bool.and_self]

theorem allOK_mem {N w m n K : ℕ} {add : ℕ → ℕ → ℕ} : ∀ {prev cs : List Cls},
    allOK N w m n K add prev cs = true → ∀ c ∈ cs, ∃ prev', clsOK N w m n K add prev' c = true
  | _, [], _, _, hc => absurd hc (by simp)
  | prev, c :: cs, h, c', hc' => by
    simp only [allOK, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact ⟨prev, h.1⟩
    · exact allOK_mem h.2 c' hc'

theorem brVec_eq {cs : List Cls} {sub : List ℕ} {N : ℕ} (hsub : ∀ j ∈ sub, j < cs.length)
    (hlen : ∀ c ∈ cs, c.tab.length = N) : brVec cs sub N = (List.range N).map (brVal cs sub) := by
  have hl : ∀ j ∈ sub, ((cs.map kernL).getD j []).length ≤ N := fun j hj => by
    rw [List.getD_eq_getElem (cs.map kernL) [] (by simpa using hsub j hj), List.getElem_map,
      kernL, List.length_map, hlen _ (List.getElem_mem _)]
  rw [brVec, sumCols_eq _ _ _ _ hl]
  refine List.map_congr_left fun x hx => ?_
  have hxN := List.mem_range.1 hx
  unfold brVal colSum
  congr 2
  refine List.map_congr_left fun j hj => ?_
  have hj' := hsub j hj
  have hc := hlen _ (List.getElem_mem hj')
  rw [List.getD_eq_getElem (cs.map kernL) [] (by simpa using hj'), List.getElem_map, kernL,
    List.getD_eq_getElem (cs[j].tab.map fun t => cs[j].ct.getD t 0) 0 (by simpa [hc] using hxN),
    List.getElem_map, List.getD_eq_getElem cs default hj',
    List.getD_eq_getElem cs[j].tab 0 (by omega)]

/-- The classes after `prev` with their final stack: `(prev ++ reverse)`. -/
def finalStack : List Cls → List Cls → List Cls
  | prev, [] => prev
  | prev, c :: cs => finalStack (c :: prev) cs

/-! ### The true vectors -/

variable [Fintype Q] [DecidableEq Q]

/-- `c_d(ψ g)` from the class's tables. -/
def kernF (c : Cls) (g : Q) : ℤ := c.ct.getD (psiN c.tab g) 0

/-- The class's vector: `Y` convolved with `c_d ∘ ψ`. -/
def tvF (c : Cls) (Y : Q → ℤ) (x : Q) : ℤ := ∑ q, Y q * kernF c (x - q)

/-- The class's vector on the numbered points. -/
def tvL (c : Cls) (Y : Q → ℤ) : List ℤ :=
  (List.range (Indexed.size Q)).map fun j => tvF c Y (pt j)

/-- The true vectors of the classes `cs` lie in their candidates. -/
def AllIn (m : ℕ) (Y : Q → ℤ) : List Cls → Prop
  | [] => True
  | c :: cs => tvL c Y ∈ candsOf m c ∧ AllIn m Y cs

omit [Fintype Q] [DecidableEq Q] in
theorem kernF_eq {c : Cls} [NeZero c.d]
    (hh : HomOK (Indexed.size Q) c.d (Indexed.addIdx Q) c.tab = true) (hct : c.ct = cTab c.d)
    (g : Q) : kernF c g = ram c.d 0 (psiHom c.d c.tab hh g) := by
  rw [kernF, psiHom_apply, ram_zero_eq, ZMod.val_cast_of_lt (psiN_lt hh g), hct,
    cTab_getD (psiN_lt hh g)]

omit [DecidableEq Q] in
theorem tvF_translate (c : Cls) (Y : Q → ℤ) (q0 x : Q) :
    tvF c (fun q => Y (q + q0)) x = tvF c Y (x + q0) := by
  unfold tvF
  refine Fintype.sum_equiv (Equiv.addRight q0) _ _ fun q => ?_
  simp only [Equiv.coe_addRight]
  congr 2
  abel

omit [Fintype Q] [DecidableEq Q] in
theorem kernF_add_of_zero {c : Cls}
    (hh : HomOK (Indexed.size Q) c.d (Indexed.addIdx Q) c.tab = true) {q0 : Q}
    (h0 : psiN c.tab q0 = 0) (g : Q) : kernF c (g + q0) = kernF c g := by
  unfold kernF
  rw [psiN_add hh, h0, add_zero, Nat.mod_eq_of_lt (psiN_lt hh g)]

omit [DecidableEq Q] in
theorem tvF_of_zero {c : Cls}
    (hh : HomOK (Indexed.size Q) c.d (Indexed.addIdx Q) c.tab = true) {q0 : Q}
    (h0 : psiN c.tab q0 = 0) (Y : Q → ℤ) (x : Q) : tvF c Y (x + q0) = tvF c Y x := by
  unfold tvF
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [show x + q0 - q = (x - q) + q0 by abel, kernF_add_of_zero hh h0]

variable {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} {lam : ℤ}

omit [Indexed Q] [Fintype Q] in
theorem contract_translate (π : G →+ Q) (D : G → SignType) (a : G) (q : Q) :
    contract π (fun x => D (x + a)) q = contract π D (q + π a) := by
  unfold contract
  simp only [Finset.sum_filter]
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun x => ?_
  simp only [Equiv.coe_addRight, map_add, add_left_inj]

omit [Indexed Q] in
theorem sum_contract (π : G →+ Q) (D : G → SignType) :
    ∑ q, contract π D q = ∑ x, (D x : ℤ) :=
  sum_fibre π fun x => (D x : ℤ)

/-- The coset sums along a surjection have autocorrelation `m² [g = 0] + λ #ker`. -/
theorem contract_autocorr_form {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {D : G → SignType} (hD : IsSDS k lam D) (φ : G →+ H) (hφ : Function.Surjective φ) {m : ℕ}
    (hm : ((m * m : ℕ) : ℤ) = k - lam) (g : H) :
    ∑ h, contract φ D h * contract φ D (h + g) =
      (if g = 0 then ((m * m : ℕ) : ℤ) else 0) + lam * (fibre φ 0).card := by
  by_cases hg : g = 0
  · subst hg
    have h1 : 1 ≤ (fibre φ 0).card := Finset.card_pos.2 ⟨0, by simp [fibre]⟩
    rw [ite_eq_left rfl]
    simp only [add_zero]
    rw [hD.contract_sq φ, Nat.cast_sub h1, hm]
    push_cast
    ring
  · rw [hD.contract_autocorr φ g hg, card_fibre hφ, ite_eq_right hg, zero_add]

/-- The value lemma for a class: `tv c Y = ε m c_d(ψ · − i)`. -/
theorem exists_tv_eq {D : G → SignType} (hD : IsSDS k lam D) (π : G →+ Q)
    (hπ : Function.Surjective π) {m : ℕ} (hm : ((m * m : ℕ) : ℤ) = k - lam) (hm0 : m ≠ 0)
    {c : Cls} [NeZero c.d] (hc1 : 1 < c.d)
    (hh : HomOK (Indexed.size Q) c.d (Indexed.addIdx Q) c.tab = true)
    (hone : c.one < Indexed.size Q) (h1 : c.tab.getD c.one 0 = 1) (hct : c.ct = cTab c.d)
    (hdec : CyclicSearch.DecompTD (m * m) c.d (c.d - 1)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ i : ZMod c.d, ∀ x,
      tvF c (contract π D) x = ε * m * ram c.d i (psiHom c.d c.tab hh x) := by
  classical
  have hψ : Function.Surjective ((psiHom c.d c.tab hh).comp π) :=
    (psiHom_surjective hh hone h1).comp hπ
  have hpos : 0 < m * m := Nat.mul_pos (Nat.pos_of_ne_zero hm0) (Nat.pos_of_ne_zero hm0)
  obtain ⟨ε, hε, i, hi⟩ := exists_prim_eq_ram hc1 hm0
    (contract_autocorr_form hD ((psiHom c.d c.tab hh).comp π) hψ hm) fun q hq hqn => by
      obtain ⟨a, -, ha, e, -, he⟩ := hdec q
        (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hpos hqn)))
        (Nat.mod_eq_zero_of_dvd hqn) (isPrimeTD_of_prime hq)
      exact ⟨a, e, Nat.dvd_of_mod_eq_zero ha, he⟩
  refine ⟨ε, hε, i, fun x => ?_⟩
  have hcs : csum (psiHom c.d c.tab hh) (contract π D) =
      contract ((psiHom c.d c.tab hh).comp π) D :=
    funext fun z => csum_comp π (psiHom c.d c.tab hh) (fun x => (D x : ℤ)) z
  rw [← hi, ← hcs, prim_csum]
  unfold tvF
  exact Finset.sum_congr rfl fun q _ => by rw [kernF_eq hh hct]

/-! ### Inversion without characters -/

omit [DecidableEq Q] in
theorem sum_add_tv (Y : Q → ℤ) (L : List Cls) (x : Q) :
    ∑ q, Y q + (L.map fun c => tvF c Y x).sum =
      ∑ q, Y q * (1 + (L.map fun c => kernF c (x - q)).sum) := by
  induction L with
  | nil => simp
  | cons c L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h : ∑ q, Y q * (1 + (kernF c (x - q) + (L.map fun c => kernF c (x - q)).sum)) =
        ∑ q, Y q * (1 + (L.map fun c => kernF c (x - q)).sum) + ∑ q, Y q * kernF c (x - q) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [h, ← ih, tvF]
    ring

omit [Indexed Q] [DecidableEq Q] in
theorem sum_mul_ind (Y b : Q → ℤ) (M : ℤ) (hb : ∀ g, b g = 0 ∨ b g = M) (x : Q) :
    ∑ q, Y q * b (x - q) = M * ∑ q ∈ Finset.univ.filter (fun q => b (x - q) = M), Y q := by
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with h
  · rw [h]
    ring
  · rcases hb (x - q) with h' | h'
    · rw [h']
      ring
    · exact absurd h' h

omit [Indexed Q] [DecidableEq Q] in
theorem card_filter_sub (b : Q → ℤ) (M : ℤ) (x : Q) :
    (Finset.univ.filter fun q => b (x - q) = M).card =
      (Finset.univ.filter fun g => b g = M).card :=
  Finset.card_bij' (fun q _ => x - q) (fun g _ => x - g) (by simp) (by simp) (by simp) (by simp)

theorem length_filter_range (p : ℕ → Bool) :
    ∀ N, ((List.range N).filter p).length = ∑ j ∈ Finset.range N, if p j then 1 else 0
  | 0 => rfl
  | N + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, length_filter_range p N,
      Finset.sum_range_succ]
    cases h : p N <;> simp [h]

omit [DecidableEq Q] in
theorem sum_equivN (f : ℕ → ℕ) :
    ∑ x : Q, f (Indexed.equiv x) = ∑ i ∈ Finset.range (Indexed.size Q), f i := by
  rw [Equiv.sum_comp Indexed.equiv (fun i => f i), Fin.sum_univ_eq_sum_range]

omit [DecidableEq Q] in
theorem length_filter_idx (p : ℕ → Bool) :
    ((List.range (Indexed.size Q)).filter p).length =
      (Finset.univ.filter fun g : Q => p (Indexed.equiv g) = true).card := by
  rw [length_filter_range, Finset.card_filter]
  exact (sum_equivN (Q := Q) fun j => if p j = true then 1 else 0).symm

omit [Indexed Q] [Fintype Q] in
theorem abs_sum_contract_le {D : G → SignType} (π : G →+ Q) {w : ℕ}
    (hw : ∀ q, (fibre π q).card = w) (T : Finset Q) :
    |∑ q ∈ T, contract π D q| ≤ w * T.card := by
  calc |∑ q ∈ T, contract π D q| ≤ ∑ q ∈ T, |contract π D q| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ T, (w : ℤ) := Finset.sum_le_sum fun q _ => by
        have := abs_contract_le π D q
        rwa [hw] at this
    _ = w * T.card := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

omit [DecidableEq Q] in
theorem length_stack_le (Y : Q → ℤ) (Cs : List Cls) (j : ℕ) :
    ((Cs.map fun c => tvL c Y).getD j []).length ≤ Indexed.size Q := by
  by_cases hj : j < Cs.length
  · rw [List.getD_eq_getElem (Cs.map fun c => tvL c Y) [] (by simpa using hj), List.getElem_map,
      tvL, List.length_map,
      List.length_range]
  · rw [List.getD_eq_default _ _ (by simpa using hj)]
    simp

omit [DecidableEq Q] in
theorem colSum_true (Y : Q → ℤ) (Cs : List Cls) (sub : List ℕ)
    (hsub : ∀ j ∈ sub, j < Cs.length) {x : ℕ} (hx : x < Indexed.size Q) :
    colSum (Cs.map fun c => tvL c Y) sub x =
      ((sub.map (Cs.getD · default)).map fun c => tvF c Y (pt x)).sum := by
  unfold colSum
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  have hj' := hsub j hj
  simp only [Function.comp]
  rw [List.getD_eq_getElem (Cs.map fun c => tvL c Y) [] (by simpa using hj'), List.getElem_map,
    tvL, CyclicSearch.getD_map_range _ hx, List.getD_eq_getElem Cs default hj']

omit [Fintype Q] [DecidableEq Q] in
theorem brVal_eq (Cs : List Cls) (sub : List ℕ) (g : Q) :
    brVal Cs sub (Indexed.equiv g) =
      1 + ((sub.map (Cs.getD · default)).map fun c => kernF c g).sum := by
  unfold brVal kernF psiN
  rw [List.map_map]
  rfl

/-- A statically checked check passes on the true stack. -/
theorem chk_true {D : G → SignType} (π : G →+ Q) {w : ℕ} (hw : ∀ q, (fibre π q).card = w)
    {s : ℤ} (hs : ∑ x, (D x : ℤ) = s) (Cs : List Cls) (c : Chk)
    (hlen : ∀ c ∈ Cs, c.tab.length = Indexed.size Q)
    (hc : chkStatic (Indexed.size Q) w Cs c = true) :
    chkOK s (Indexed.size Q) (Cs.map fun c => tvL c (contract π D)) c = true := by
  simp only [chkStatic, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨hM, hsub⟩, hb⟩, hB⟩ := hc
  rw [brVec_eq hsub hlen] at hb hB
  rw [List.filter_map, List.length_map] at hB
  set Y := contract π D
  set L := c.sub.map (Cs.getD · default)
  set b : Q → ℤ := fun g => 1 + (L.map fun c => kernF c g).sum with hbdef
  have hbv : ∀ g, b g = brVal Cs c.sub (Indexed.equiv g) := fun g => (brVal_eq Cs c.sub g).symm
  have hb2 : ∀ g, b g = 0 ∨ b g = c.M := fun g => by
    rw [hbv]
    have h := hb (brVal Cs c.sub (Indexed.equiv g))
      (List.mem_map.2 ⟨_, List.mem_range.2 (Indexed.equiv g).isLt, rfl⟩)
    simpa only [Bool.or_eq_true, beq_iff_eq] using h
  refine chkOK_of fun x hxN => ?_
  have hv : s + colSum (Cs.map fun c => tvL c Y) c.sub x =
      c.M * ∑ q ∈ Finset.univ.filter (fun q => b (pt x - q) = c.M), Y q := by
    rw [colSum_true Y Cs c.sub hsub hxN, ← hs, ← sum_contract π D, sum_add_tv,
      ← sum_mul_ind Y b _ hb2]
  simp only [okVal, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  rw [hv]
  refine ⟨Int.mul_emod_right _ _, ?_⟩
  have hcard : (Finset.univ.filter fun q => b (pt x - q) = c.M).card =
      ((List.range (Indexed.size Q)).filter
        ((fun b => b == (c.M : ℤ)) ∘ brVal Cs c.sub)).length := by
    rw [card_filter_sub b _ (pt x), length_filter_idx]
    congr 1
    ext g
    simp [hbv]
  have h1 := abs_sum_contract_le (D := D) π hw (Finset.univ.filter fun q => b (pt x - q) = c.M)
  rw [hcard] at h1
  have h2 : (w : ℤ) * (((List.range (Indexed.size Q)).filter
      ((fun b => b == (c.M : ℤ)) ∘ brVal Cs c.sub)).length : ℕ) ≤ c.B := by exact_mod_cast hB
  have h3 : |(c.M : ℤ) * ∑ q ∈ Finset.univ.filter (fun q => b (pt x - q) = c.M), Y q| ≤
      c.M * c.B := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ c.M)]
    calc (c.M : ℤ) * |∑ q ∈ Finset.univ.filter (fun q => b (pt x - q) = c.M), Y q|
        ≤ c.M * ((w : ℤ) * (((List.range (Indexed.size Q)).filter
            ((fun b => b == (c.M : ℤ)) ∘ brVal Cs c.sub)).length : ℕ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ c.M * c.B := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h5 : (((c.M * ∑ q ∈ Finset.univ.filter (fun q => b (pt x - q) = c.M), Y q).natAbs : ℕ) :
      ℤ) ≤ ((c.M * c.B : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]
    push_cast
    exact h3
  exact_mod_cast h5

/-! ### The leaf -/

omit [Indexed Q] in
/-- At most `v − k` cosets have `w − Y` odd: each holds a zero of `D`. -/
theorem card_odd_le {D : G → SignType} (hD : IsSDS k lam D) (π : G →+ Q) {w : ℕ}
    (hw : ∀ q, (fibre π q).card = w) :
    (Finset.univ.filter fun q : Q => ((w : ℤ) - contract π D q) % 2 ≠ 0).card ≤
      Fintype.card G - k := by
  classical
  have hz : (Finset.univ.filter fun x : G => D x = 0).card = Fintype.card G - k := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x : G => D x = 0)
    rw [Finset.card_univ] at h
    have hk : (Finset.univ.filter fun x : G => ¬ D x = 0).card = k := hD.1
    omega
  have hfib : (Finset.univ.filter fun x : G => D x = 0).card =
      ∑ q, ((fibre π q).filter fun x => D x = 0).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ) (fun x _ => by simp)]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    ext x
    simp [fibre, and_comm]
  rw [← hz, hfib, Finset.card_filter]
  refine Finset.sum_le_sum fun q _ => ?_
  split_ifs with hodd
  · rcases Nat.eq_zero_or_pos ((fibre π q).filter fun x => D x = 0).card with h0 | h0
    · exfalso
      apply hodd
      have hne : ∀ x ∈ fibre π q, D x ≠ 0 := fun x hx hx0 => by
        have hmem : x ∈ (fibre π q).filter fun x => D x = 0 := Finset.mem_filter.2 ⟨hx, hx0⟩
        rw [Finset.card_eq_zero.1 h0] at hmem
        exact Finset.notMem_empty x hmem
      have he : (w : ℤ) - contract π D q = ∑ x ∈ fibre π q, (1 - (D x : ℤ)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, hw, nsmul_eq_mul, mul_one]
        rfl
      rw [he, ← Int.even_iff]
      refine Finset.even_sum _ fun x hx => ?_
      have := hne x hx
      cases hDx : D x
      · exact absurd hDx this
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    · exact h0
  · exact Nat.zero_le _

/-- With all classes the column sum is `N Y`, and the leaf passes. -/
theorem leaf_true {D : G → SignType} (hD : IsSDS k lam D) (π : G →+ Q) {w : ℕ}
    (hw : ∀ q, (fibre π q).card = w) {s : ℤ} (hs : ∑ x, (D x : ℤ) = s) (Cs : List Cls)
    (hlen : ∀ c ∈ Cs, c.tab.length = Indexed.size Q)
    (hfin : finalOK (Indexed.size Q) Cs = true) :
    leafOK (Indexed.size Q) w k (Fintype.card G - k) (sumCols
      (Cs.map fun c => tvL c (contract π D)) (List.range Cs.length) s (Indexed.size Q)) =
      true := by
  rw [sumCols_eq _ _ _ _ fun j _ => length_stack_le _ _ j]
  set N := Indexed.size Q
  set Y := contract π D
  have hN : 0 < N := (Indexed.equiv (0 : Q)).pos
  simp only [finalOK, beq_iff_eq] at hfin
  rw [brVec_eq (fun j hj => List.mem_range.1 hj) hlen] at hfin
  have hfin' : ∀ g < N, brVal Cs (List.range Cs.length) g = if g = 0 then (N : ℤ) else 0 := by
    intro g hg
    have := congrArg (fun l : List ℤ => l.getD g 0) hfin
    simp only [CyclicSearch.getD_map_range _ hg] at this
    exact this
  have hF : ∀ x < N, s + colSum (Cs.map fun c => tvL c Y) (List.range Cs.length) x =
      N * Y (pt x) := by
    intro x hx
    rw [colSum_true Y Cs _ (fun j hj => List.mem_range.1 hj) hx, ← hs, ← sum_contract π D,
      sum_add_tv]
    have hb : ∀ g : Q, 1 + (((List.range Cs.length).map (Cs.getD · default)).map
        fun c => kernF c g).sum = if g = 0 then (N : ℤ) else 0 := by
      intro g
      rw [← brVal_eq, hfin' _ (Indexed.equiv g).isLt]
      have hiff : ((Indexed.equiv g : ℕ) = 0) ↔ g = 0 := by
        constructor
        · intro h
          exact Indexed.equiv.injective (Fin.ext (h.trans Indexed.equiv_zero.symm))
        · rintro rfl
          exact Indexed.equiv_zero
      simp only [hiff]
    simp only [hb, mul_ite, mul_zero, sub_eq_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    ring
  have hY : ∀ x < N, (s + colSum (Cs.map fun c => tvL c Y) (List.range Cs.length) x) / N =
      Y (pt x) := fun x hx => by
    rw [hF x hx, Int.mul_ediv_cancel_left _ (by exact_mod_cast hN.ne')]
  simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rw [List.map_map, List.map_congr_left fun x hx => by
      simp only [Function.comp]
      rw [hY x (List.mem_range.1 hx)]]
    rw [CyclicSearch.sum_map_range (fun x => |Y (pt x)|), ← sum_equiv (G := Q)]
    simp only [pt_idx]
    exact_mod_cast IsSDS.sum_abs_contract_le hD π
  · rw [List.filter_map, List.length_map]
    have h1 : ((List.range N).filter ((fun f => ((w : ℤ) - f / N) % 2 != 0) ∘
        fun x => s + colSum (Cs.map fun c => tvL c Y) (List.range Cs.length) x)) =
        (List.range N).filter fun x => ((w : ℤ) - Y (pt x)) % 2 != 0 := by
      refine List.filter_congr fun x hx => ?_
      simp only [Function.comp]
      rw [hY x (List.mem_range.1 hx)]
    rw [h1, length_filter_idx]
    calc (Finset.univ.filter fun g : Q => (((w : ℤ) - Y (pt (Indexed.equiv g))) % 2 != 0) =
          true).card = (Finset.univ.filter fun q : Q => ((w : ℤ) - Y q) % 2 ≠ 0).card := by
          congr 1
          ext g
          simp [pt_idx]
      _ ≤ Fintype.card G - k := card_odd_le hD π hw

/-! ### Normalising the indices, and the theorem -/

theorem clsOK_spec {N w m n K : ℕ} {add : ℕ → ℕ → ℕ} {prev : List Cls} {c : Cls}
    (h : clsOK N w m n K add prev c = true) :
    1 < c.d ∧ HomOK N c.d add c.tab = true ∧ c.one < N ∧ c.tab.getD c.one 0 = 1 ∧
      c.ct = cTab c.d ∧ CyclicSearch.DecompTD n c.d (c.d - 1) ∧
      ((c.sg = [1] ∧ halfOK c.d c.ct = true) ∨ c.sg = [1, -1]) ∧
      witOK N c.d c.tab prev c.reps c.wit = true ∧
      c.candsN = (candsOf m c).map (shiftV K) ∧
      c.chks.all (chkStatic N w (c :: prev)) = true ∧ ∀ e ∈ c.ct, m * e.natAbs ≤ K := by
  simp only [clsOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, List.all_eq_true.2 h10, h11⟩

/-- The candidates of a checked class have `N` entries, each at least `−K`. -/
theorem candsOf_bound {N w m n K : ℕ} {add : ℕ → ℕ → ℕ} {prev : List Cls} {c : Cls}
    (h : clsOK N w m n K add prev c = true) :
    ∀ V ∈ candsOf m c, V.length = N ∧ ∀ e ∈ V, -(K : ℤ) ≤ e := by
  obtain ⟨-, hh, -, -, -, -, hsg, -, -, -, hK⟩ := clsOK_spec h
  intro V hV
  obtain ⟨ε, hε, hV⟩ := List.mem_flatMap.1 hV
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hV
  have hε1 : ε = 1 ∨ ε = -1 := by
    rcases hsg with ⟨hs1, -⟩ | hs2
    · rw [hs1] at hε
      exact Or.inl (List.mem_singleton.1 hε)
    · rw [hs2] at hε
      simpa using hε
  refine ⟨by rw [vecOf, List.length_map, (homOK_spec hh).1], fun e he => ?_⟩
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 he
  set z := (t + c.d - i) % c.d
  have hb : (m : ℤ) * |c.ct.getD z 0| ≤ K := by
    by_cases hz : z < c.ct.length
    · rw [List.getD_eq_getElem _ _ hz]
      have := hK _ (List.getElem_mem hz)
      rw [← Int.natCast_natAbs]
      exact_mod_cast this
    · rw [List.getD_eq_default _ _ (by omega)]
      simp
  have hm : (0 : ℤ) ≤ m := by positivity
  rcases hε1 with rfl | rfl
  · have := neg_abs_le (c.ct.getD z 0)
    nlinarith
  · have := le_abs_self (c.ct.getD z 0)
    nlinarith

theorem witOK_spec {N d : ℕ} {tab : List ℕ} {prev : List Cls} {reps : List ℕ}
    {wit : List (ℕ × ℕ)} (h : witOK N d tab prev reps wit = true) {j : ℕ} (hj : j < d) :
    (wit.getD j (0, 0)).1 ∈ reps ∧ (wit.getD j (0, 0)).1 < d ∧ (wit.getD j (0, 0)).2 < N ∧
      (tab.getD (wit.getD j (0, 0)).2 0 + (wit.getD j (0, 0)).1) % d = j ∧
      ∀ c ∈ prev, c.tab.getD (wit.getD j (0, 0)).2 0 = 0 := by
  simp only [witOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h j hj
  exact ⟨h1, h2, h3, h4, h5⟩

theorem ram_neg_half {d : ℕ} [NeZero d] (hhalf : halfOK d (cTab d) = true) (i y : ZMod d) :
    -ram d i y = ram d (i + ((d / 2 : ℕ) : ZMod d)) y := by
  simp only [halfOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hhalf
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  set h : ZMod d := ((d / 2 : ℕ) : ZMod d) with hhdef
  have hh : h.val = d / 2 := by
    rw [hhdef, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_self hd0 one_lt_two)]
  have hzd : (y - i - h).val < d := ZMod.val_lt _
  have hval : (y - i).val = ((y - i - h).val + d / 2) % d := by
    rw [← hh, ← ZMod.val_add, sub_add_cancel]
  rw [ram_eq i y, ram_eq (i + h) y, ram_zero_eq (y - i), ram_zero_eq (y - (i + h)), ← sub_sub,
    hval, ← cTab_getD (Nat.mod_lt _ hd0), ← cTab_getD hzd, hhalf.2 _ hzd, neg_neg]

omit [DecidableEq Q] in
theorem allIn_congr {m : ℕ} {Y Y' : Q → ℤ} :
    ∀ {cs : List Cls}, (∀ c ∈ cs, tvL c Y' = tvL c Y) → AllIn m Y cs → AllIn m Y' cs
  | [], _, _ => trivial
  | c :: _, h, ⟨h1, h2⟩ =>
    ⟨by rw [h c List.mem_cons_self]; exact h1,
      allIn_congr (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) h2⟩

/-- One class: a translate of `D` puts its vector among the candidates, keeping the earlier
classes. -/
theorem exists_norm_one {D : G → SignType} (hD : IsSDS k lam D) (π : G →+ Q)
    (hπ : Function.Surjective π) {w m : ℕ} (hm : ((m * m : ℕ) : ℤ) = k - lam) (hm0 : m ≠ 0)
    {prev : List Cls} {c : Cls}
    (hprev : ∀ c' ∈ prev, HomOK (Indexed.size Q) c'.d (Indexed.addIdx Q) c'.tab = true)
    {K : ℕ} (hc : clsOK (Indexed.size Q) w m (m * m) K (Indexed.addIdx Q) prev c = true)
    (hin : AllIn m (contract π D) prev) :
    ∃ a : G, AllIn m (contract π (fun x => D (x + a))) prev ∧
      tvL c (contract π (fun x => D (x + a))) ∈ candsOf m c := by
  obtain ⟨hc1, hh, hone, h1, hct, hdec, hsg, hwit, -, -, -⟩ := clsOK_spec hc
  have : NeZero c.d := ⟨by omega⟩
  have hd0 : 0 < c.d := by omega
  obtain ⟨ε, hε, i, hi⟩ := exists_tv_eq hD π hπ hm hm0 hc1 hh hone h1 hct hdec
  obtain ⟨ε', hε', i', hi'⟩ : ∃ ε' ∈ c.sg, ∃ i' : ZMod c.d, ∀ x,
      tvF c (contract π D) x = ε' * m * ram c.d i' (psiHom c.d c.tab hh x) := by
    rcases hsg with ⟨hs1, hhalf⟩ | hs2
    · rcases hε with rfl | rfl
      · exact ⟨1, by simp [hs1], i, hi⟩
      · refine ⟨1, by simp [hs1], i + ((c.d / 2 : ℕ) : ZMod c.d), fun x => ?_⟩
        rw [hct] at hhalf
        rw [hi x, ← ram_neg_half hhalf]
        ring
    · exact ⟨ε, by rcases hε with rfl | rfl <;> simp [hs2], i, hi⟩
  obtain ⟨hrep, hrepd, hg, hj, hz⟩ := witOK_spec hwit (ZMod.val_lt i')
  set rep := (c.wit.getD i'.val (0, 0)).1
  set g := (c.wit.getD i'.val (0, 0)).2
  obtain ⟨a, ha⟩ := hπ (pt g)
  have hY' : contract π (fun x => D (x + a)) = fun q => contract π D (q + pt g) :=
    funext fun q => by rw [contract_translate, ha]
  refine ⟨a, ?_, ?_⟩
  · rw [hY']
    refine allIn_congr (fun c' hc' => ?_) hin
    unfold tvL
    refine List.map_congr_left fun j _ => ?_
    rw [tvF_translate, tvF_of_zero (hprev c' hc') (by rw [psiN, idx_pt hg]; exact hz c' hc')]
  · rw [hY']
    have hrep' : i' - psiHom c.d c.tab hh (pt g) = (rep : ZMod c.d) := by
      have h2 := congrArg (fun t : ℕ => (t : ZMod c.d)) hj
      simp only [ZMod.natCast_mod, ZMod.natCast_zmod_val, Nat.cast_add] at h2
      rw [psiHom_apply, psiN, idx_pt hg, ← h2]
      ring
    have hl : c.tab.length = Indexed.size Q := (homOK_spec hh).1
    have hvec : tvL c (fun q => contract π D (q + pt g)) = vecOf m c.d c.tab c.ct ε' rep := by
      rw [hct]
      unfold tvL vecOf
      refine List.ext_getElem (by simp [hl]) fun x h1 _ => ?_
      have hxN : x < Indexed.size Q := by simpa using h1
      have hxl : x < c.tab.length := by omega
      have htx : c.tab[x] < c.d := by
        have := psiN_lt hh (pt x : Q)
        rwa [psiN, idx_pt hxN, List.getD_eq_getElem c.tab 0 hxl] at this
      rw [List.getElem_map, List.getElem_range, List.getElem_map, tvF_translate, hi', map_add,
        ram_add, hrep', ram_eq, ram_zero_eq, psiHom_apply, psiN, idx_pt hxN,
        List.getD_eq_getElem c.tab 0 hxl, cTab_getD (Nat.mod_lt _ hd0)]
      congr 2
      rw [← ZMod.val_natCast, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
    rw [hvec, candsOf]
    exact List.mem_flatMap.2 ⟨ε', hε', List.mem_map.2 ⟨rep, hrep, rfl⟩⟩

/-- All classes: a translate of `D` puts every class's vector among its candidates. -/
theorem exists_norm (π : G →+ Q) (hπ : Function.Surjective π) {w m K : ℕ}
    (hm : ((m * m : ℕ) : ℤ) = k - lam) (hm0 : m ≠ 0) :
    ∀ (cs prev : List Cls), (∀ c' ∈ prev, HomOK (Indexed.size Q) c'.d (Indexed.addIdx Q)
      c'.tab = true) → allOK (Indexed.size Q) w m (m * m) K (Indexed.addIdx Q) prev cs = true →
      ∀ D : G → SignType, IsSDS k lam D → AllIn m (contract π D) prev →
        ∃ a : G, AllIn m (contract π (fun x => D (x + a))) prev ∧
          AllIn m (contract π (fun x => D (x + a))) cs
  | [], prev, _, _, D, _, hin => ⟨0, by simpa using hin, trivial⟩
  | c :: cs, prev, hprev, hall, D, hD, hin => by
    simp only [allOK, Bool.and_eq_true] at hall
    obtain ⟨hc, hall'⟩ := hall
    obtain ⟨a1, hin1, hc1⟩ := exists_norm_one hD π hπ hm hm0 hprev hc hin
    have hprev' : ∀ c' ∈ c :: prev, HomOK (Indexed.size Q) c'.d (Indexed.addIdx Q)
        c'.tab = true := by
      intro c' hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact (clsOK_spec hc).2.1
      · exact hprev c' hc'
    obtain ⟨a2, hin2, hrest⟩ := exists_norm π hπ hm hm0 cs (c :: prev) hprev' hall'
      (fun x => D (x + a1)) (hD.translate a1) ⟨hc1, hin1⟩
    have he : (fun x => (fun x => D (x + a1)) (x + a2)) = fun x => D (x + (a2 + a1)) :=
      funext fun x => by simp only [add_assoc]
    rw [he] at hin2 hrest
    exact ⟨a2 + a1, hin2.2, hin2.1, hrest⟩

/-- The true vectors pass every check and the leaf. -/
theorem passes_true {D : G → SignType} (hD : IsSDS k lam D) (π : G →+ Q) {w m K : ℕ}
    (hw : ∀ q, (fibre π q).card = w) {s : ℤ} (hs : ∑ x, (D x : ℤ) = s) :
    ∀ (cs prev : List Cls), (∀ c ∈ prev, c.tab.length = Indexed.size Q) →
      allOK (Indexed.size Q) w m (m * m) K (Indexed.addIdx Q) prev cs = true →
      AllIn m (contract π D) cs → finalOK (Indexed.size Q) (finalStack prev cs) = true →
      Passes s (Indexed.size Q) w k (Fintype.card G - k) (List.range (prev.length + cs.length))
        (cs.map fun c => (candsOf m c, c.chks)) (prev.map fun c => tvL c (contract π D))
        (cs.map fun c => tvL c (contract π D))
  | [], prev, hprev, _, _, hfin => by
    simp only [List.map_nil, Passes, List.length_nil, add_zero]
    exact leaf_true hD π hw hs prev hprev hfin
  | c :: cs, prev, hprev, hall, hin, hfin => by
    simp only [allOK, Bool.and_eq_true] at hall
    obtain ⟨hc, hall'⟩ := hall
    obtain ⟨hin1, hrest⟩ := hin
    have hchk := (clsOK_spec hc).2.2.2.2.2.2.2.2.2.1
    have hprev' : ∀ c' ∈ c :: prev, c'.tab.length = Indexed.size Q := by
      intro c' hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact (homOK_spec (clsOK_spec hc).2.1).1
      · exact hprev c' hc'
    simp only [List.map_cons, Passes]
    refine ⟨hin1, ?_, ?_⟩
    · rw [List.all_eq_true] at hchk ⊢
      intro ch hch
      exact chk_true π hw hs (c :: prev) ch hprev' (hchk ch hch)
    · have h := passes_true hD π hw hs cs (c :: prev) hprev' hall' hrest hfin
      have hl : (c :: prev).length + cs.length = prev.length + (cs.length + 1) := by
        simp only [List.length_cons]
        omega
      rw [hl] at h
      exact h

omit [Fintype Q] [DecidableEq Q] in
/-- No SDS when the image search on `Q` finds no path (every class self-conjugate). -/
theorem not_hasSDS_of_imageSearch (π : G →+ Q) (hπ : Function.Surjective π) {w m : ℕ} {s : ℤ}
    {K sN Ks : ℕ} (cls : List Cls) (hcard : Fintype.card G = w * Indexed.size Q)
    (hm : ((m * m : ℕ) : ℤ) = k - lam) (hm0 : m ≠ 0)
    (hs : s * s = k + lam * (((w * Indexed.size Q : ℕ) : ℤ) - 1)) (hsN : (sN : ℤ) = s + Ks)
    (hall : allOK (Indexed.size Q) w m (m * m) K (Indexed.addIdx Q) [] cls = true)
    (hfin : finalOK (Indexed.size Q) (finalStack [] cls) = true)
    (hgoN : goN sN Ks K (Indexed.size Q) w k (w * Indexed.size Q - k) (List.range cls.length)
      (cls.map fun c => (c.candsN, c.chks)) [] = true) :
    ¬ HasSDS G k lam := by
  classical
  let : Fintype Q := Fintype.ofEquiv _ (Indexed.equiv (G := Q)).symm
  have hgo : go s (Indexed.size Q) w k (w * Indexed.size Q - k) (List.range cls.length)
      (cls.map fun c => (candsOf m c, c.chks)) [] = true := by
    have hR : ∀ p ∈ cls.map (fun c => (candsOf m c, c.chks)), ∀ V ∈ p.1,
        V.length = Indexed.size Q ∧ ∀ e ∈ V, -(K : ℤ) ≤ e := by
      intro p hp
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
      obtain ⟨prev', hc'⟩ := allOK_mem hall c hc
      exact candsOf_bound hc'
    have hmap : (cls.map fun c => (candsOf m c, c.chks)).map
        (fun p => (p.1.map (shiftV K), p.2)) = cls.map fun c => (c.candsN, c.chks) := by
      rw [List.map_map]
      refine List.map_congr_left fun c hc => ?_
      obtain ⟨prev', hc'⟩ := allOK_mem hall c hc
      simp only [Function.comp_apply, (clsOK_spec hc').2.2.2.2.2.2.2.2.1]
    exact go_of_goN hsN _ [] hR (by simp) (by rw [hmap]; exact hgoN)
  rintro ⟨D0, hD0⟩
  have hcardQ : Fintype.card Q = Indexed.size Q := by
    rw [Fintype.card_congr Indexed.equiv, Fintype.card_fin]
  have hw : ∀ q, (fibre π q).card = w := card_fibre_eq hπ (by rw [hcardQ]; exact hcard)
  rw [← hcard] at hs hgo
  obtain ⟨D, hD, hsD⟩ : ∃ D : G → SignType, IsSDS k lam D ∧ ∑ x, (D x : ℤ) = s := by
    have h := hD0.sum_sq
    rw [← hs, sq] at h
    rcases mul_self_eq_mul_self_iff.1 h with h1 | h1
    · exact ⟨D0, hD0, h1⟩
    · refine ⟨fun x => -D0 x, hD0.neg, ?_⟩
      simp only [SignType.coe_neg, Finset.sum_neg_distrib, h1, neg_neg]
  obtain ⟨a, -, hin⟩ := exists_norm π hπ hm hm0 cls [] (by simp) hall D hD trivial
  have hs' : ∑ x, ((fun x => D (x + a)) x : ℤ) = s := by
    rw [← hsD]
    exact Fintype.sum_equiv (Equiv.addRight a) _ _ fun x => rfl
  have hp := passes_true (hD.translate a) π hw hs' cls [] (by simp) hall hin hfin
  simp only [List.map_nil, List.length_nil, zero_add] at hp
  have h := go_eq_false _ _ _ hp
  rw [hgo] at h
  exact Bool.noConfusion h

end ImageSearch

end SignedDifferenceSets
