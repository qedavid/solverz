module

public import SignedDifferenceSets.SliceRules
public import SignedDifferenceSets.KroneckerDescent

/-!
# Rule W of family G3 (R77): slice weights against the contraction to `ZMod p`

On `G ≅ ZMod p × V` with `p ∥ n`, `p ∤ m = |V|`, the slice `j` has weight `k_j` and sum `z_j`
(the coset sum of `j` along the projection onto `ZMod p`) with `|z_j| ≤ k_j ≤ m`,
`k_j ≡ z_j (mod 2)` and `m k_j ≡ z_j² (mod p)` (S at `i = j`, `g = 0`), and `Σ k_j = k`
(`okK`, `IsSDS.okK_marked`). For a value `d = |z|` the admissible weights lie in one class mod
`2p`, so their sums over the slices fill `L, L + 2p, …, H` (`kMin`, `kMax`): a contraction with
`k ∉ [L, H]`, `k ≢ L (mod 2p)` or a value with no admissible weight has no SDS (`wKilled`).

`xSearch` is `CosetSearch.valSearch` with one more leaf test `X`; `wCheck` runs it with `wKilled`
on the cycles of `x ↦ t x` on `ZMod p`. The translate fixed by `t` comes from C51
(`IsSDS.exists_translate_fixed_of_prime`) when `t ≢ 1`; `t ≡ 1 (mod p)` needs no multiplier.
`not_hasSDS_of_wRow` closes a row; the data is checked by `decide +kernel`.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace SliceW

open CosetSearch OrbitSearch

/-! ### Admissible slice weights -/

/-- `κ` is an admissible weight for a slice with `|z| = d` on `m` points, mod the prime `p`. -/
def okK (p m d κ : ℕ) : Bool :=
  Nat.ble d κ && Nat.ble κ m && Nat.beq ((κ + d) % 2) 0 && Nat.beq (m * κ % p) (d * d % p)

theorem okK_iff {p m d κ : ℕ} : okK p m d κ = true ↔
    d ≤ κ ∧ κ ≤ m ∧ (κ + d) % 2 = 0 ∧ m * κ % p = d * d % p := by
  simp only [okK, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, and_assoc]

/-- `okK` and B1's budget: `(m κ − d²)/p ≤ (m − 1) min(n_V, ⌊2κ/p⌋)` (`okB_marked`). -/
def okB (p m nV d κ : ℕ) : Bool :=
  okK p m d κ && Nat.ble ((m * κ - d * d) / p) ((m - 1) * min nV (2 * κ / p))

theorem okK_of_okB {p m nV d κ : ℕ} (h : okB p m nV d κ = true) : okK p m d κ = true := by
  simp only [okB, Bool.and_eq_true] at h
  exact h.1

/-- The admissible weights. -/
def kList (p m nV d : ℕ) : List ℕ := (List.range (m + 1)).filter (okB p m nV d)

/-- The least admissible weight (`m + 1` if none). -/
def kMin (p m nV d : ℕ) : ℕ := (kList p m nV d).foldr min (m + 1)

/-- The largest admissible weight (`0` if none). -/
def kMax (p m nV d : ℕ) : ℕ := (kList p m nV d).foldr max 0

theorem foldr_min_le (a : ℕ) : ∀ (l : List ℕ) {x : ℕ}, x ∈ l → l.foldr min a ≤ x
  | [], _, h => absurd h List.not_mem_nil
  | b :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (foldr_min_le a l h)

theorem le_foldr_max (a : ℕ) : ∀ (l : List ℕ) {x : ℕ}, x ∈ l → x ≤ l.foldr max a
  | [], _, h => absurd h List.not_mem_nil
  | b :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (le_foldr_max a l h).trans (le_max_right _ _)

theorem foldr_min_mem (a : ℕ) : ∀ l : List ℕ, l.foldr min a = a ∨ l.foldr min a ∈ l
  | [] => Or.inl rfl
  | b :: l => by
    simp only [List.foldr_cons, List.mem_cons]
    rcases min_choice b (l.foldr min a) with h | h
    · exact Or.inr (Or.inl h)
    · rw [h]
      rcases foldr_min_mem a l with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr h')

theorem mem_kList {p m nV d κ : ℕ} (h : okB p m nV d κ = true) : κ ∈ kList p m nV d :=
  List.mem_filter.2 ⟨List.mem_range.2 (Nat.lt_succ_of_le (okK_iff.1 (okK_of_okB h)).2.1), h⟩

/-- An admissible weight lies in `[kMin, kMax]` and is `≡ kMin (mod 2p)`. -/
theorem okB_spec {p m nV d κ : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpm : ¬ p ∣ m)
    (h : okB p m nV d κ = true) :
    kMin p m nV d ≤ κ ∧ κ ≤ kMax p m nV d ∧ (2 * p : ℤ) ∣ (κ : ℤ) - kMin p m nV d := by
  have hmem := mem_kList h
  have hlo : kMin p m nV d ≤ κ := foldr_min_le _ _ hmem
  refine ⟨hlo, le_foldr_max _ _ hmem, ?_⟩
  have hκm := (okK_iff.1 (okK_of_okB h)).2.1
  have hmin : okB p m nV d (kMin p m nV d) = true := by
    rcases foldr_min_mem (m + 1) (kList p m nV d) with h' | h'
    · exfalso
      have : kMin p m nV d = m + 1 := h'
      omega
    · exact (List.mem_filter.1 h').2
  obtain ⟨-, -, h2, hq⟩ := okK_iff.1 (okK_of_okB h)
  obtain ⟨-, -, h2', hq'⟩ := okK_iff.1 (okK_of_okB hmin)
  have hd2 : (2 : ℤ) ∣ (κ : ℤ) - kMin p m nV d := by omega
  have hdp : (p : ℤ) ∣ (κ : ℤ) - kMin p m nV d := by
    have h1 : (m * κ : ℕ) ≡ m * kMin p m nV d [MOD p] := hq.trans hq'.symm
    have h2 : (p : ℤ) ∣ (m : ℤ) * ((κ : ℤ) - kMin p m nV d) := by
      rw [mul_sub]
      exact_mod_cast (Nat.modEq_iff_dvd.1 h1.symm)
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    exact (hpZ.dvd_or_dvd h2).resolve_left fun h => hpm (Int.natCast_dvd_natCast.1 h)
  have hcop : IsCoprime (2 : ℤ) p := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
    exact_mod_cast this
  exact hcop.mul_dvd hd2 hdp

/-! ### The leaf test -/

/-- `Σ z · F u` over the pairs of class sizes `zs` and shifted values `us`. -/
def wTot (F : ℕ → ℕ) : List ℕ → List ℕ → ℕ
  | z :: zs, u :: us => z * F u + wTot F zs us
  | _, _ => 0

/-- No admissible weights fit the shifted values `us` (offset `m`) on classes of sizes `zs`:
some value has none, or `k` is outside `[L, H]` or `≢ L (mod 2p)`. -/
def wKilled (p m nV k : ℕ) (zs us : List ℕ) : Bool :=
  (us.any fun u => Nat.blt m (kMin p m nV (ndist m u))) ||
    Nat.blt k (wTot (fun u => kMin p m nV (ndist m u)) zs us) ||
    Nat.blt (wTot (fun u => kMax p m nV (ndist m u)) zs us) k ||
    !Nat.beq ((k - wTot (fun u => kMin p m nV (ndist m u)) zs us) % (2 * p)) 0

theorem wTot_eq (F : ℕ → ℕ) (G : ℤ → ℕ) {C : ℕ} (τ : ℕ → ℤ)
    (hFG : ∀ x : ℤ, |x| ≤ C → F (shiftVal C x) = G x) :
    ∀ cls : List (ℕ × ℕ), (∀ cz ∈ cls, |τ cz.1| ≤ C) →
      wTot F (cls.map Prod.snd) (cls.map fun cz => shiftVal C (τ cz.1)) =
        wsumN (fun r => G (τ r)) cls
  | [], _ => rfl
  | (r, z) :: cls, h => by
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.map_cons, wTot, wsumN, hFG _ h.1, wTot_eq F G τ hFG cls h.2]

/-! ### The search with a leaf test -/

/-- `valSearch` whose leaves are also killed when `X` holds on the shifted values. -/
def xSearch (X : List ℕ → Bool) (Ws : List (List (List ℕ))) (C QN k ST : ℕ) (T : ℤ) :
    List (ℕ × ℕ) → ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, pre, su, sq, ab, mm =>
    !CosetSearch.leafOK QN k ST su sq ab mm || (leafKilledN Ws T C pre.reverse || X pre.reverse)
  | (_, z) :: cls, rem, pre, su, sq, ab, mm =>
    allNat (fun u => !keepN C QN ST z rem su sq u ||
        xSearch X Ws C QN k ST T cls (Nat.sub rem z) (u :: pre) (Nat.add su (Nat.mul z u))
          (Nat.add sq (Nat.mul z (Nat.mul (ndist C u) (ndist C u))))
          (Nat.add ab (Nat.mul z (ndist C u))) (Nat.add mm (Nat.mul z (mmN C u))))
      (spanN C ST z rem su).1 (spanN C ST z rem su).2

theorem xSearch_cons (X : List ℕ → Bool) (Ws : List (List (List ℕ))) (C QN k ST : ℕ) (T : ℤ)
    (r z : ℕ) (cls : List (ℕ × ℕ)) (rem : ℕ) (pre : List ℕ) (su sq ab mm : ℕ) :
    xSearch X Ws C QN k ST T ((r, z) :: cls) rem pre su sq ab mm =
      allNat (fun u => !keepN C QN ST z rem su sq u ||
          xSearch X Ws C QN k ST T cls (rem - z) (u :: pre) (su + z * u)
            (sq + z * (ndist C u * ndist C u)) (ab + z * ndist C u) (mm + z * mmN C u))
        (spanN C ST z rem su).1 (spanN C ST z rem su).2 := rfl

/-- `xSearch` is sound: a choice `τ` on the classes that meets the demands is killed at some
shift or by `X`. -/
theorem xSearch_sound {X : List ℕ → Bool} {Ws : List (List (List ℕ))} {C QN k ST : ℕ} {T : ℤ}
    (τ : ℕ → ℤ) :
    ∀ (cls : List (ℕ × ℕ)) (rem : ℕ) (pre : List ℕ) (su sq ab mm : ℕ),
      xSearch X Ws C QN k ST T cls rem pre su sq ab mm = true →
      rem = wsumN (fun _ => 1) cls → (∀ cz ∈ cls, |τ cz.1| ≤ C) →
      su + wsumN (fun r => shiftVal C (τ r)) cls = ST →
      sq + wsumN (fun r => (τ r).natAbs * (τ r).natAbs) cls = QN →
      ab + wsumN (fun r => (τ r).natAbs) cls ≤ k →
      (k - (ab + wsumN (fun r => (τ r).natAbs) cls)) % 2 = 0 →
      k ≤ mm + wsumN (fun r => mmN C (shiftVal C (τ r))) cls →
      leafKilled Ws T (unshift C (pre.reverse ++ cls.map fun cz => shiftVal C (τ cz.1))) = true ∨
        X (pre.reverse ++ cls.map fun cz => shiftVal C (τ cz.1)) = true
  | [], _, pre, su, sq, ab, mm, h, _, _, hs, hq, ha, hp, hm => by
    simp only [wsumN, add_zero] at hs hq ha hp hm
    have hl : CosetSearch.leafOK QN k ST su sq ab mm = true := by
      simp only [CosetSearch.leafOK, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]
      exact ⟨⟨⟨⟨hs, hq⟩, ha⟩, hm⟩, hp⟩
    simp only [xSearch, hl, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
    simp only [List.map_nil, List.append_nil]
    rcases h with h | h
    · exact Or.inl (leafKilled_of_leafKilledN h)
    · exact Or.inr h
  | (r, z) :: cls, rem, pre, su, sq, ab, mm, h, hr, hc, hs, hq, ha, hp, hm => by
    simp only [List.mem_cons, forall_eq_or_imp] at hc
    simp only [wsumN, mul_one] at hr hs hq ha hp hm
    have hnd := ndist_shiftVal hc.1
    have hu2 := shiftVal_le hc.1
    have hW := wsumN_shift_le τ cls hc.2
    have hcs := rest_cs τ cls hc.2
    have hR : rem - z = wsumN (fun _ => 1) cls := by omega
    have e1 : ST - (su + z * shiftVal C (τ r)) = wsumN (fun r => shiftVal C (τ r)) cls := by
      omega
    have e2 : QN - (sq + z * ((τ r).natAbs * (τ r).natAbs)) =
        wsumN (fun r => (τ r).natAbs * (τ r).natAbs) cls := by
      omega
    have hkeep : keepN C QN ST z rem su sq (shiftVal C (τ r)) = true := by
      simp only [keepN_eq, Bool.and_eq_true, Nat.ble_eq, hnd, hR, e1, e2]
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, hcs⟩
    have hspan : (spanN C ST z rem su).1 ≤ shiftVal C (τ r) ∧
        shiftVal C (τ r) < (spanN C ST z rem su).1 + (spanN C ST z rem su).2 := by
      rw [spanN_eq]
      split_ifs with hz
      · exact ⟨Nat.zero_le _, by omega⟩
      · have hz' : 0 < z := Nat.pos_of_ne_zero hz
        have h1 : (ST - su - 2 * C * (rem - z) + z - 1) / z ≤ shiftVal C (τ r) := by
          refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hz').2 ?_)
          have e : (shiftVal C (τ r)).succ * z = z * shiftVal C (τ r) + z := by
            rw [Nat.succ_mul, Nat.mul_comm]
          rw [e, hR]
          omega
        have h2 : shiftVal C (τ r) ≤ (ST - su) / z := by
          rw [Nat.le_div_iff_mul_le hz', mul_comm]
          omega
        dsimp only
        exact ⟨h1, by omega⟩
    simp only [xSearch_cons, allNat_iff] at h
    have hx := h _ hspan.1 hspan.2
    rw [hkeep, Bool.not_true, Bool.false_or] at hx
    have ih := xSearch_sound τ cls _ _ _ _ _ _ hx hR hc.2 (by omega) (by rw [hnd]; omega)
      (by rw [hnd]; omega) (by rw [hnd]; omega) (by omega)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.map_cons]
      using ih

/-! ### The search on numbers -/

/-- The coset search of `CosetSearch.cosetCheck` on `0, …, v − 1` with the W leaf test for the
prime `p` (fibres of size `c`). -/
def wCheck (p nV v : ℕ) (add : ℕ → ℕ → ℕ) (c k : ℕ) (lam : ℤ) (t : ℕ) (s : ℤ) : Bool :=
  cycLabelsOK v add t &&
    xSearch (wKilled p c nV k ((sortedCls v add t).map Prod.snd)) (shiftWs v add t) c
      (k + lam * (c - 1)).toNat k (s + c * v).toNat (lam * c)
      (sortedCls v add t) (wsumN (fun _ => 1) (sortedCls v add t)) [] 0 0 0 0

/-- `wCheck` is `true` only if no `f` as in `cosetCheck_sound` has admissible weights `κ` with
`Σ κ = k`. -/
theorem wCheck_sound {p nV v : ℕ} {add : ℕ → ℕ → ℕ} {c k : ℕ} {lam : ℤ} {t : ℕ} {s : ℤ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpc : ¬ p ∣ c)
    (h : wCheck p nV v add c k lam t s = true) (f : ℕ → ℤ) (hb : ∀ y < v, |f y| ≤ c)
    (hinv : ∀ y < v, f (mulIdx add y t t) = f y) (hs : ∑ y ∈ Finset.range v, f y = s)
    (hq : ∑ y ∈ Finset.range v, f y * f y = k + lam * ((c : ℤ) - 1))
    (ha : ∑ y ∈ Finset.range v, |f y| ≤ k)
    (hp' : ((k : ℤ) - ∑ y ∈ Finset.range v, |f y|) % 2 = 0)
    (hm : (k : ℤ) ≤ ∑ y ∈ Finset.range v, maxMarked c (f y))
    (hadd : ∀ y g, y < v → g < v → add y g < v)
    (hcorr : ∀ g, 0 < g → g < v → ∑ y ∈ Finset.range v, f y * f (add y g) = lam * c)
    (κ : ℕ → ℕ) (hκ : ∀ y < v, okB p c nV (f y).natAbs (κ y) = true)
    (hκs : ∑ y ∈ Finset.range v, (κ y : ℤ) = k) :
    False := by
  simp only [wCheck, Bool.and_eq_true] at h
  obtain ⟨hl, hv⟩ := h
  have hlab := labelsOK_spec (f := f) hl hinv
  have hperm : (sortedCls v add t).Perm (classes v (cycLab v add t) (cycDist v add t)) :=
    perm_sortBySize _
  have hw (F : ℤ → ℤ) :
      wsum (fun r => F (f r)) (sortedCls v add t) = ∑ y ∈ Finset.range v, F (f y) := by
    rw [wsum_perm _ hperm, sum_range_eq_wsum hlab F]
  have hkeys : (classes v (cycLab v add t) (cycDist v add t)).map Prod.fst =
      roots v (cycDist v add t) := by
    simp [classes, List.map_map, Function.comp_def]
  have hrs : ((sortedCls v add t).map Prod.fst).Perm (roots v (cycDist v add t)) := by
    rw [← hkeys]
    exact hperm.map Prod.fst
  have hnodup : ((sortedCls v add t).map Prod.fst).Nodup :=
    hrs.nodup_iff.2 (List.nodup_range.filter _)
  have hroot : ∀ y < v, cycLab v add t y ∈ (sortedCls v add t).map Prod.fst := fun y hy =>
    hrs.mem_iff.2 (by
      simp only [roots, List.mem_filter, List.mem_range, beq_iff_eq]
      exact ⟨(hlab y hy).1, (hlab y hy).2.1⟩)
  have hlt : ∀ cz ∈ sortedCls v add t, cz.1 < v := fun cz hcz => by
    have h := hrs.mem_iff.1 (List.mem_map_of_mem (f := Prod.fst) hcz)
    simp only [roots, List.mem_filter, List.mem_range] at h
    exact h.1
  have hb' : ∀ cz ∈ sortedCls v add t, |f cz.1| ≤ c := fun cz hcz => hb _ (hlt cz hcz)
  have hv1 : wsum (fun _ => 1) (sortedCls v add t) = v := by
    rw [hw fun _ => 1]
    simp
  have hsu : wsumN (fun r => shiftVal c (f r)) (sortedCls v add t) = (s + c * v).toNat := by
    have e : (wsumN (fun r => shiftVal c (f r)) (sortedCls v add t) : ℤ) = s + c * v := by
      rw [natCast_wsumN_shift f _ hb', hv1, ← hs]
      exact congrArg (· + (c : ℤ) * v) (hw fun x => x)
    rw [← e, Int.toNat_natCast]
  have hsq : wsumN (fun r => (f r).natAbs * (f r).natAbs) (sortedCls v add t) =
      (k + lam * (c - 1)).toNat := by
    have e : (wsumN (fun r => (f r).natAbs * (f r).natAbs) (sortedCls v add t) : ℤ) =
        k + lam * (c - 1) := by
      rw [natCast_wsumN_sq, ← hq]
      exact hw fun x => x * x
    rw [← e, Int.toNat_natCast]
  have hab : (wsumN (fun r => (f r).natAbs) (sortedCls v add t) : ℤ) =
      ∑ y ∈ Finset.range v, |f y| := by
    rw [natCast_wsumN_abs]
    exact hw fun x => |x|
  have hmm : (k : ℤ) ≤ wsumN (fun r => mmN c (shiftVal c (f r))) (sortedCls v add t) := by
    rw [natCast_wsumN]
    refine hm.trans (le_of_eq_of_le (hw fun x => maxMarked c x).symm ?_)
    exact wsum_mono _ fun cz hcz => maxMarked_le_mmN (hb' cz hcz)
  rw [← hab] at ha hp'
  have hk := xSearch_sound f _ _ [] 0 0 0 0 hv rfl hb' (by rw [zero_add, hsu])
    (by rw [zero_add, hsq]) (by rw [zero_add]; exact_mod_cast ha) (by rw [zero_add]; omega)
    (by rw [zero_add]; exact_mod_cast hmm)
  simp only [List.reverse_nil, List.nil_append] at hk
  rcases hk with hk | hk
  · have hsl : unshift c ((sortedCls v add t).map fun cz => shiftVal c (f cz.1)) =
        ((sortedCls v add t).map Prod.fst).map f := by
      simp only [unshift, List.map_map]
      refine List.map_congr_left fun cz hcz => ?_
      simp only [Function.comp_apply]
      rw [natCast_shiftVal (hb' cz hcz)]
      ring
    rw [hsl] at hk
    simp only [leafKilled, shiftWs, List.any_eq_true, List.mem_map, bne_iff_ne, ne_eq] at hk
    obtain ⟨_, ⟨g, hgm, rfl⟩, hne⟩ := hk
    have hgv : g < v ∧ g ≠ 0 := by
      simp only [roots, List.mem_filter, List.mem_range, bne_iff_ne, ne_eq] at hgm
      exact ⟨hgm.1.1, hgm.2⟩
    apply hne
    rw [corrW_weights hnodup hroot (fun y hy => hroot _ (hadd y g hy hgv.1)) f,
      ← hcorr g (Nat.pos_of_ne_zero hgv.2) hgv.1]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_range] at hy
    rw [← (hlab y hy).2.2, ← (hlab _ (hadd y g hy hgv.1)).2.2]
  · -- the W test: the weights' bounds and residue, summed over the elements
    have hspec := fun y (hy : y < v) => okB_spec hp hp2 hpc (hκ y hy)
    have hFlo : ∀ x : ℤ, |x| ≤ c → kMin p c nV (ndist c (shiftVal c x)) = kMin p c nV x.natAbs :=
      fun x hx => by rw [ndist_shiftVal hx]
    have hFhi : ∀ x : ℤ, |x| ≤ c → kMax p c nV (ndist c (shiftVal c x)) = kMax p c nV x.natAbs :=
      fun x hx => by rw [ndist_shiftVal hx]
    have hL := wTot_eq (fun u => kMin p c nV (ndist c u)) (fun x => kMin p c nV x.natAbs) f
      hFlo _ hb'
    have hH := wTot_eq (fun u => kMax p c nV (ndist c u)) (fun x => kMax p c nV x.natAbs) f
      hFhi _ hb'
    have hLz : (wsumN (fun r => kMin p c nV (f r).natAbs) (sortedCls v add t) : ℤ) =
        ∑ y ∈ Finset.range v, (kMin p c nV (f y).natAbs : ℤ) := by
      rw [natCast_wsumN]
      exact hw fun x => (kMin p c nV x.natAbs : ℤ)
    have hHz : (wsumN (fun r => kMax p c nV (f r).natAbs) (sortedCls v add t) : ℤ) =
        ∑ y ∈ Finset.range v, (kMax p c nV (f y).natAbs : ℤ) := by
      rw [natCast_wsumN]
      exact hw fun x => (kMax p c nV x.natAbs : ℤ)
    have hLk : ∑ y ∈ Finset.range v, (kMin p c nV (f y).natAbs : ℤ) ≤ k := by
      rw [← hκs]
      exact Finset.sum_le_sum fun y hy => by
        exact_mod_cast (hspec y (Finset.mem_range.1 hy)).1
    have hkH : (k : ℤ) ≤ ∑ y ∈ Finset.range v, (kMax p c nV (f y).natAbs : ℤ) := by
      rw [← hκs]
      exact Finset.sum_le_sum fun y hy => by
        exact_mod_cast (hspec y (Finset.mem_range.1 hy)).2.1
    have hdvd : (2 * p : ℤ) ∣ (k : ℤ) - ∑ y ∈ Finset.range v, (kMin p c nV (f y).natAbs : ℤ) := by
      rw [← hκs, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun y hy => (hspec y (Finset.mem_range.1 hy)).2.2
    set L := wTot (fun u => kMin p c nV (ndist c u)) ((sortedCls v add t).map Prod.snd)
      ((sortedCls v add t).map fun cz => shiftVal c (f cz.1)) with hLdef
    set H := wTot (fun u => kMax p c nV (ndist c u)) ((sortedCls v add t).map Prod.snd)
      ((sortedCls v add t).map fun cz => shiftVal c (f cz.1)) with hHdef
    have hLk' : L ≤ k := by
      have : (L : ℤ) ≤ k := by rw [hL, hLz]; exact hLk
      exact_mod_cast this
    have hkH' : k ≤ H := by
      have : (k : ℤ) ≤ H := by rw [hH, hHz]; exact hkH
      exact_mod_cast this
    have hmod : (k - L) % (2 * p) = 0 := by
      refine Nat.mod_eq_zero_of_dvd ?_
      have : ((2 * p : ℕ) : ℤ) ∣ ((k - L : ℕ) : ℤ) := by
        rw [Nat.cast_sub hLk', hL, hLz]
        exact_mod_cast hdvd
      exact Int.natCast_dvd_natCast.1 this
    have hany : (((sortedCls v add t).map fun cz => shiftVal c (f cz.1)).any
        fun u => Nat.blt c (kMin p c nV (ndist c u))) = false := by
      rw [List.any_eq_false]
      intro u hu
      obtain ⟨cz, hcz, rfl⟩ := List.mem_map.1 hu
      have h1 := hspec cz.1 (hlt cz hcz)
      have h2 := (okK_iff.1 (okK_of_okB (hκ cz.1 (hlt cz hcz)))).2.1
      rw [ndist_shiftVal (hb' cz hcz)]
      simp only [Nat.blt_eq, not_lt]
      omega
    have e1 : Nat.blt k L = false := Bool.eq_false_iff.2 fun h => by rw [Nat.blt_eq] at h; omega
    have e2 : Nat.blt H k = false := Bool.eq_false_iff.2 fun h => by rw [Nat.blt_eq] at h; omega
    have e3 : Nat.beq ((k - L) % (2 * p)) 0 = true := by rw [Nat.beq_eq]; exact hmod
    rw [wKilled, ← hLdef, ← hHdef, hany, e1, e2, e3] at hk
    exact absurd hk (by decide)

end SliceW

open CosetSearch OrbitSearch SliceW

/-! ### Soundness on a group -/

section Group

variable {H : Type*} [AddCommGroup H] [Fintype H] [Indexed H]

/-- If `wCheck` holds on `H`'s numbers, no `a : H → ℤ` fixed by `x ↦ t x` that meets what C3 and
C7 demand of coset sums with fibres of size `c`, has `Σ a = s` and admissible weights `κ` with
`Σ κ = k` exists. -/
theorem false_of_wCheck {p nV c k : ℕ} {lam : ℤ} {t : ℕ} {s : ℤ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpc : ¬ p ∣ c)
    (h : wCheck p nV (Indexed.size H) (Indexed.addIdx H) c k lam t s = true) {a : H → ℤ}
    (hd : Demands c k lam a) (hm : (k : ℤ) ≤ ∑ x, maxMarked c (a x))
    (ht : ∀ x, a (t • x) = a x) (hs : ∑ x, a x = s) (κ : H → ℕ)
    (hκ : ∀ x, okB p c nV (a x).natAbs (κ x) = true) (hκs : ∑ x, (κ x : ℤ) = k) : False := by
  classical
  let f : ℕ → ℤ := fun y =>
    if hy : y < Indexed.size H then a (Indexed.equiv.symm ⟨y, hy⟩) else 0
  let κ' : ℕ → ℕ := fun y =>
    if hy : y < Indexed.size H then κ (Indexed.equiv.symm ⟨y, hy⟩) else 0
  have hfe (x : H) : f (Indexed.equiv x) = a x := by simp [f]
  have hκe (x : H) : κ' (Indexed.equiv x) = κ x := by simp [κ']
  have hsurj (y : ℕ) (hy : y < Indexed.size H) : ∃ x : H, (Indexed.equiv x : ℕ) = y :=
    ⟨Indexed.equiv.symm ⟨y, hy⟩, by simp⟩
  have hsum (F : ℤ → ℤ) : ∑ y ∈ Finset.range (Indexed.size H), F (f y) = ∑ x, F (a x) := by
    rw [← sum_equiv (G := H) fun y => F (f y)]
    simp only [hfe]
  refine wCheck_sound hp hp2 hpc h f (fun y hy => ?_) (fun y hy => ?_) ?_ ?_ ?_ ?_ ?_
    (fun y g hy hg => ?_) (fun g hg0 hg => ?_) κ' (fun y hy => ?_) ?_
  · obtain ⟨x, rfl⟩ := hsurj y hy
    rw [hfe]
    exact hd.bound x
  · obtain ⟨x, rfl⟩ := hsurj y hy
    rw [← Indexed.equiv_nsmul x t t le_rfl, hfe, hfe, ht]
  · rw [← hs]
    exact hsum fun x => x
  · rw [hsum fun x => x * x]
    exact hd.sq
  · rw [hsum fun x => |x|]
    exact hd.abs
  · rw [hsum fun x => |x|]
    exact hd.parity
  · rw [hsum fun x => maxMarked c x]
    exact hm
  · obtain ⟨x, rfl⟩ := hsurj y hy
    obtain ⟨x', rfl⟩ := hsurj g hg
    rw [← Indexed.equiv_add]
    exact (Indexed.equiv _).isLt
  · obtain ⟨gH, rfl⟩ := hsurj g hg
    have hne : gH ≠ 0 := by
      rintro rfl
      rw [Indexed.equiv_zero] at hg0
      omega
    rw [← hd.corr gH hne,
      ← sum_equiv (G := H) fun y => f y * f (Indexed.addIdx H y (Indexed.equiv gH))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Indexed.equiv_add, hfe, hfe]
  · obtain ⟨x, rfl⟩ := hsurj y hy
    rw [hfe, hκe]
    exact hκ x
  · rw [← hκs, ← sum_equiv (G := H) fun y => (κ' y : ℤ)]
    simp only [hκe]

end Group

/-! ### Slice weights of an SDS on `ZMod p × V` -/

namespace SliceW

variable {V : Type*} [AddCommGroup V] [Fintype V] {p : ℕ} [hp : Fact p.Prime]

theorem sum_fibre_fst (F : ZMod p × V → ℤ) (j : ZMod p) :
    ∑ x ∈ fibre (AddMonoidHom.fst (ZMod p) V) j, F x = ∑ y, F (j, y) := by
  classical
  rw [fibre, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem abs_sign_eq_mul (s : SignType) : |(s : ℤ)| = (s : ℤ) * s := by
  cases s <;> simp

/-- S at `i = j`, `g = 0`: the slice `j` (marked count `κ`, sum `z`) has an admissible weight. -/
theorem okK_marked {k : ℕ} {lam : ℤ} {D : ZMod p × V → SignType} (hD : IsSDS k lam D)
    (hpn : (p : ℤ) ∣ k - lam) (hpn2 : ¬ (p : ℤ) ^ 2 ∣ k - lam) (hpV : ¬ p ∣ Fintype.card V)
    (j : ZMod p) :
    okK p (Fintype.card V) (contract (AddMonoidHom.fst (ZMod p) V) D j).natAbs
      (marked (AddMonoidHom.fst (ZMod p) V) D j) = true := by
  classical
  set φ := AddMonoidHom.fst (ZMod p) V
  set m := Fintype.card V
  have hfib : (fibre φ j).card = m := by
    refine card_fibre_eq (φ := φ) (fun i => ⟨(i, 0), rfl⟩) (c := m) ?_ j
    rw [Fintype.card_prod, ZMod.card, mul_comm]
  have hz : contract φ D j = ∑ y, (D (j, y) : ℤ) := sum_fibre_fst (fun x => (D x : ℤ)) j
  have hk : (marked φ D j : ℤ) = ∑ y, (D (j, y) : ℤ) * D (j, y) := by
    rw [marked_eq_sum_abs, sum_fibre_fst (fun x => |(D x : ℤ)|) j]
    exact Finset.sum_congr rfl fun y _ => abs_sign_eq_mul _
  have hS := Slice.slice_congr (hD.autocorr) hpn hpn2
    (fun h => hpV (Int.natCast_dvd_natCast.1 h)) j j 0
  simp only [add_zero] at hS
  rw [← hk, ← hz] at hS
  have hle := abs_contract_le_marked φ D j
  have hkm : marked φ D j ≤ m := hfib ▸ marked_le_card φ D j
  have hpar := even_marked_sub_contract φ D j
  rw [okK_iff]
  refine ⟨?_, hkm, ?_, ?_⟩
  · have : ((contract φ D j).natAbs : ℤ) ≤ marked φ D j := by
      rw [Int.natCast_natAbs]; exact hle
    exact_mod_cast this
  · obtain ⟨r, hr⟩ := hpar
    have : ((marked φ D j + (contract φ D j).natAbs : ℕ) : ℤ) % 2 = 0 := by
      push_cast
      rcases abs_choice (contract φ D j) with h | h <;> rw [h] <;> omega
    exact_mod_cast this
  · have hsq : (((contract φ D j).natAbs * (contract φ D j).natAbs : ℕ) : ℤ) =
        contract φ D j * contract φ D j := natCast_natAbs_sq _
    have h1 : (((contract φ D j).natAbs * (contract φ D j).natAbs : ℕ) : ℤ) ≡
        ((m * marked φ D j : ℕ) : ℤ) [ZMOD p] := by
      rw [hsq, Int.modEq_iff_dvd]
      push_cast
      exact hS
    unfold Int.ModEq at h1
    rw [← Int.natCast_mod, ← Int.natCast_mod] at h1
    exact_mod_cast h1.symm

/-- B1's defect budget (R77) for an SDS slice: `T = (m κ − z²)/p ≤ (m − 1) min(n_V, ⌊2κ/p⌋)`.
For `g ≠ 0` the defect `d(g) = (κ − c(g))/p` is an integer (S), `≤ 2κ/p` (`c(g) ≥ −κ`) and
`≤ n_V` (the defects of all slices at `g` add up to `n_V`), and `Σ_{g ≠ 0} d(g) = T`. -/
theorem okB_marked {k : ℕ} {lam : ℤ} {D : ZMod p × V → SignType} (hD : IsSDS k lam D)
    (hn : 0 < (k : ℤ) - lam) (hpn : (p : ℤ) ∣ k - lam) (hpn2 : ¬ (p : ℤ) ^ 2 ∣ k - lam)
    (hpV : ¬ p ∣ Fintype.card V) (j : ZMod p) :
    okB p (Fintype.card V) (((k : ℤ) - lam).toNat / p)
      (contract (AddMonoidHom.fst (ZMod p) V) D j).natAbs
      (marked (AddMonoidHom.fst (ZMod p) V) D j) = true := by
  classical
  have h0 := okK_marked hD hpn hpn2 hpV j
  rw [okB, h0, Bool.true_and, Nat.ble_eq]
  set φ := AddMonoidHom.fst (ZMod p) V
  set m := Fintype.card V with hm_def
  set a : ZMod p × V → ℤ := fun x => (D x : ℤ) with ha_def
  have ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then ((k : ℤ) - lam) else 0) + lam :=
    hD.autocorr
  set c : ZMod p → V → ℤ := fun i g => ∑ y, a (i, y + g) * a (i, y) with hc_def
  set kk : ZMod p → ℤ := fun i => ∑ y, a (i, y) * a (i, y) with hkk_def
  set z : ZMod p → ℤ := fun i => ∑ y, a (i, y) with hz_def
  have hpV' : ¬ (p : ℤ) ∣ (m : ℤ) := fun h => hpV (Int.natCast_dvd_natCast.1 h)
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.out
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hc0 (i : ZMod p) : c i 0 = kk i := by simp [hc_def, hkk_def]
  have hcong (i : ZMod p) (g : V) : (p : ℤ) ∣ kk i - c i g := by
    have hS (g : V) := Slice.slice_congr ha hpn hpn2 hpV' i i g
    have e : (m : ℤ) * (kk i - c i g) =
        (m * c i 0 - z i * z i) - (m * c i g - z i * z i) := by rw [hc0]; ring
    have h := dvd_sub (hS 0) (hS g)
    rw [← e] at h
    exact (hprime.dvd_or_dvd h).resolve_left hpV'
  have habs (i : ZMod p) (g : V) : |c i g| ≤ kk i :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun y _ => Slice.abs_mul_le_of_sign (D (i, y)) (D (i, y + g)))
  have hsumc (g : V) (hg : g ≠ 0) : ∑ i, c i g = lam := by
    have h := hD.2 ((0 : ZMod p), g) (by simp [hg])
    rw [Fintype.sum_prod_type] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [ha_def, Prod.mk_add_mk, add_zero]
    ring
  have hsumk : ∑ i, kk i = k := by
    have h := ha 0
    simp only [↓reduceIte, sub_add_cancel] at h
    rw [Fintype.sum_prod_type] at h
    rw [← h]
    simp [hkk_def]
  have hsumg : ∑ g, c j g = z j * z j := by
    simp only [hc_def, hz_def]
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, mul_comm]
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft y) _ _ fun g => rfl
  have hz : contract φ D j = z j := sum_fibre_fst (fun x => (D x : ℤ)) j
  have hk : (marked φ D j : ℤ) = kk j := by
    rw [marked_eq_sum_abs, sum_fibre_fst (fun x => |(D x : ℤ)|) j]
    exact Finset.sum_congr rfl fun y _ => abs_sign_eq_mul _
  set κ := marked φ D j
  set nV := ((k : ℤ) - lam).toNat / p
  have hdivN : p ∣ ((k : ℤ) - lam).toNat := by
    rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hn.le]; exact hpn
  have hnV : (p : ℤ) * nV = k - lam := by
    have e := Nat.mul_div_cancel' hdivN
    have e' : ((p * nV : ℕ) : ℤ) = (((k : ℤ) - lam).toNat : ℕ) := congrArg _ e
    rw [Int.toNat_of_nonneg hn.le] at e'
    exact_mod_cast e'
  set B := min nV (2 * κ / p)
  -- the bound per shift
  have hshift (g : V) (hg : g ≠ 0) : kk j - c j g ≤ p * B := by
    obtain ⟨e, he⟩ := hcong j g
    have hcl := abs_le.1 (habs j g)
    have he0 : 0 ≤ e := by nlinarith
    have hsum : ∑ i, (kk i - c i g) = k - lam := by
      rw [Finset.sum_sub_distrib, hsumk, hsumc g hg]
    have hle : kk j - c j g ≤ k - lam := by
      rw [← hsum]
      exact Finset.single_le_sum (fun i _ => sub_nonneg.2 (abs_le.1 (habs i g)).2)
        (Finset.mem_univ j)
    have heN : e.toNat ≤ nV := by
      have h1 : (p : ℤ) * e.toNat ≤ p * nV := by
        rw [Int.toNat_of_nonneg he0, hnV, ← he]; exact hle
      exact_mod_cast le_of_mul_le_mul_left h1 hp0
    have heK : e.toNat ≤ 2 * κ / p := by
      refine (Nat.le_div_iff_mul_le hp.out.pos).2 ?_
      have h1 : (e.toNat : ℤ) * p ≤ 2 * κ := by
        rw [Int.toNat_of_nonneg he0, mul_comm, ← he, hk]
        linarith
      exact_mod_cast h1
    have h2 : (e.toNat : ℤ) ≤ B := by exact_mod_cast le_min heN heK
    rw [he, ← Int.toNat_of_nonneg he0]
    exact mul_le_mul_of_nonneg_left h2 hp0.le
  -- summed over the shifts
  have hm1 : 1 ≤ m := Fintype.card_pos
  have htot : (m : ℤ) * kk j - z j * z j ≤ p * ((m - 1 : ℕ) * B) := by
    have e1 : (m : ℤ) * kk j - z j * z j = ∑ g, (kk j - c j g) := by
      rw [Finset.sum_sub_distrib, hsumg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have e2 : ∑ g, (kk j - c j g) = ∑ g ∈ Finset.univ.erase 0, (kk j - c j g) :=
      (Finset.sum_erase _ (by rw [hc0, sub_self])).symm
    rw [e1, e2]
    calc ∑ g ∈ Finset.univ.erase 0, (kk j - c j g)
        ≤ ∑ g ∈ Finset.univ.erase (0 : V), (p : ℤ) * B :=
          Finset.sum_le_sum fun g hg => hshift g (Finset.ne_of_mem_erase hg)
      _ = p * ((m - 1 : ℕ) * B) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            nsmul_eq_mul]
          ring
  refine Nat.div_le_of_le_mul (Nat.sub_le_iff_le_add.2 ?_)
  have hd : (((contract φ D j).natAbs * (contract φ D j).natAbs : ℕ) : ℤ) = z j * z j := by
    rw [natCast_natAbs_sq, hz]
  have : ((m * κ : ℕ) : ℤ) ≤ ((p * ((m - 1) * B) + (contract φ D j).natAbs *
      (contract φ D j).natAbs : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hm1] at hd ⊢
    rw [hd, hk]
    push_cast [Nat.cast_sub hm1] at htot
    linarith
  exact_mod_cast this

end SliceW

/-! ### Rows -/

open SliceW

/-- A row of rule W on any group of order `p·m`: `p` an odd prime, `p ∤ m`, `p ∥ n = k − λ`,
`n > 0`, `s² = k + λ (p m − 1)`; `t ≡ 1 (mod p)`, or C51's `t ≢ 1` with `t^r ≡ 1`, `r` odd and
every prime `q ∣ n` equal to `p` or `≡` a power of `t`. All by trial division. -/
def WRow (p m k : ℕ) (lam : ℤ) (t r : ℕ) (s : ℤ) : Prop :=
  IsPrimeTD p ∧ p ≠ 2 ∧ m % p ≠ 0 ∧ 0 < (k : ℤ) - lam ∧ ((k : ℤ) - lam) % p = 0 ∧
    ((k : ℤ) - lam) % (p * p) ≠ 0 ∧ s * s = k + lam * (((p * m : ℕ) : ℤ) - 1) ∧
    (t % p = 1 ∨ (t % p ≠ 1 ∧ t ^ r % p = 1 ∧ r % 2 = 1 ∧
      ∀ q ∈ List.range (((k : ℤ) - lam).toNat + 1), ((k : ℤ) - lam).toNat % q = 0 →
        IsPrimeTD q → q = p ∨ ∃ e ∈ List.range p, t % p = q ^ e % p))

instance (p m k : ℕ) (lam : ℤ) (t r : ℕ) (s : ℤ) : Decidable (WRow p m k lam t r s) := by
  unfold WRow; infer_instance

/-- The W search on `ZMod p` (as `Grp [p]`), fibres of size `m`. -/
def wSearch (p m k : ℕ) (lam : ℤ) (t : ℕ) (s : ℤ) : Bool :=
  onGrp [p] fun v add => wCheck p (((k : ℤ) - lam).toNat / p) v add m k lam t s

/-- Rule W: a row meeting `WRow` whose W search holds has no SDS. On `G ≅ ZMod p × V` the
coset sums along the projection to `ZMod p` have a translate fixed by `t` (C51, or trivially for
`t ≡ 1`), its sum is `±s` (C1), its slices' marked counts are admissible (`okK_marked`, S), and
negating turns `−s` into `s`. -/
theorem not_hasSDS_of_wRow {G : Type*} [AddCommGroup G] [Fintype G] {p m k : ℕ} {lam : ℤ}
    {t r : ℕ} {s : ℤ} (hcard : Fintype.card G = p * m) (h : WRow p m k lam t r s)
    (hs : wSearch p m k lam t s = true) : ¬ HasSDS G k lam := by
  classical
  intro hG
  obtain ⟨hpTD, hp2, hpm, hn, hpn, hpn2, hss, ht⟩ := h
  obtain ⟨hds, hchk⟩ := onGrp_spec hs
  have hpp := hpTD.prime
  have : Fact p.Prime := ⟨hpp⟩
  have hp1 : 1 < p := hpp.one_lt
  have hpm' : ¬ p ∣ m := fun h => hpm (Nat.mod_eq_zero_of_dvd h)
  obtain ⟨⟨e⟩, hS⟩ := Slice.exists_addEquiv_zmod_prod (G := G) (p := p) (m := m)
    (by rw [Nat.card_eq_fintype_card, hcard]) hpm'
  obtain ⟨D, hD⟩ := HasSDS.of_addEquiv e.symm hG
  have hV : Fintype.card (Slice.killedBy G m) = m := by rw [← Nat.card_eq_fintype_card, hS]
  let φ : ZMod p × Slice.killedBy G m →+ ZMod p := AddMonoidHom.fst _ _
  have hφ : Function.Surjective φ := fun i => ⟨(i, 0), rfl⟩
  have hcard' : Fintype.card (ZMod p × Slice.killedBy G m) = m * p := by
    rw [Fintype.card_prod, ZMod.card, hV, mul_comm]
  have hcardH : Fintype.card (ZMod p × Slice.killedBy G m) = m * Fintype.card (ZMod p) := by
    rw [ZMod.card]; exact hcard'
  have hpnZ : (p : ℤ) ∣ k - lam := Int.dvd_of_emod_eq_zero hpn
  have hpn2Z : ¬ (p : ℤ) ^ 2 ∣ k - lam := fun h => hpn2 (Int.emod_eq_zero_of_dvd (by
    rw [sq] at h; exact h))
  have hnz : (k : ℤ) - lam = (((k : ℤ) - lam).toNat : ℤ) := (Int.toNat_of_nonneg hn.le).symm
  have hpos : 0 < ((k : ℤ) - lam).toNat := by omega
  -- the translate fixed by `t`
  obtain ⟨b, hb⟩ : ∃ b : ZMod p, ∀ h,
      contract φ D ((t : ZMod p) * h + b) = contract φ D (h + b) := by
    rcases ht with ht1 | ⟨ht1, htr, hr, hq⟩
    · refine ⟨0, fun h => ?_⟩
      have h1 : (t : ZMod p) = 1 := by rw [← ZMod.natCast_mod, ht1, Nat.cast_one]
      rw [h1, one_mul]
    · have hmod1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp1
      have ht1' : (t : ZMod p) ≠ 1 := fun h1 => ht1 (by
        rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff'] at h1
        rwa [hmod1] at h1)
      have htr' : (t : ZMod p) ^ r = 1 := by
        rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', hmod1]
        exact htr
      exact hD.exists_translate_fixed_of_prime hp2 φ hφ hcard' hn ht1' htr' (Nat.odd_iff.2 hr)
        fun q hq' hqn => by
          rw [hnz, Int.natCast_dvd_natCast] at hqn
          rcases hq q (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hpos hqn)))
            (Nat.mod_eq_zero_of_dvd hqn) (isPrimeTD_of_prime hq') with h1 | ⟨e, -, he⟩
          · exact Or.inl h1
          · refine Or.inr ⟨e, ?_⟩
            rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']
            exact he
  have hfib := card_fibre_eq hφ hcardH
  have hc1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hcard
      have := (Fintype.card_pos : 0 < Fintype.card G)
      omega
    · exact h0
  set a := contract φ D
  have hdem : Demands m k lam a :=
    { bound := fun h => by
        have := abs_contract_le φ D h
        rwa [hfib] at this
      sq := by rw [hD.contract_sq φ, hfib 0, Nat.cast_sub hc1, Nat.cast_one]
      corr := fun g hg => by rw [hD.contract_autocorr φ g hg, hfib]
      abs := hD.sum_abs_contract_le φ
      parity := hD.sum_abs_contract_parity φ }
  have hmm : (k : ℤ) ≤ ∑ h, maxMarked m (a h) := by
    rw [← hD.sum_marked φ]
    refine Finset.sum_le_sum fun h _ => marked_le_maxMarked _ D h ?_
    have := marked_le_card φ D h
    rw [hfib] at this
    exact_mod_cast this
  have hok (h : ZMod p) :
      okB p m (((k : ℤ) - lam).toNat / p) (a h).natAbs (marked φ D h) = true := by
    have := okB_marked hD hn hpnZ hpn2Z (by rw [hV]; exact hpm') h
    rwa [hV] at this
  -- the fixed translate `a'` and its sum `±s`
  let a' : ZMod p → ℤ := fun h => a (h + b)
  let κ : ZMod p → ℕ := fun h => marked φ D (h + b)
  have hda : Demands m k lam a' := hdem.translate b
  have hma : (k : ℤ) ≤ ∑ h, maxMarked m (a' h) := by
    rw [Fintype.sum_equiv (Equiv.addRight b) (fun h => maxMarked m (a' h))
      (fun u => maxMarked m (a u)) fun _ => rfl]
    exact hmm
  have hκs : ∑ h, (κ h : ℤ) = k := by
    rw [Fintype.sum_equiv (Equiv.addRight b) (fun h => (κ h : ℤ))
      (fun u => (marked φ D u : ℤ)) fun _ => rfl]
    exact hD.sum_marked φ
  have hκ (h : ZMod p) : okB p m (((k : ℤ) - lam).toNat / p) (a' h).natAbs (κ h) = true :=
    hok (h + b)
  have hta : ∀ x : ZMod p, a' (t • x) = a' x := fun x => by
    simp only [a', nsmul_eq_mul]
    exact hb x
  have hv : ((p * m : ℕ) : ℤ) = m * Fintype.card (ZMod p) := by
    rw [ZMod.card]; push_cast; ring
  have hH1 : 1 ≤ Fintype.card (ZMod p) := Fintype.card_pos
  have hsq : (∑ h, a' h) * (∑ h, a' h) = s * s := by
    rw [sum_mul_sum_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    simp only [add_zero]
    rw [hda.sq, Finset.sum_congr rfl fun g hg => hda.corr g (Finset.ne_of_mem_erase hg),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hss,
      nsmul_eq_mul, Nat.cast_sub hH1, hv]
    push_cast
    ring
  have key : ∀ a' : ZMod p → ℤ, Demands m k lam a' → (k : ℤ) ≤ ∑ h, maxMarked m (a' h) →
      (∀ x : ZMod p, a' (t • x) = a' x) → ∑ h, a' h = s →
      (∀ h, okB p m (((k : ℤ) - lam).toNat / p) (a' h).natAbs (κ h) = true) → False :=
    fun a' h1 h2 h3 h4 h5 =>
    @false_of_wCheck (ZMod p) _ _ (Grp.indexed [p] hds) _ _ _ _ _ _ _ hpp hp2 hpm' hchk a' h1 h2
      h3 h4 κ h5 hκs
  rcases mul_self_eq_mul_self_iff.1 hsq with h1 | h1
  · exact key a' hda hma hta h1 hκ
  · have hna : ∀ x : ZMod p, -a' (t • x) = -a' x := fun x => by rw [hta]
    have hns : ∑ h, -a' h = s := by rw [Finset.sum_neg_distrib, h1, neg_neg]
    exact key (fun h => -a' h) hda.neg (by simpa only [maxMarked_neg] using hma) hna hns
      fun h => by rw [Int.natAbs_neg]; exact hκ h

end SignedDifferenceSets
