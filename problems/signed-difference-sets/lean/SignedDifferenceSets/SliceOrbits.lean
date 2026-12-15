module

public import SignedDifferenceSets.Ramified
public import SignedDifferenceSets.SliceWeights

/-!
# Rule T6 of family G3 (R77): slices are unions of multiplier orbits

On `G ≅ ZMod p × V` (`V = {x : m x = 0}`) with `p ∥ n`, `p ∤ m`, `n/p` prime to `|G|` and `∑ D`
prime to `m`, R and R-fix (`Ramified.exists_translate_slices_fixed`) give a translate of `D`
whose slices are fixed by `y ↦ u y` for `u ≡ 1 (mod p)`, `u ≡ p^f` on `V` and `u ≡ q^e` on `G`
for every other prime `q ∣ n`. So the `+1` and `−1` counts `(κ + |z|)/2`, `(κ − |z|)/2` of each
slice are sums over two disjoint families of `u`-cycles on `V`: a bit of `vMask`, the reach mask
(`OrbitSearch.reachMask`) of those cycles, computed on `Indexed`'s numbering of `G`.

`okT` adds this to `okB`; the W search (`SliceW.xSearch`) runs unchanged with the admissible
weights of `okT` (`wCheckG`: `SliceW.wCheck` for any predicate below `okK`).
`not_hasSDS_of_rRow` closes a row; the data is checked by `decide +kernel`.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace SliceT

open CosetSearch OrbitSearch SliceW

/-! ### The W search for any admissibility predicate below `okK` -/

/-- The weights `ok` admits for `|z| = d` on `m` points. -/
def kListG (ok : ℕ → ℕ → Bool) (m d : ℕ) : List ℕ := (List.range (m + 1)).filter (ok d)

/-- The least admitted weight (`m + 1` if none). -/
def kMinG (ok : ℕ → ℕ → Bool) (m d : ℕ) : ℕ := (kListG ok m d).foldr min (m + 1)

/-- The largest admitted weight (`0` if none). -/
def kMaxG (ok : ℕ → ℕ → Bool) (m d : ℕ) : ℕ := (kListG ok m d).foldr max 0

/-- An admitted weight lies in `[kMinG, kMaxG]` and is `≡ kMinG (mod 2p)`. -/
theorem okG_spec {ok : ℕ → ℕ → Bool} {p m d κ : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpm : ¬ p ∣ m)
    (hok : ∀ d κ, ok d κ = true → okK p m d κ = true) (h : ok d κ = true) :
    kMinG ok m d ≤ κ ∧ κ ≤ kMaxG ok m d ∧ (2 * p : ℤ) ∣ (κ : ℤ) - kMinG ok m d := by
  have hmem : κ ∈ kListG ok m d :=
    List.mem_filter.2 ⟨List.mem_range.2 (Nat.lt_succ_of_le (okK_iff.1 (hok _ _ h)).2.1), h⟩
  have hlo : kMinG ok m d ≤ κ := foldr_min_le _ _ hmem
  refine ⟨hlo, le_foldr_max _ _ hmem, ?_⟩
  have hκm := (okK_iff.1 (hok _ _ h)).2.1
  have hmin : ok d (kMinG ok m d) = true := by
    rcases foldr_min_mem (m + 1) (kListG ok m d) with h' | h'
    · exfalso
      have : kMinG ok m d = m + 1 := h'
      omega
    · exact (List.mem_filter.1 h').2
  obtain ⟨-, -, h2, hq⟩ := okK_iff.1 (hok _ _ h)
  obtain ⟨-, -, h2', hq'⟩ := okK_iff.1 (hok _ _ hmin)
  have hd2 : (2 : ℤ) ∣ (κ : ℤ) - kMinG ok m d := by omega
  have hdp : (p : ℤ) ∣ (κ : ℤ) - kMinG ok m d := by
    have h1 : (m * κ : ℕ) ≡ m * kMinG ok m d [MOD p] := hq.trans hq'.symm
    have h2 : (p : ℤ) ∣ (m : ℤ) * ((κ : ℤ) - kMinG ok m d) := by
      rw [mul_sub]
      exact_mod_cast (Nat.modEq_iff_dvd.1 h1.symm)
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    exact (hpZ.dvd_or_dvd h2).resolve_left fun h => hpm (Int.natCast_dvd_natCast.1 h)
  have hcop : IsCoprime (2 : ℤ) p := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
    exact_mod_cast this
  exact hcop.mul_dvd hd2 hdp

/-- `SliceW.wKilled` with the weights of `ok`. -/
def wKilledG (ok : ℕ → ℕ → Bool) (p m k : ℕ) (zs us : List ℕ) : Bool :=
  (us.any fun u => Nat.blt m (kMinG ok m (ndist m u))) ||
    Nat.blt k (wTot (fun u => kMinG ok m (ndist m u)) zs us) ||
    Nat.blt (wTot (fun u => kMaxG ok m (ndist m u)) zs us) k ||
    !Nat.beq ((k - wTot (fun u => kMinG ok m (ndist m u)) zs us) % (2 * p)) 0

/-- `SliceW.wCheck` with the weights of `ok`. -/
def wCheckG (ok : ℕ → ℕ → Bool) (p v : ℕ) (add : ℕ → ℕ → ℕ) (c k : ℕ) (lam : ℤ) (t : ℕ)
    (s : ℤ) : Bool :=
  cycLabelsOK v add t &&
    xSearch (wKilledG ok p c k ((sortedCls v add t).map Prod.snd)) (shiftWs v add t) c
      (k + lam * (c - 1)).toNat k (s + c * v).toNat (lam * c)
      (sortedCls v add t) (wsumN (fun _ => 1) (sortedCls v add t)) [] 0 0 0 0

/-- `wCheckG` is `true` only if no `f` as in `cosetCheck_sound` has weights `κ` admitted by `ok`
with `Σ κ = k`. -/
theorem wCheckG_sound {ok : ℕ → ℕ → Bool} {p v : ℕ} {add : ℕ → ℕ → ℕ} {c k : ℕ} {lam : ℤ}
    {t : ℕ} {s : ℤ} (hp : p.Prime) (hp2 : p ≠ 2) (hpc : ¬ p ∣ c)
    (hok : ∀ d κ, ok d κ = true → okK p c d κ = true)
    (h : wCheckG ok p v add c k lam t s = true) (f : ℕ → ℤ) (hb : ∀ y < v, |f y| ≤ c)
    (hinv : ∀ y < v, f (mulIdx add y t t) = f y) (hs : ∑ y ∈ Finset.range v, f y = s)
    (hq : ∑ y ∈ Finset.range v, f y * f y = k + lam * ((c : ℤ) - 1))
    (ha : ∑ y ∈ Finset.range v, |f y| ≤ k)
    (hp' : ((k : ℤ) - ∑ y ∈ Finset.range v, |f y|) % 2 = 0)
    (hm : (k : ℤ) ≤ ∑ y ∈ Finset.range v, maxMarked c (f y))
    (hadd : ∀ y g, y < v → g < v → add y g < v)
    (hcorr : ∀ g, 0 < g → g < v → ∑ y ∈ Finset.range v, f y * f (add y g) = lam * c)
    (κ : ℕ → ℕ) (hκ : ∀ y < v, ok (f y).natAbs (κ y) = true)
    (hκs : ∑ y ∈ Finset.range v, (κ y : ℤ) = k) :
    False := by
  simp only [wCheckG, Bool.and_eq_true] at h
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
  · have hspec := fun y (hy : y < v) => okG_spec hp hp2 hpc hok (hκ y hy)
    have hFlo : ∀ x : ℤ, |x| ≤ c → kMinG ok c (ndist c (shiftVal c x)) = kMinG ok c x.natAbs :=
      fun x hx => by rw [ndist_shiftVal hx]
    have hFhi : ∀ x : ℤ, |x| ≤ c → kMaxG ok c (ndist c (shiftVal c x)) = kMaxG ok c x.natAbs :=
      fun x hx => by rw [ndist_shiftVal hx]
    have hL := wTot_eq (fun u => kMinG ok c (ndist c u)) (fun x => kMinG ok c x.natAbs) f
      hFlo _ hb'
    have hH := wTot_eq (fun u => kMaxG ok c (ndist c u)) (fun x => kMaxG ok c x.natAbs) f
      hFhi _ hb'
    have hLz : (wsumN (fun r => kMinG ok c (f r).natAbs) (sortedCls v add t) : ℤ) =
        ∑ y ∈ Finset.range v, (kMinG ok c (f y).natAbs : ℤ) := by
      rw [natCast_wsumN]
      exact hw fun x => (kMinG ok c x.natAbs : ℤ)
    have hHz : (wsumN (fun r => kMaxG ok c (f r).natAbs) (sortedCls v add t) : ℤ) =
        ∑ y ∈ Finset.range v, (kMaxG ok c (f y).natAbs : ℤ) := by
      rw [natCast_wsumN]
      exact hw fun x => (kMaxG ok c x.natAbs : ℤ)
    have hLk : ∑ y ∈ Finset.range v, (kMinG ok c (f y).natAbs : ℤ) ≤ k := by
      rw [← hκs]
      exact Finset.sum_le_sum fun y hy => by
        exact_mod_cast (hspec y (Finset.mem_range.1 hy)).1
    have hkH : (k : ℤ) ≤ ∑ y ∈ Finset.range v, (kMaxG ok c (f y).natAbs : ℤ) := by
      rw [← hκs]
      exact Finset.sum_le_sum fun y hy => by
        exact_mod_cast (hspec y (Finset.mem_range.1 hy)).2.1
    have hdvd : (2 * p : ℤ) ∣ (k : ℤ) - ∑ y ∈ Finset.range v, (kMinG ok c (f y).natAbs : ℤ) := by
      rw [← hκs, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun y hy => (hspec y (Finset.mem_range.1 hy)).2.2
    set L := wTot (fun u => kMinG ok c (ndist c u)) ((sortedCls v add t).map Prod.snd)
      ((sortedCls v add t).map fun cz => shiftVal c (f cz.1)) with hLdef
    set H := wTot (fun u => kMaxG ok c (ndist c u)) ((sortedCls v add t).map Prod.snd)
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
        fun u => Nat.blt c (kMinG ok c (ndist c u))) = false := by
      rw [List.any_eq_false]
      intro u hu
      obtain ⟨cz, hcz, rfl⟩ := List.mem_map.1 hu
      have h1 := hspec cz.1 (hlt cz hcz)
      have h2 := (okK_iff.1 (hok _ _ (hκ cz.1 (hlt cz hcz)))).2.1
      rw [ndist_shiftVal (hb' cz hcz)]
      simp only [Nat.blt_eq, not_lt]
      omega
    have e1 : Nat.blt k L = false := Bool.eq_false_iff.2 fun h => by rw [Nat.blt_eq] at h; omega
    have e2 : Nat.blt H k = false := Bool.eq_false_iff.2 fun h => by rw [Nat.blt_eq] at h; omega
    have e3 : Nat.beq ((k - L) % (2 * p)) 0 = true := by rw [Nat.beq_eq]; exact hmod
    rw [wKilledG, ← hLdef, ← hHdef, hany, e1, e2, e3] at hk
    exact absurd hk (by decide)

/-- `false_of_wCheck` with the weights of `ok`. -/
theorem false_of_wCheckG {H : Type*} [AddCommGroup H] [Fintype H] [Indexed H]
    {ok : ℕ → ℕ → Bool} {p c k : ℕ} {lam : ℤ} {t : ℕ} {s : ℤ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpc : ¬ p ∣ c) (hok : ∀ d κ, ok d κ = true → okK p c d κ = true)
    (h : wCheckG ok p (Indexed.size H) (Indexed.addIdx H) c k lam t s = true) {a : H → ℤ}
    (hd : Demands c k lam a) (hm : (k : ℤ) ≤ ∑ x, maxMarked c (a x))
    (ht : ∀ x, a (t • x) = a x) (hs : ∑ x, a x = s) (κ : H → ℕ)
    (hκ : ∀ x, ok (a x).natAbs (κ x) = true) (hκs : ∑ x, (κ x : ℤ) = k) : False := by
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
  refine wCheckG_sound hp hp2 hpc hok h f (fun y hy => ?_) (fun y hy => ?_) ?_ ?_ ?_ ?_ ?_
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

/-! ### T6: the reach mask of the cycles on `V` -/

/-- `okB` and T6: the `+1`/`−1` counts `(κ ± d)/2`, in either order, are bit `P · W + N` of the
reach mask `R`. -/
def okT (R W p m nV d κ : ℕ) : Bool :=
  okB p m nV d κ &&
    (R.testBit ((κ + d) / 2 * W + (κ - d) / 2) || R.testBit ((κ - d) / 2 * W + (κ + d) / 2))

theorem okK_of_okT {R W p m nV d κ : ℕ} (h : okT R W p m nV d κ = true) :
    okK p m d κ = true := by
  simp only [okT, Bool.and_eq_true] at h
  exact okK_of_okB h.1

/-- `okT` from `okB` and the counts `P`, `N` of `+1` and `−1`. -/
theorem okT_of_counts {R W p m nV d κ P N : ℕ} (hB : okB p m nV d κ = true)
    (hR : R.testBit (P * W + N) = true) (hκ : κ = P + N) (hd : (d : ℤ) = |(P : ℤ) - N|) :
    okT R W p m nV d κ = true := by
  rw [okT, hB, Bool.true_and, Bool.or_eq_true]
  rcases abs_choice ((P : ℤ) - N) with h | h
  · have e1 : (κ + d) / 2 = P := by omega
    have e2 : (κ - d) / 2 = N := by omega
    left
    rw [e1, e2]
    exact hR
  · have e1 : (κ - d) / 2 = P := by omega
    have e2 : (κ + d) / 2 = N := by omega
    right
    rw [e1, e2]
    exact hR

/-- The classes of `y ↦ u y` whose roots lie in `V = {x : m x = 0}`. -/
def vClasses (v : ℕ) (add : ℕ → ℕ → ℕ) (u m : ℕ) : List (ℕ × ℕ) :=
  (classes v (cycLab v add u) (cycDist v add u)).filter fun cz => mulIdx add cz.1 m m == 0

/-- The reach mask of the cycles of `y ↦ u y` on `V`. -/
def vMask (v : ℕ) (add : ℕ → ℕ → ℕ) (u m W : ℕ) : ℕ := reachMask W (vClasses v add u m)

theorem cnt_filter (τ : ℕ → ℤ) {e : ℤ} (he : e ≠ 0) (P : ℕ × ℕ → Bool) :
    ∀ cls : List (ℕ × ℕ), (∀ cz ∈ cls, P cz = false → τ cz.1 = 0) →
      cnt τ e (cls.filter P) = cnt τ e cls
  | [], _ => rfl
  | (c, z) :: cls, h => by
    simp only [List.mem_cons, forall_eq_or_imp] at h
    have ih := cnt_filter τ he P cls h.2
    rw [List.filter_cons]
    by_cases hP : P (c, z) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hP), cnt, cnt, ih]
    · have hP' : P (c, z) = false := by simpa using hP
      have h1 : τ c = 0 := h.1 hP'
      rw [ite_eq_right_of_eq_false _ _ (eq_false hP), cnt, ih, h1,
        ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm he)), zero_add]

theorem wsum_ite_eq_cnt (τ : ℕ → ℤ) (e : ℤ) :
    ∀ cls : List (ℕ × ℕ), wsum (fun r => if τ r = e then 1 else 0) cls = (cnt τ e cls : ℤ)
  | [] => rfl
  | (c, z) :: cls => by
    rw [wsum, cnt, wsum_ite_eq_cnt τ e cls]
    split_ifs <;> push_cast <;> ring

/-- The number of `x` with `f x = e`. -/
def cntG {G : Type*} [Fintype G] (f : G → ℤ) (e : ℤ) : ℕ :=
  (Finset.univ.filter fun x => f x = e).card

/-- T6 on numbers: for `f` fixed by `x ↦ u x` and `0` off `V`, the counts of `1` and `−1` are a
bit of `vMask`. -/
theorem testBit_vMask {G : Type*} [AddCommGroup G] [Fintype G] [Indexed G] {u m W : ℕ}
    (hl : cycLabelsOK (Indexed.size G) (Indexed.addIdx G) u = true) (f : G → ℤ)
    (hf : ∀ x, f (u • x) = f x) (hfV : ∀ x, m • x ≠ 0 → f x = 0) :
    (vMask (Indexed.size G) (Indexed.addIdx G) u m W).testBit
      (cntG f 1 * W + cntG f (-1)) = true := by
  classical
  set v := Indexed.size G
  set add := Indexed.addIdx G
  let F : ℕ → ℤ := fun i => if hi : i < v then f (Indexed.equiv.symm ⟨i, hi⟩) else 0
  have hFe (x : G) : F (Indexed.equiv x) = f x := by simp [F, v]
  have hsurj (y : ℕ) (hy : y < v) : ∃ x : G, (Indexed.equiv x : ℕ) = y :=
    ⟨Indexed.equiv.symm ⟨y, hy⟩, by simp⟩
  have hinv : ∀ y < v, F (mulIdx add y u u) = F y := fun y hy => by
    obtain ⟨x, rfl⟩ := hsurj y hy
    rw [← Indexed.equiv_nsmul x u u le_rfl, hFe, hFe, hf]
  have hlab := labelsOK_spec (f := F) hl hinv
  have hcnt (e : ℤ) : cntG f e = cnt F e (classes v (cycLab v add u) (cycDist v add u)) := by
    have h : (cntG f e : ℤ) = cnt F e (classes v (cycLab v add u) (cycDist v add u)) := by
      rw [cntG, Finset.natCast_card_filter, ← wsum_ite_eq_cnt,
        ← sum_range_eq_wsum hlab (fun x => if x = e then 1 else 0),
        ← sum_equiv (G := G) fun i => if F i = e then (1 : ℤ) else 0]
      simp only [hFe]
    exact_mod_cast h
  have hoff : ∀ cz ∈ classes v (cycLab v add u) (cycDist v add u),
      (fun cz : ℕ × ℕ => mulIdx add cz.1 m m == 0) cz = false → F cz.1 = 0 := by
    intro cz hcz hP
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hcz
    change F r = 0
    have hrv : r < v := by
      simp only [roots, List.mem_filter, List.mem_range] at hr
      exact hr.1
    obtain ⟨x, hx⟩ := hsurj r hrv
    simp only [beq_eq_false_iff_ne, ne_eq] at hP
    rw [← hx, hFe]
    refine hfV x fun h0 => hP ?_
    rw [← hx, ← Indexed.equiv_nsmul x m m le_rfl, h0, Indexed.equiv_zero]
  have hb := testBit_reachMask W F (vClasses v add u m)
  rw [vClasses, cnt_filter F one_ne_zero _ _ hoff,
    cnt_filter F (e := -1) (by norm_num) _ _ hoff] at hb
  rw [hcnt, hcnt]
  exact hb

end SliceT

open CosetSearch OrbitSearch SliceW SliceT

/-! ### The slices of a translate fixed by `u` -/

section Slices

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {p m : ℕ} [hp : Fact p.Prime]

omit [Fintype G] [DecidableEq G] in
/-- `a • x = b • x` when `g x = 0` and `a ≡ b (mod g)`. -/
theorem nsmul_eq_of_mod_of_nsmul_eq_zero {x : G} {g a b : ℕ} (hx : g • x = 0)
    (h : a % g = b % g) : a • x = b • x := by
  have ho : addOrderOf x ∣ g := addOrderOf_dvd_of_nsmul_eq_zero hx
  rw [← mod_addOrderOf_nsmul x a, ← mod_addOrderOf_nsmul x b]
  exact congrArg (· • x) (Nat.ModEq.of_dvd ho h)

omit [Fintype G] [DecidableEq G] in
/-- `gcd(m, E) x = 0` when `m x = 0` and `E x = 0`. -/
theorem gcd_nsmul_eq_zero {x : G} {E : ℕ} (hm : m • x = 0) (hE : E • x = 0) :
    Nat.gcd m E • x = 0 :=
  addOrderOf_dvd_iff_nsmul_eq_zero.1
    (Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hm) (addOrderOf_dvd_of_nsmul_eq_zero hE))

/-- The slice `j` of `D` on `ZMod p × V`, as a function on `G` (`0` off `V`). -/
noncomputable def sliceOn (D : ZMod p × Slice.killedBy G m → SignType) (j : ZMod p) (x : G) : ℤ :=
  if hx : m • x = 0 then (D (j, ⟨x, hx⟩) : ℤ) else 0

omit hp in
theorem cntG_sliceOn [Fintype (Slice.killedBy G m)] (D : ZMod p × Slice.killedBy G m → SignType)
    (j : ZMod p) {e : ℤ} (he : e ≠ 0) :
    (cntG (sliceOn D j) e : ℤ) =
      ∑ y : Slice.killedBy G m, if (D (j, y) : ℤ) = e then 1 else 0 := by
  rw [cntG, Finset.natCast_card_filter]
  refine (Fintype.sum_of_injective (Subtype.val : Slice.killedBy G m → G) Subtype.val_injective
    _ _ (fun x hx => ?_) (fun y => ?_)).symm
  · have hx' : ¬ m • x = 0 := fun h => hx ⟨⟨x, h⟩, rfl⟩
    rw [sliceOn, dite_eq_right hx', ite_eq_right (Ne.symm he)]
  · have hy : m • (y : G) = 0 := y.2
    rw [sliceOn, dite_eq_left hy]

omit [DecidableEq G] in
/-- T6 for a slice fixed by `y ↦ u y`: `okT` holds with `G`'s reach mask. -/
theorem okT_slice [Indexed G] [Fintype (Slice.killedBy G m)] {k : ℕ} {lam : ℤ}
    {D : ZMod p × Slice.killedBy G m → SignType}
    (hD : IsSDS k lam D) (hn : 0 < (k : ℤ) - lam) (hpn : (p : ℤ) ∣ k - lam)
    (hpn2 : ¬ (p : ℤ) ^ 2 ∣ k - lam) (hpm : ¬ p ∣ m)
    (hV : Fintype.card (Slice.killedBy G m) = m) {u : ℕ}
    (hl : cycLabelsOK (Indexed.size G) (Indexed.addIdx G) u = true)
    (hu : Nat.Coprime u (Fintype.card G)) (hfix : ∀ j y, D (j, u • y) = D (j, y))
    (j : ZMod p) :
    okT (vMask (Indexed.size G) (Indexed.addIdx G) u m (m + 1)) (m + 1) p m
      (((k : ℤ) - lam).toNat / p) (contract (AddMonoidHom.fst (ZMod p) _) D j).natAbs
      (marked (AddMonoidHom.fst (ZMod p) _) D j) = true := by
  classical
  have hB := okB_marked hD hn hpn hpn2 (by rw [hV]; exact hpm) j
  rw [hV] at hB
  have hinj := Ramified.nsmul_injective_of_coprime (G := G) hu
  have hf : ∀ x, sliceOn D j (u • x) = sliceOn D j x := fun x => by
    by_cases hx : m • x = 0
    · have hux : m • (u • x) = 0 := by rw [smul_comm, hx, smul_zero]
      rw [sliceOn, sliceOn, dite_eq_left hux, dite_eq_left hx]
      have e : (⟨u • x, hux⟩ : Slice.killedBy G m) = u • ⟨x, hx⟩ := Subtype.ext (by simp)
      rw [e, hfix]
    · have hux : ¬ m • (u • x) = 0 := fun h => hx (hinj (by
        change u • m • x = u • 0
        rw [smul_comm u m x, h, smul_zero]))
      rw [sliceOn, sliceOn, dite_eq_right hux, dite_eq_right hx]
  have hfV : ∀ x, m • x ≠ 0 → sliceOn D j x = 0 := fun x hx => by rw [sliceOn, dite_eq_right hx]
  have hR := testBit_vMask (W := m + 1) hl (sliceOn D j) hf hfV
  have hP := cntG_sliceOn D j (e := 1) one_ne_zero
  have hN := cntG_sliceOn D j (e := -1) (by norm_num)
  set φ := AddMonoidHom.fst (ZMod p) (Slice.killedBy G m)
  have hz : contract φ D j = ∑ y, (D (j, y) : ℤ) :=
    sum_fibre_fst (fun x => (D x : ℤ)) j
  have hk : (marked φ D j : ℤ) = ∑ y, |(D (j, y) : ℤ)| := by
    rw [marked_eq_sum_abs, sum_fibre_fst (fun x => |(D x : ℤ)|) j]
  have hs1 (s : SignType) : (s : ℤ) = (if (s : ℤ) = 1 then 1 else 0) -
      (if (s : ℤ) = -1 then 1 else 0) := by
    cases s <;> simp
  have hs2 (s : SignType) : |(s : ℤ)| = (if (s : ℤ) = 1 then 1 else 0) +
      (if (s : ℤ) = -1 then 1 else 0) := by
    cases s <;> simp
  refine okT_of_counts hB hR ?_ ?_
  · have : (marked φ D j : ℤ) = cntG (sliceOn D j) 1 + cntG (sliceOn D j) (-1) := by
      rw [hk, hP, hN, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => hs2 _
    exact_mod_cast this
  · rw [Int.natCast_natAbs, hz, hP, hN, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun y _ => hs1 _)

end Slices

/-! ### Rows -/

/-- `vMask` on `Grp ms` (`0` unless every factor is positive). -/
def rMask (ms : List ℕ) (u m : ℕ) : ℕ :=
  if h : ∀ d ∈ ms, 0 < d then
    vMask (@Indexed.size (Grp ms) _ (Grp.indexed ms h))
      (@Indexed.addIdx (Grp ms) _ (Grp.indexed ms h)) u m (m + 1)
  else 0

/-- A row of rule T6 on `Grp ms` of order `p m`: `WRow` (rule W's data, C51's `t` on `ZMod p`),
`u ≡ 1 (mod p)` prime to `p m`, `s` prime to `m`, `u ≡ p^f (mod gcd(m, E))` with `E` the lcm of
the factors, and every prime `q ∣ n` other than `p` does not divide `p m` and has
`u ≡ q^e` modulo every factor. All by trial division. -/
def RRow (ms : List ℕ) (p m k : ℕ) (lam : ℤ) (t r : ℕ) (s : ℤ) (u f : ℕ) : Prop :=
  WRow p m k lam t r s ∧ u % p = 1 ∧ Nat.gcd u (p * m) = 1 ∧ Int.gcd s m = 1 ∧
    (∀ d ∈ ms, ms.foldr Nat.lcm 1 % d = 0) ∧
    u % Nat.gcd m (ms.foldr Nat.lcm 1) = p ^ f % Nat.gcd m (ms.foldr Nat.lcm 1) ∧
    ∀ q ∈ List.range (((k : ℤ) - lam).toNat + 1), ((k : ℤ) - lam).toNat % q = 0 →
      IsPrimeTD q → q = p ∨ ((p * m) % q ≠ 0 ∧
        ∃ e ∈ List.range (p * m), ∀ d ∈ ms, u % d = q ^ e % d)

instance (ms : List ℕ) (p m k : ℕ) (lam : ℤ) (t r : ℕ) (s : ℤ) (u f : ℕ) :
    Decidable (RRow ms p m k lam t r s u f) := by
  unfold RRow; infer_instance

/-- The T6 search: `Grp ms` has `p m` elements and checked `u`-cycles, and the W search on
`ZMod p` with the weights of `okT` holds. -/
def rSearch (ms : List ℕ) (p m k : ℕ) (lam : ℤ) (t : ℕ) (s : ℤ) (u : ℕ) : Bool :=
  onGrp ms (fun v add => v == p * m && cycLabelsOK v add u) &&
    onGrp [p] fun v add =>
      wCheckG (okT (rMask ms u m) (m + 1) p m (((k : ℤ) - lam).toNat / p)) p v add m k lam t s

/-- Rule T6: a row meeting `RRow` whose T6 search holds has no SDS. R-fix
(`Ramified.exists_translate_slices_fixed`) gives a translate whose slices are fixed by `u`, so
their marked counts pass `okT` (`okT_slice`); then the proof of `not_hasSDS_of_wRow`. -/
theorem not_hasSDS_of_rRow {ms : List ℕ} {p m k : ℕ} {lam : ℤ} {t r : ℕ} {s : ℤ} {u f : ℕ}
    (h : RRow ms p m k lam t r s u f) (hs : rSearch ms p m k lam t s u = true)
    (inst : Fintype (Grp ms)) : ¬ HasSDS (Grp ms) k lam := by
  classical
  intro hG
  obtain ⟨hW, hu1, hucop, hsm, hE, huV, hq⟩ := h
  obtain ⟨hpTD, hp2, hpm, hn, hpn, hpn2, hss, ht⟩ := hW
  simp only [rSearch, Bool.and_eq_true] at hs
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨hdsG, hG1⟩ := onGrp_spec hs1
  simp only [Bool.and_eq_true, beq_iff_eq] at hG1
  obtain ⟨hsize, hl⟩ := hG1
  let _ : Indexed (Grp ms) := Grp.indexed ms hdsG
  have hcard : Fintype.card (Grp ms) = p * m := by
    rw [Fintype.card_congr (Indexed.equiv (G := Grp ms)), Fintype.card_fin]
    exact hsize
  have hmask :
      rMask ms u m = vMask (Indexed.size (Grp ms)) (Indexed.addIdx (Grp ms)) u m (m + 1) :=
    dite_eq_left hdsG
  rw [hmask] at hs2
  obtain ⟨hds, hchk⟩ := onGrp_spec hs2
  have hpp := hpTD.prime
  have : Fact p.Prime := ⟨hpp⟩
  have hp1 : 1 < p := hpp.one_lt
  have hpm' : ¬ p ∣ m := fun h => hpm (Nat.mod_eq_zero_of_dvd h)
  obtain ⟨⟨e⟩, hS⟩ := Slice.exists_addEquiv_zmod_prod (G := Grp ms) (p := p) (m := m)
    (by rw [Nat.card_eq_fintype_card, hcard]) hpm'
  obtain ⟨D0, hD0⟩ := HasSDS.of_addEquiv e.symm hG
  have hV : Fintype.card (Slice.killedBy (Grp ms) m) = m := by
    rw [← Nat.card_eq_fintype_card, hS]
  have hcardP : Fintype.card (ZMod p × Slice.killedBy (Grp ms) m) = p * m := by
    rw [Fintype.card_prod, ZMod.card, hV]
  have hpnZ : (p : ℤ) ∣ k - lam := Int.dvd_of_emod_eq_zero hpn
  have hpn2Z : ¬ (p : ℤ) ^ 2 ∣ k - lam := fun h => hpn2 (Int.emod_eq_zero_of_dvd (by
    rw [sq] at h; exact h))
  have hnz : (k : ℤ) - lam = (((k : ℤ) - lam).toNat : ℤ) := (Int.toNat_of_nonneg hn.le).symm
  have hpos : 0 < ((k : ℤ) - lam).toNat := by omega
  have hpVZ : ¬ (p : ℤ) ∣ Fintype.card (Slice.killedBy (Grp ms) m) := by
    rw [hV]; exact fun h => hpm' (Int.natCast_dvd_natCast.1 h)
  -- the sum of `D0` is `±s`, prime to `m`
  have ha0 := hD0.autocorr
  have hsum0 : (∑ x, (D0 x : ℤ)) ^ 2 = s ^ 2 := by
    rw [sum_sq_of_autocorr ha0, hcardP, sq, hss]
    push_cast
    ring
  have hsV : IsCoprime (∑ x, (D0 x : ℤ)) (Fintype.card (Slice.killedBy (Grp ms) m) : ℤ) := by
    rw [hV]
    have hc : IsCoprime s (m : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 hsm
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsum0 with h | h
    · rw [h]; exact hc
    · rw [h]; exact hc.neg_left
  -- R-fix with `u`
  obtain ⟨c, hc⟩ := Ramified.exists_translate_slices_fixed ha0 (by omega) hpnZ hpn2Z hpVZ hsV
  have hucopP : Nat.Coprime u (Fintype.card (ZMod p × Slice.killedBy (Grp ms) m)) := by
    rw [hcardP]; exact hucop
  have hu1' : (u : ZMod p) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff', hu1, Nat.mod_eq_of_lt hp1]
  have hlcm : ∀ x : Grp ms, ms.foldr Nat.lcm 1 • x = 0 := fun x => by
    rw [Grp.nsmul_eq_of_mod (b := 0) ms (fun d hd => by rw [hE d hd, Nat.zero_mod]) x,
      zero_nsmul]
  have huV' : ∃ f : ℕ, ∀ y : Slice.killedBy (Grp ms) m, u • y = p ^ f • y :=
    ⟨f, fun y => Subtype.ext (by
      simp only [AddSubgroup.coe_nsmul]
      exact nsmul_eq_of_mod_of_nsmul_eq_zero
        (gcd_nsmul_eq_zero (m := m) (x := (y : Grp ms)) y.2 (hlcm y)) huV)⟩
  have hq' : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (k : ℤ) - lam → q ≠ p →
      ¬ (q : ℤ) ∣ Fintype.card (ZMod p × Slice.killedBy (Grp ms) m) ∧
        ∃ f : ℕ, ∀ x : ZMod p × Slice.killedBy (Grp ms) m, u • x = q ^ f • x := by
    intro q hq1 hqn hqp
    rw [hnz, Int.natCast_dvd_natCast] at hqn
    rcases hq q (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hpos hqn)))
      (Nat.mod_eq_zero_of_dvd hqn) (isPrimeTD_of_prime hq1) with h1 | ⟨hqv, e', -, he'⟩
    · exact absurd h1 hqp
    · refine ⟨?_, e', fun x => ?_⟩
      · rw [hcardP]
        exact fun h => hqv (Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.1 h))
      · apply e.injective
        rw [map_nsmul, map_nsmul]
        exact Grp.nsmul_eq_of_mod ms he' (e x)
  have hfix := hc u hucopP hu1' huV' hq'
  -- the translate `D` with slices fixed by `u`
  set D : ZMod p × Slice.killedBy (Grp ms) m → SignType := fun x => D0 (x.1, x.2 + c) with hDdef
  have hDfun : D = fun x => D0 (x + ((0 : ZMod p), c)) :=
    funext fun x => congrArg D0 (Prod.ext (by simp) (by simp))
  have hD : IsSDS k lam D := by rw [hDfun]; exact hD0.translate _
  have hDfix : ∀ j y, D (j, u • y) = D (j, y) := fun j y => sign_eq_of_cast_eq (hfix j y)
  have hucopG : Nat.Coprime u (Fintype.card (Grp ms)) := by rw [hcard]; exact hucop
  -- the W search on the contraction to `ZMod p`, as in `not_hasSDS_of_wRow`
  let φ : ZMod p × Slice.killedBy (Grp ms) m →+ ZMod p := AddMonoidHom.fst _ _
  have hφ : Function.Surjective φ := fun i => ⟨(i, 0), rfl⟩
  have hcard' : Fintype.card (ZMod p × Slice.killedBy (Grp ms) m) = m * p := by
    rw [hcardP, mul_comm]
  have hcardH : Fintype.card (ZMod p × Slice.killedBy (Grp ms) m) =
      m * Fintype.card (ZMod p) := by
    rw [ZMod.card]; exact hcard'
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
      have := (Fintype.card_pos : 0 < Fintype.card (Grp ms))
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
  set R := vMask (Indexed.size (Grp ms)) (Indexed.addIdx (Grp ms)) u m (m + 1)
  have hok (h : ZMod p) :
      okT R (m + 1) p m (((k : ℤ) - lam).toNat / p) (a h).natAbs (marked φ D h) = true :=
    okT_slice hD hn hpnZ hpn2Z hpm' hV hl hucopG hDfix h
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
  have hκ (h : ZMod p) :
      okT R (m + 1) p m (((k : ℤ) - lam).toNat / p) (a' h).natAbs (κ h) = true :=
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
      (∀ h, okT R (m + 1) p m (((k : ℤ) - lam).toNat / p) (a' h).natAbs (κ h) = true) →
        False :=
    fun a' h1 h2 h3 h4 h5 =>
    @false_of_wCheckG (ZMod p) _ _ (Grp.indexed [p] hds) _ _ _ _ _ _ _ hpp hp2 hpm'
      (fun _ _ h => okK_of_okT h) hchk a' h1 h2 h3 h4 κ h5 hκs
  rcases mul_self_eq_mul_self_iff.1 hsq with h1 | h1
  · exact key a' hda hma hta h1 hκ
  · have hna : ∀ x : ZMod p, -a' (t • x) = -a' x := fun x => by rw [hta]
    have hns : ∑ h, -a' h = s := by rw [Finset.sum_neg_distrib, h1, neg_neg]
    exact key (fun h => -a' h) hda.neg (by simpa only [maxMarked_neg] using hma) hna hns
      fun h => by rw [Int.natAbs_neg]; exact hκ h

end SignedDifferenceSets
