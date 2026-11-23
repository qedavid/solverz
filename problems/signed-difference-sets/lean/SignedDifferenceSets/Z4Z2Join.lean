module

public import SignedDifferenceSets.Klein3
public import SignedDifferenceSets.ChannelPowSearch

/-!
# The order-8 join on a `Z4 × Z2 × V` quotient (G2 round 3, R87 Angles 2–3)

`Φ = (ε, φ₁) : G → ZMod 2 × ZMod M` onto, fibres `c`, `M = 4v`, `V = ZMod v` (`π`, `par`: the
reductions of `ZMod M` mod `v` and `2`). The real level is `Klein3`'s: the contraction `X₀` along
`ψ = π ∘ φ₁` and the twists `R₁`, `R₂`, `R₃` by `par ∘ φ₁`, `ε` and their sum are signed translates
of `cosetListCheck` entries (C10). The order-4 level: for `φ₁` and `φ₂ = φ₁ + 2v ε`, the channel
difference `Δᵢ = Fᵢ(· + 2v) − Fᵢ` on `ZMod M` is a translate of an entry of a list `LD`
(`IsSDS.exists_listed`: Tan's classes and orbits as in `ChannelPowSearch`, the search's leaf
accepts a listed vector, `searchL`). At every `y : ZMod M` (`comboZ_eq`)
`X₀ + σ R₁ ± (R₂ + σ R₃) − 2Δ₁ ∓ 2Δ₂ = 8 · contract Φ D (b, y)`, `σ = (−1)^y`, all of `X₀`, `R`
at `π y`; so both combinations are `≡ 0 (mod 8)` and at most `8c` in size (`fullZ`). `joinZ`
runs over the choices, pruned by Klein's `fullPt` on `V` and by `X₀ + σR₁ − 2Δ₁`,
`R₂ + σR₃ − 2Δ₂ ≡ 0 (mod 4)`, with buckets; no choice: no SDS (`false_of_z4z2`; rows
`not_hasSDS_of_z4z2Row`).
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets

namespace Z4Z2Join

open CosetSearch OrbitSearch KleinTomography KleinJoin Klein3 ChannelPowSearch

/-! ### Lists of channel differences on `ZMod m` -/

section List

/-- The leaf of the list search: some shift in `gs` fails, or `B + Δ` is listed in `LD`. -/
def leafL (m B n s : ℕ) (gs lab : List ℕ) (neg : List Bool) (LD : List (List ℕ))
    (vs : List ℤ) : Bool :=
  leafD m B n s gs lab neg vs || LD.contains (dbOf B lab neg vs)

/-- Part `i` of `k` of the list search. -/
def searchL (m B n s : ℕ) (reps lab : List ℕ) (neg : List Bool) (zw : List (ℕ × ℕ × ℕ))
    (gs : List ℕ) (LD : List (List ℕ)) (k i : ℕ) : Bool :=
  goD B (fun vs => codeV vs % k != i || leafL m B n s gs lab neg LD vs) (itemsOf m reps lab zw)
    (2 * n) []

variable {m : ℕ} [NeZero m]

/-- **The list search is sound.** A `Δ` with bounds, autocorrelation `tgt`, sum `0` and the
generator relations has `B + Δ` in `LD` when the search on its orbits holds. -/
theorem mem_of_searchL {D : ZMod m → ℤ} {n B s : ℕ} (hs0 : (s : ZMod m) ≠ 0)
    (hA : ∀ g, ∑ x, D x * D (x + g) = tgt n (s : ZMod m) g) (hsum : ∑ x, D x = 0)
    (hb : ∀ x, |D x| ≤ B) {gens : List Gen}
    (hg : ∀ i < gens.length, Holds D (genA gens i) (genB gens i) (genN gens i))
    {reps lab : List ℕ} {neg : List Bool} {dep par gi : List ℕ} {zw : List (ℕ × ℕ × ℕ)}
    {gs : List ℕ} {LD : List (List ℕ)} {k : ℕ}
    (horb : OrbOK m gens reps lab neg dep par gi zw) (hk : 0 < k)
    (hs : ∀ i < k, searchL m B n s reps lab neg zw gs LD k i = true) :
    ∃ d ∈ LD, ∀ x < m, ((d.getD x 0 : ℕ) : ℤ) = B + D x := by
  have hD := orb_eq hg horb
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨hl, hnl, hx, -⟩ := id horb
  have hlr : ∀ x < m, lab.getD x 0 < reps.length := fun x h => (hx x (List.mem_range.2 h)).1
  set vs := (List.range reps.length).map fun l => D (reps.getD l 0 : ℕ) with hvs
  have hfit : List.Forall₂ (Fits B) (itemsOf m reps lab zw) vs := by
    rw [itemsOf, hvs, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun l _ => ⟨fun hz' => ?_, hb _⟩
    obtain ⟨e, he, hel⟩ := List.any_eq_true.1 hz'
    rw [← beq_iff_eq.1 hel]
    exact orb_zero hg horb he
  have hw : wsum (itemsOf m reps lab zw) vs = 2 * n := by
    rw [itemsOf, hvs, wsum_map]
    simp only [OrbitSearch.countTo_eq]
    have h0 := hA 0
    simp only [add_zero, tgt_zero hs0] at h0
    rw [← h0, RuleT.sum_zmod_range (fun x => D x * D x)]
    have e1 : ∀ x ∈ range m, D (x : ZMod m) * D (x : ZMod m) =
        D (reps.getD (lab.getD x 0) 0 : ℕ) * D (reps.getD (lab.getD x 0) 0 : ℕ) := by
      intro x hx'
      rw [hD x (mem_range.1 hx')]
      calc _ = (sgn (neg.getD x false) * sgn (neg.getD x false)) *
            (D (reps.getD (lab.getD x 0) 0 : ℕ) * D (reps.getD (lab.getD x 0) 0 : ℕ)) := by ring
        _ = _ := by rw [sgn_mul_self, one_mul]
    rw [sum_congr rfl e1, ← sum_fiberwise_of_maps_to (s := range m) (t := range reps.length)
      (g := fun x => lab.getD x 0) (fun x hx' => mem_range.2 (hlr x (mem_range.1 hx')))]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_congr rfl fun x hx' => by rw [(mem_filter.1 hx').2], sum_const, nsmul_eq_mul]
    simp only [beq_iff_eq]
    ring
  have hleaf := goD_sound _ _ [] vs (hs (codeV vs % k) (Nat.mod_lt _ hk)) hfit hw
  simp only [List.reverse_nil, List.nil_append, bne_self_eq_false, Bool.false_or, leafL,
    Bool.or_eq_true] at hleaf
  rcases hleaf with hleaf | hleaf
  · exfalso
    simp only [leafD, Bool.not_eq_true', List.all_eq_false] at hleaf
    obtain ⟨g, -, hg'⟩ := hleaf
    apply hg'
    set db := dbOf B lab neg vs
    have hdbl : db.length = m := by simp [db, dbOf, hl, hnl]
    have hc : (corrN db g : ℤ) = m * B * B + tgt n (s : ZMod m) (g : ZMod m) := by
      rw [corrN_eq, hdbl]
      push_cast
      rw [sum_congr rfl fun i hi => by
        rw [dbOf_getD hl hnl hb hlr hD (mem_range.1 hi),
          dbOf_getD hl hnl hb hlr hD (Nat.mod_lt _ hm0)]]
      have e3 : ∀ i ∈ range m,
          ((B : ℤ) + D (i : ZMod m)) * (B + D (((i + g) % m : ℕ) : ZMod m)) =
            ((B : ℤ) + D (i : ZMod m)) * (B + D ((i : ZMod m) + g)) := by
        intro i _; rw [ZMod.natCast_mod]; push_cast; rfl
      rw [sum_congr rfl e3,
        ← RuleT.sum_zmod_range (fun x : ZMod m => ((B : ℤ) + D x) * (B + D (x + g)))]
      have e : ∀ x : ZMod m, ((B : ℤ) + D x) * (B + D (x + g)) =
          B * B + B * D (x + g) + B * D x + D x * D (x + g) := fun x => by ring
      simp only [e, sum_add_distrib, ← mul_sum, sum_add_right (fun x => D x) (g : ZMod m), hsum,
        hA, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      ring
    rw [corrOK, beq_iff_eq]
    have hz : ((g : ZMod m) = 0) ↔ g % m = 0 := by
      rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
    have hzs : ((g : ZMod m) = s) ↔ g % m = s % m := ZMod.natCast_eq_natCast_iff' g s m
    have hzn : ((g : ZMod m) = -s) ↔ (g + s) % m = 0 := by
      rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff,
        Nat.dvd_iff_mod_eq_zero]
    have := hc
    rw [tgt] at this
    simp only [← hz, ← hzs, ← hzn]
    zify
    rw [this]
    split_ifs <;> push_cast <;> ring
  · exact ⟨_, List.contains_iff_mem.1 hleaf, fun x hx => dbOf_getD hl hnl hb hlr hD hx⟩

end List

/-- A class closed by the list search: its orbits are certified and every part of its search
holds. -/
def CertLOK (m B n s T₁ T₂ : ℕ) (fl : Bool) (LD : List (List ℕ)) (ct : Cert) : Prop :=
  OrbOK m (gensOf T₁ T₂ s fl ct) ct.reps ct.lab ct.neg ct.dep ct.par ct.gi ct.zw ∧ 0 < ct.k ∧
    ∀ i < ct.k, searchL m B n s ct.reps ct.lab ct.neg ct.zw ct.gs LD ct.k i = true

/-- `ChanRow`'s hypotheses on the quotient `ZMod m` alone: `m = p s`, `s = p^b w`,
`gcd(n, w) = 1`, the units `T₁`, `T₂` (orders `L₁`, `L₂`, `T s = s`, Tan's hypothesis), `u`
inverting `T₁ T₂`, and the cover of the classes. All by trial division. -/
def ChanList (m k : ℕ) (lam : ℤ) (p b w s T₁ L₁ T₂ L₂ u : ℕ) (R₁ : List (ℕ × Bool))
    (certs : List Cert) : Prop :=
  IsPrimeTD p ∧ m = p * s ∧ s = p ^ b * w ∧ s % m ≠ 0 ∧ 0 < (k : ℤ) - lam ∧
    Nat.Coprime ((k : ℤ) - lam).toNat w ∧ Nat.Coprime T₁ m ∧ Nat.Coprime T₂ m ∧
    T₁ ^ L₁ % m = 1 % m ∧ T₂ ^ L₂ % m = 1 % m ∧ T₁ * s % m = s % m ∧ T₂ * s % m = s % m ∧
    T₁ * T₂ * u % m = 1 % m ∧ KronOK m T₁ ((k : ℤ) - lam).toNat ∧
    KronOK m T₂ ((k : ℤ) - lam).toNat ∧ (p = 2 → 2 * s % m = 0) ∧
    CoverOK m s T₁ L₁ T₂ L₂ (p == 2) R₁ certs

instance (m k : ℕ) (lam : ℤ) (p b w s T₁ L₁ T₂ L₂ u : ℕ) (R₁ : List (ℕ × Bool))
    (certs : List Cert) : Decidable (ChanList m k lam p b w s T₁ L₁ T₂ L₂ u R₁ certs) := by
  unfold ChanList; infer_instance

/-! ### The join -/

/-- `σ = (−1)^y`. -/
def sgY (y : ℕ) : ℤ := if y % 2 = 0 then 1 else -1

/-- `a + σ b` on `0, …, M − 1`, with `a`, `b` read at `y mod v`. -/
def mix (v M : ℕ) (a b : List ℤ) : List ℤ :=
  (List.range M).map fun y => a.getD (y % v) 0 + sgY y * b.getD (y % v) 0

theorem getD_mix {v M : ℕ} {a b : List ℤ} {y : ℕ} (hy : y < M) :
    (mix v M a b).getD y 0 = a.getD (y % v) 0 + sgY y * b.getD (y % v) 0 := by
  simp [mix, List.getD_eq_getElem?_getD, hy]

/-- At one point: `x − 2d ≡ 0 (mod 4)` and `|x − 2d| ≤ 8C`. -/
def cycPt (C x d : ℤ) : Bool :=
  decide ((x - 2 * d) % 4 = 0 ∧ -(8 * C) ≤ x - 2 * d ∧ x - 2 * d ≤ 8 * C)

/-- At one point: `x ± w − 2d₁ ∓ 2d₂ ≡ 0 (mod 8)` and in `[−8C, 8C]`. -/
def fullZ (C x w d₁ d₂ : ℤ) : Bool :=
  decide ((x + w - 2 * d₁ - 2 * d₂) % 8 = 0 ∧ (x - w - 2 * d₁ + 2 * d₂) % 8 = 0 ∧
    -(8 * C) ≤ x + w - 2 * d₁ - 2 * d₂ ∧ x + w - 2 * d₁ - 2 * d₂ ≤ 8 * C ∧
    -(8 * C) ≤ x - w - 2 * d₁ + 2 * d₂ ∧ x - w - 2 * d₁ + 2 * d₂ ≤ 8 * C)

theorem cyc_of_fullZ {C x w d₁ d₂ : ℤ} (h : fullZ C x w d₁ d₂ = true) : cycPt C x d₁ = true := by
  simp only [fullZ, cycPt, decide_eq_true_eq] at h ⊢
  omega

theorem fullZ_sign {C x w d₁ d₂ σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    fullZ C (σ * x) (σ * w) (σ * d₁) (σ * d₂) = fullZ C x w d₁ d₂ := by
  rcases hσ with rfl | rfl
  · simp only [one_mul]
  · simp only [fullZ, neg_one_mul]
    exact decide_eq_decide.2 (by omega)

theorem fullPt_flip (C a b c d : ℤ) : fullPt C a (-b) c (-d) = fullPt C a b c d := by
  simp only [fullPt]
  exact decide_eq_decide.2 (by omega)

theorem all2_spec {f : ℤ → ℤ → Bool} : ∀ {as bs : List ℤ}, all2 f as bs = true →
    ∀ i < as.length, i < bs.length → f (as.getD i 0) (bs.getD i 0) = true
  | [], _, _, i, hi, _ => by simp at hi
  | _ :: _, [], _, i, _, hi => by simp at hi
  | a :: as, b :: bs, h, i, h1, h2 => by
    simp only [all2, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i => simpa using all2_spec h.2 i (by simpa using h1) (by simpa using h2)

theorem all4_spec {f : ℤ → ℤ → ℤ → ℤ → Bool} :
    ∀ {as bs cs ds : List ℤ}, all4 f as bs cs ds = true → ∀ i < as.length, i < bs.length →
      i < cs.length → i < ds.length →
      f (as.getD i 0) (bs.getD i 0) (cs.getD i 0) (ds.getD i 0) = true
  | [], _, _, _, _, i, hi, _, _, _ => by simp at hi
  | _ :: _, [], _, _, _, i, _, hi, _, _ => by simp at hi
  | _ :: _, _ :: _, [], _, _, i, _, _, hi, _ => by simp at hi
  | _ :: _, _ :: _, _ :: _, [], _, i, _, _, _, hi => by simp at hi
  | a :: as, b :: bs, c :: cs, d :: ds, h, i, h1, h2, h3, h4 => by
    simp only [all4, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      simpa using all4_spec h.2 i (by simpa using h1) (by simpa using h2) (by simpa using h3)
        (by simpa using h4)

/-- `cycPt` at every point, read in parallel. -/
def cycV (C : ℤ) (x d : List ℤ) : Bool := all2 (cycPt C) x d

/-- `fullZ` at every point, read in parallel. -/
def fV (C : ℤ) (x w d₁ d₂ : List ℤ) : Bool := all4 (fullZ C) x w d₁ d₂

/-- The residues of a vector modulo `q`. -/
def keyQ (q : ℕ) (d : List ℤ) : List ℤ := d.map fun a => a % (q : ℤ)

/-- The parities `cycPt` asks of `d₁` against `x`. -/
def needC (x : List ℤ) : List ℤ := x.map fun a => a / 2 % 2

/-- The residues mod `4` `fullZ` asks of `d₂` against `x`, `w`, `d₁`. -/
def needD (x w d₁ : List ℤ) : List ℤ :=
  List.zipWith (fun s d => (s - 2 * d) / 2 % 4) (List.zipWith (· + ·) x w) d₁

theorem length_mix (v M : ℕ) (a b : List ℤ) : (mix v M a b).length = M := by simp [mix]

theorem keyQ_eq_needC {C : ℤ} {x d : List ℤ} (h : cycV C x d = true)
    (hl : x.length = d.length) : keyQ 2 d = needC x := by
  apply List.ext_getElem (by simp [keyQ, needC, hl])
  intro i h1 h2
  have hi : i < d.length := by simpa [keyQ] using h1
  have := all2_spec h i (hl ▸ hi) hi
  rw [List.getD_eq_getElem _ _ (hl ▸ hi), List.getD_eq_getElem _ _ hi] at this
  simp only [keyQ, needC, List.getElem_map]
  simp only [cycPt, decide_eq_true_eq] at this
  omega

theorem keyQ_eq_needD {C : ℤ} {x w d₁ d₂ : List ℤ} (h : fV C x w d₁ d₂ = true)
    (h1 : w.length = x.length) (h2 : d₁.length = x.length) (h3 : d₂.length = x.length) :
    keyQ 4 d₂ = needD x w d₁ := by
  apply List.ext_getElem (by simp [keyQ, needD, h1, h2, h3])
  intro i hi1 hi2
  have hi : i < x.length := by simpa [keyQ, h3] using hi1
  have := all4_spec h i hi (h1 ▸ hi) (h2 ▸ hi) (h3 ▸ hi)
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (h1 ▸ hi),
    List.getD_eq_getElem _ _ (h2 ▸ hi), List.getD_eq_getElem _ _ (h3 ▸ hi)] at this
  simp only [keyQ, needD, List.getElem_map, List.getElem_zipWith]
  simp only [fullZ, decide_eq_true_eq] at this
  omega

/-- Every element of `CC` is in the bucket of its residues modulo `q`. -/
def bucketsQ (q : ℕ) (CC : List (List ℤ)) (Bk : List (ℕ × List (List ℤ))) : Bool :=
  CC.all fun d => (bucketN Bk (code (keyQ q d))).contains d

/-- The join for one contraction vector `E₀`, the first real channel running over `O`: real
channels `a₁`, `a₂`, `a₃` (Klein's buckets and `kl`), order-4 differences `d₁` (bucket of the
parities of `(E₀ + σ a₁) / 2`, `cycV`) and `d₂` (bucket of `fullZ`'s residues mod 4), `fV`. -/
def joinZO (c : ℤ) (v M : ℕ) (E₀ : List ℤ) (O A : List (List ℤ))
    (BkR BkC BkD : List (ℕ × List (List ℤ))) : Bool :=
  O.all fun a₁ => A.all fun a₂ =>
    (bucketN BkR (code (needV v E₀ a₁ a₂))).all fun a₃ => !kl (2 * c) v E₀ a₁ a₂ a₃ ||
      (bucketN BkC (code (needC (mix v M E₀ a₁)))).all fun d₁ =>
        !cycV c (mix v M E₀ a₁) d₁ ||
        (bucketN BkD (code (needD (mix v M E₀ a₁) (mix v M a₂ a₃) d₁))).all fun d₂ =>
          !fV c (mix v M E₀ a₁) (mix v M a₂ a₃) d₁ d₂

theorem joinZO_drop_step {c : ℤ} {v M : ℕ} {E₀ : List ℤ} {O A : List (List ℤ)}
    {BkR BkC BkD : List (ℕ × List (List ℤ))} {n w : ℕ}
    (h1 : joinZO c v M E₀ ((O.drop n).take w) A BkR BkC BkD = true)
    (h2 : joinZO c v M E₀ (O.drop (n + w)) A BkR BkC BkD = true) :
    joinZO c v M E₀ (O.drop n) A BkR BkC BkD = true := by
  have e : (O.drop n).drop w = O.drop (n + w) := by simp [List.drop_drop]
  rw [← List.take_append_drop w (O.drop n), e]
  simp only [joinZO, List.all_append, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨h1, h2⟩

/-- The whole check for one contraction vector. -/
def joinZ (c : ℤ) (v M : ℕ) (E₀ : List ℤ) (A CC : List (List ℤ))
    (BkR BkC BkD : List (ℕ × List (List ℤ))) : Bool :=
  Klein3.bucketsOK v A BkR && bucketsQ 2 CC BkC && bucketsQ 4 CC BkD &&
    joinZO c v M E₀ (A.drop 0) A BkR BkC BkD

/-- `joinZ` is sound: no choice of real channels in `A` meeting Klein's `kl` and differences in
`CC` (of length `M`) meeting `fullZ` at every point. -/
theorem false_of_joinZ {c : ℤ} {v M : ℕ} {E₀ : List ℤ} {A CC : List (List ℤ)}
    {BkR BkC BkD : List (ℕ × List (List ℤ))} (hj : joinZ c v M E₀ A CC BkR BkC BkD = true)
    {a₁ a₂ a₃ d₁ d₂ : List ℤ} (h₁ : a₁ ∈ A) (h₂ : a₂ ∈ A) (h₃ : a₃ ∈ A) (hd₁ : d₁ ∈ CC)
    (hd₂ : d₂ ∈ CC) (hl₁ : d₁.length = M) (hl₂ : d₂.length = M)
    (hk : kl (2 * c) v E₀ a₁ a₂ a₃ = true)
    (hf : fV c (mix v M E₀ a₁) (mix v M a₂ a₃) d₁ d₂ = true) : False := by
  simp only [joinZ, Bool.and_eq_true, List.drop_zero] at hj
  obtain ⟨⟨⟨hb, hbc⟩, hbd⟩, hj⟩ := hj
  simp only [Klein3.bucketsOK, List.all_eq_true, List.contains_iff_mem] at hb
  simp only [bucketsQ, List.all_eq_true, List.contains_iff_mem] at hbc hbd
  have lx := length_mix v M E₀ a₁
  have lw := length_mix v M a₂ a₃
  have c₁ : cycV c (mix v M E₀ a₁) d₁ = true :=
    all2_of _ _ (by rw [lx, hl₁]) fun y hy =>
      cyc_of_fullZ (all4_spec hf y hy (by rw [lw, ← lx]; exact hy) (by rw [hl₁, ← lx]; exact hy)
        (by rw [hl₂, ← lx]; exact hy))
  have m₃ := congrArg code (keyV_eq_needV hk) ▸ hb a₃ h₃
  have n₁ := congrArg code (keyQ_eq_needC c₁ (by rw [lx, hl₁])) ▸ hbc d₁ hd₁
  have n₂ := congrArg code (keyQ_eq_needD hf (by rw [lw, lx]) (by rw [hl₁, lx])
    (by rw [hl₂, lx])) ▸ hbd d₂ hd₂
  simp only [joinZO, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hj
  rcases hj a₁ h₁ a₂ h₂ a₃ m₃ with h | h
  · rw [hk] at h; exact absurd h (by decide)
  rcases h d₁ n₁ with h | h
  · rw [c₁] at h; exact absurd h (by decide)
  · rw [h d₂ n₂] at hf; exact absurd hf (by decide)

/-- Every rotation of every entry of `LD`, less `B`. -/
def rots (M B : ℕ) (LD : List (List ℕ)) : List (List ℤ) :=
  LD.flatMap fun d => (List.range M).map fun r => (d.rotate r).map fun a : ℕ => (a : ℤ) - B

theorem rot_mem_rots {M B : ℕ} {LD : List (List ℕ)} {d : List ℕ} (hd : d ∈ LD) {r : ℕ}
    (hr : r < M) : ((d.rotate r).map fun a : ℕ => (a : ℤ) - B) ∈ rots M B LD := by
  simp only [rots, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨d, hd, r, hr, rfl⟩

/-- `bucketsQ` on all rotations, one entry of `LD` at a time. -/
theorem bucketsQ_rots {q M B : ℕ} {LD : List (List ℕ)} {Bk : List (ℕ × List (List ℤ))}
    (h : ∀ i < LD.length, bucketsQ q (rots M B [LD.getD i []]) Bk = true) :
    bucketsQ q (rots M B LD) Bk = true := by
  simp only [bucketsQ, rots, List.all_eq_true, List.mem_flatMap, List.flatMap_cons,
    List.flatMap_nil, List.append_nil] at h ⊢
  rintro x ⟨d, hd, hx⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  exact h i hi x (by rwa [List.getD_eq_getElem _ _ hi])

theorem getD_rot {M B : ℕ} {d : List ℕ} (hl : d.length = M) {r y : ℕ} (hy : y < M) :
    ((d.rotate r).map fun a : ℕ => (a : ℤ) - B).getD y 0 =
      ((d.getD ((y + r) % M) 0 : ℕ) : ℤ) - B := by
  have hM : 0 < M := by omega
  have hi : (y + r) % M < d.length := by rw [hl]; exact Nat.mod_lt _ hM
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_rotate (by rw [hl]; exact hy),
    hl, List.getElem?_eq_getElem (hl ▸ hi), Option.map_some, Option.getD_some,
    List.getD_eq_getElem _ _ hi]

/-! ### The coset sums of `Φ = (ε, φ₁)` -/

section Group

variable {M v : ℕ}

theorem weightZ_eq (π : ZMod M →+ ZMod v) (par : ZMod M →+ ZMod 2) (j : ZMod 2 →+ ZMod M)
    {s : ZMod M} (hK : ∀ d, π d = 0 ∧ par d = 0 ↔ d = 0 ∨ d = s) (hs0 : s ≠ 0)
    (hss : s + s = 0) (hj1 : j 1 = s) (a y : ZMod M) (e b : ZMod 2) :
    (if π a = π y then 1 + bitSign (par y) * bitSign (par a) + bitSign b * bitSign e +
        bitSign (par y + b) * bitSign (par a + e) else 0) -
      2 * ((if a = y + s then 1 else 0) - (if a = y then 1 else 0)) -
      2 * bitSign b * ((if a + j e = y + s then 1 else 0) - (if a + j e = y then 1 else 0)) =
    if e = b ∧ a = y then (8 : ℤ) else 0 := by
  have hπs : π s = 0 := ((hK s).2 (Or.inr rfl)).1
  have hps : par s = 0 := ((hK s).2 (Or.inr rfl)).2
  obtain ⟨d, rfl⟩ : ∃ d, a = y + d := ⟨a - y, by abel⟩
  have c1 : π (y + d) = π y ↔ π d = 0 := by rw [map_add, add_eq_left]
  have c2 : y + d = y + s ↔ d = s := add_right_inj y
  have c3 : y + d = y ↔ d = 0 := add_eq_left
  have c4 : y + d + j e = y + s ↔ d + j e = s := by rw [add_assoc, add_right_inj]
  have c5 : y + d + j e = y ↔ d + j e = 0 := by rw [add_assoc, add_eq_left]
  have c6 : (e = b ∧ y + d = y) ↔ (e = b ∧ d = 0) := by rw [c3]
  have hp : par (y + d) = par y + par d := map_add par y d
  rw [if_congr c1 rfl rfl, if_congr c2 rfl rfl, if_congr c3 rfl rfl, if_congr c4 rfl rfl,
    if_congr c5 rfl rfl, if_congr c6 rfl rfl, hp]
  clear c1 c2 c3 c4 c5 c6 hp
  generalize par y = t
  have h01 : ∀ p : ZMod 2, p = 0 ∨ p = 1 := by decide
  have k0 : ∀ t b e : ZMod 2, 1 + bitSign t * bitSign (t + 1) + bitSign b * bitSign e +
      bitSign (t + b) * bitSign (t + 1 + e) = 0 := by decide
  rcases eq_or_ne d 0 with rfl | h0
  · rcases h01 e with rfl | rfl <;>
      simp only [map_zero, hj1, zero_add, add_zero, hs0, hs0.symm,
        ↓reduceIte, and_true] <;>
      revert t b <;> decide
  rcases eq_or_ne d s with rfl | h1
  · rcases h01 e with rfl | rfl <;>
      simp only [map_zero, hj1, hπs, hps, add_zero, hss, hs0, hs0.symm,
        ↓reduceIte, and_false] <;>
      revert t b <;> decide
  have hjs : d + j e ≠ s ∧ d + j e ≠ 0 := by
    rcases h01 e with rfl | rfl
    · rw [map_zero, add_zero]; exact ⟨h1, h0⟩
    · rw [hj1]
      refine ⟨fun h' => h0 (by linear_combination h'), fun h' => h1 ?_⟩
      linear_combination h' - hss
  simp only [h0, h1, hjs.1, hjs.2, ↓reduceIte, and_false, sub_self, mul_zero, sub_zero]
  by_cases hπ : π d = 0
  · have hp1 : par d = 1 := by
      have : par d ≠ 0 := fun h => by rcases (hK d).1 ⟨hπ, h⟩ with h' | h' <;> contradiction
      exact (h01 (par d)).resolve_left this
    simp only [hπ, hp1, ↓reduceIte]
    linear_combination k0 t b e
  · simp only [hπ, ↓reduceIte]

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- At `y : ZMod M` and `b : ZMod 2`:
`X₀ + σ R₁ + (−1)^b (R₂ + σ R₃) − 2Δ₁ − 2(−1)^b Δ₂ = 8 · contract Φ D (b, y)`,
`σ = (−1)^{par y}`, `X₀`, `R` at `π y`. -/
theorem comboZ_eq (π : ZMod M →+ ZMod v) (par : ZMod M →+ ZMod 2) (j : ZMod 2 →+ ZMod M)
    {s : ZMod M} (hK : ∀ d, π d = 0 ∧ par d = 0 ↔ d = 0 ∨ d = s) (hs0 : s ≠ 0)
    (hss : s + s = 0) (hj1 : j 1 = s) (φ₁ : G →+ ZMod M) (ε : G →+ ZMod 2) (D : G → SignType)
    (y : ZMod M) (b : ZMod 2) :
    contract (π.comp φ₁) D (π y) + bitSign (par y) * twist (par.comp φ₁) (π.comp φ₁) D (π y) +
        bitSign b * twist ε (π.comp φ₁) D (π y) +
        bitSign (par y + b) * twist (par.comp φ₁ + ε) (π.comp φ₁) D (π y) -
        2 * ChannelPowSearch.delta (contract φ₁ D) s y -
        2 * bitSign b * ChannelPowSearch.delta (contract (φ₁ + j.comp ε) D) s y =
      8 * contract (ε.prod φ₁) D (b, y) := by
  classical
  simp only [contract, twist, fibre, ChannelPowSearch.delta, Finset.sum_filter, mul_sub,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hw := weightZ_eq π par j hK hs0 hss hj1 (φ₁ x) y (ε x) b
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, AddMonoidHom.prod_apply,
    Prod.mk.injEq]
  split_ifs at hw ⊢ <;> linear_combination ((D x : ℤ)) * hw

end Group

end Z4Z2Join

open Z4Z2Join ChannelPowSearch

variable {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- **The channel difference of an SDS is listed** (Tan 2018 Thm 3.4 at channel order
`p^(b+1)`, C82). For `φ : G → ZMod m` onto with fibres `c`, meeting `ChanList`, whose classes
all close by the list search: some translate of `Δ = F(· + s) − F` is `d − 2c` for an entry
`d ∈ LD`. -/
theorem IsSDS.exists_listed (hD : IsSDS k lam D) {m : ℕ} [NeZero m] (φ : G →+ ZMod m)
    (hφ : Function.Surjective φ) {c : ℕ} (hcard : Fintype.card G = c * m)
    {p b w s T₁ L₁ T₂ L₂ u : ℕ} {R₁ : List (ℕ × Bool)} {certs : List Cert}
    {LD : List (List ℕ)} (h : ChanList m k lam p b w s T₁ L₁ T₂ L₂ u R₁ certs)
    (hcert : ∀ ct ∈ certs, CertLOK m (2 * c) ((k : ℤ) - lam).toNat s T₁ T₂ (p == 2) LD ct) :
    ∃ e : ZMod m, ∃ d ∈ LD, ∀ x < m, ((d.getD x 0 : ℕ) : ℤ) = ((2 * c : ℕ) : ℤ) +
      ChannelPowSearch.delta (contract φ D) (s : ZMod m) ((x : ZMod m) + e) := by
  obtain ⟨hp, hm, hs, hs0, hn, hnw, hc1, hc2, hL1, hL2, hT1s, hT2s, hu, hk1, hk2, hp2, hcov⟩ := h
  have : Fact p.Prime := ⟨hp.prime⟩
  have hcardH : Fintype.card G = c * Fintype.card (ZMod m) := by
    rw [ZMod.card]; exact hcard
  set n := ((k : ℤ) - lam).toNat with hndef
  have hnZ : (n : ℤ) = (k : ℤ) - lam := Int.toNat_of_nonneg hn.le
  have hnpos : 0 < n := by omega
  set F := contract φ D
  have hFb : ∀ x, |F x| ≤ c := fun x => by
    have := abs_contract_le φ D x; rwa [card_fibre_eq hφ hcardH] at this
  have hF := hD.contract_autocorr_toNat φ hφ hcard hn
  set Δ := ChannelPowSearch.delta F (s : ZMod m)
  have hA : ∀ g, ∑ x, Δ x * Δ (x + g) = tgt n (s : ZMod m) g := delta_autocorr hF _
  have hs0' : (s : ZMod m) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]; exact hs0
  have hq : ∀ T, KronOK m T n → ∀ hco : Nat.Coprime T m, ∀ q : ℕ, q.Prime →
      (q : ℤ) ∣ (k : ℤ) - lam →
      ∃ a e : ℕ, q ^ a ∣ m ∧ ((ZMod.unitOfCoprime T hco : (ZMod m)ˣ) : ZMod m).val ≡ q ^ e
        [MOD m / q ^ a] := fun T hK hco q hq' hqn => by
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    exact hK.spec hnpos hq' (by rw [← hnZ] at hqn; exact_mod_cast hqn)
  have tw : ∀ T, KronOK m T n → (hco : Nat.Coprime T m) → T * s % m = s % m →
      ∃ b < m, ∃ ng : Bool, Holds Δ T b ng := fun T hK hco hTs => by
    have hP := hD.twistProfile (p := p) (b := b) (w := w) (c := c) hm hs φ hφ hcard hn hnw
      (ZMod.unitOfCoprime T hco) (hq T hK hco)
    rw [ZMod.coe_unitOfCoprime] at hP
    have hTs' : (T : ZMod m) * s = s := by
      have := natCast_eq_of_mod (m := m) hTs; push_cast at this; exact this
    exact holds_of_twist hTs' hP
  obtain ⟨b₁, hb₁, n₁, h₁⟩ := tw T₁ hk1 hc1 hT1s
  obtain ⟨b₂, -, n₂, h₂⟩ := tw T₂ hk2 hc2 hT2s
  have hfl : (p == 2) = true → Holds Δ 1 s true := fun h2 x => by
    have hss : (s : ZMod m) + s = 0 := by
      have := natCast_eq_of_mod (m := m) (a := 2 * s) (b := 0)
        (by rw [hp2 (beq_iff_eq.1 h2), Nat.zero_mod])
      push_cast at this; linear_combination this
    change ChannelPowSearch.delta F (s : ZMod m) (((1 : ℕ) : ZMod m) * x + s) =
      sgn true * ChannelPowSearch.delta F s x
    rw [Nat.cast_one, one_mul, delta_add_self hss]; simp [sgn]
  have hpow : ∀ T L, T ^ L % m = 1 % m → (T : ZMod m) ^ L = 1 := fun T L h => by
    have := natCast_eq_of_mod (m := m) h; push_cast at this; exact this
  have hu' : (T₁ : ZMod m) * T₂ * u = 1 := by
    have := natCast_eq_of_mod (m := m) hu; push_cast at this; exact this
  obtain ⟨e, ct, hct, hgen⟩ := exists_class hnpos hs0' hA hfl h₁ h₂ hb₁
    (hpow _ _ hL1) (hpow _ _ hL2) hu' hcov
  obtain ⟨horb, hk, hsearch⟩ := hcert ct hct
  have hA' : ∀ g, ∑ x, Δ (x + e) * Δ (x + g + e) = tgt n (s : ZMod m) g := fun g => by
    rw [← hA g, ← sum_add_right (fun x => Δ x * Δ (x + g)) e]
    exact sum_congr rfl fun x _ => by rw [add_right_comm]
  have hsum' : ∑ x, Δ (x + e) = 0 := by
    rw [sum_add_right (fun x => Δ x) e]; exact delta_sum _ _
  have hb' : ∀ x, |Δ (x + e)| ≤ ((2 * c : ℕ) : ℤ) := fun x => by
    push_cast; exact abs_delta_le hFb _ _
  obtain ⟨d, hd, hdv⟩ := mem_of_searchL (D := fun x => Δ (x + e)) hs0' hA' hsum' hb' hgen horb hk
    hsearch
  exact ⟨e, d, hd, hdv⟩

open KleinJoin CosetSearch KleinTomography Klein3 in
/-- **No SDS when the order-8 join on `Z4 × Z2 × V` is empty.** `Φ = (ε, φ₁)` onto
`ZMod 2 × ZMod M` with fibres `c`, `M = 4v`; `π`, `par` reduce `ZMod M` to `V = ZMod v` and
`ZMod 2` (their joint kernel is `{0, 2v}`), `j 1 = 2v`. The real level (contraction along
`π ∘ φ₁`, twists by `par ∘ φ₁`, `ε`, their sum) is listed by `cosetListCheck` (C10) as in
`Klein3`; the channel differences of `φ₁` and `φ₂ = φ₁ + j ∘ ε` by the list search (Tan, C82);
`joinZ` finds no choice for any contraction entry. -/
theorem false_of_z4z2 (hD : IsSDS k lam D) {v M : ℕ} [NeZero v] [NeZero M] (hM : M = 4 * v)
    (φ₁ : G →+ ZMod M) (ε : G →+ ZMod 2) (hΦ : Function.Surjective (ε.prod φ₁)) {c : ℕ}
    (hcard : Fintype.card G = c * (2 * M))
    (π : ZMod M →+ ZMod v) (par : ZMod M →+ ZMod 2) (j : ZMod 2 →+ ZMod M)
    (hK : ∀ d, π d = 0 ∧ par d = 0 ↔ d = 0 ∨ d = ((2 * v : ℕ) : ZMod M))
    (hs0 : ((2 * v : ℕ) : ZMod M) ≠ 0) (hj1 : j 1 = ((2 * v : ℕ) : ZMod M))
    (hpar : ∀ y : ZMod M, bitSign (par y) = sgY y.val)
    (hπv : ∀ y : ZMod M, (π y).val = y.val % v)
    (hpp : ∀ e z, ∃ y, par y = e ∧ π y = z)
    {n : ℕ} (hn : (n : ℤ) = k - lam) (hn0 : 0 < n) (hlam : 0 ≤ lam) (hcop : Nat.Coprime v n)
    {t : ℕ} (htH : Nat.Coprime t v)
    (ht : ∀ p : ℕ, p.Prime → p ∣ n → ∃ f : ℕ, ∀ x : ZMod v, t • x = p ^ f • x) {s₀ s₂ : ℤ}
    (hs : s₀ * s₀ = k + lam * (((8 * c : ℕ) : ℤ) * Fintype.card (ZMod v) - 1))
    (hs₂ : s₂ * s₂ = n) {L0 L1 : List (List ℕ)}
    (hc : cosetListCheck (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v)) (8 * c) k lam t s₀ L0 =
      true)
    (hx : cosetListCheck (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v)) (8 * c) n 0 t s₂ L1 =
      true)
    {VL0 VL1 A : List (List ℤ)}
    (hv0 : L0.map (vecOf (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v)) t (8 * c)) = VL0)
    (hv1 : L1.map (vecOf (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v)) t (8 * c)) = VL1)
    (hA : cands (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v)) VL1 = A)
    {T₁ L₁ T₂ L₂ u : ℕ} {R₁ : List (ℕ × Bool)} {certs : List Cert} {LD : List (List ℕ)}
    (hch : ChanList M k lam 2 1 v (2 * v) T₁ L₁ T₂ L₂ u R₁ certs)
    (hcert : ∀ ct ∈ certs,
      CertLOK M (2 * (2 * c)) ((k : ℤ) - lam).toNat (2 * v) T₁ T₂ (2 == 2) LD ct)
    {CC : List (List ℤ)} (hCC : rots M (2 * (2 * c)) LD = CC) (hLD : ∀ d ∈ LD, d.length = M)
    {BkR BkC BkD : List (ℕ × List (List ℤ))}
    (hj : ∀ E₀ ∈ VL0, joinZ c v M E₀ A CC BkR BkC BkD = true) : False := by
  classical
  set s : ZMod M := ((2 * v : ℕ) : ZMod M) with hsdef
  have hss : s + s = 0 := by
    rw [hsdef, ← Nat.cast_add, show 2 * v + 2 * v = M by omega, ZMod.natCast_self]
  set ψ := π.comp φ₁ with hψdef
  set ε₁ := par.comp φ₁ with hε₁def
  set φ₂ := φ₁ + j.comp ε with hφ₂def
  have pre : ∀ e y, ∃ x, ε x = e ∧ φ₁ x = y := fun e y => by
    obtain ⟨x, hx⟩ := hΦ (e, y)
    exact ⟨x, congrArg Prod.fst hx, congrArg Prod.snd hx⟩
  have hφ₁ : Function.Surjective φ₁ := fun y => by
    obtain ⟨x, -, hx⟩ := pre 0 y; exact ⟨x, hx⟩
  have hφ₂ : Function.Surjective φ₂ := fun y => by
    obtain ⟨x, h0, hx⟩ := pre 0 y
    exact ⟨x, by simp [hφ₂def, h0, hx]⟩
  have hψ : Function.Surjective ψ := fun z => by
    obtain ⟨y, -, hy⟩ := hpp 0 z
    obtain ⟨x, -, hx⟩ := pre 0 y
    exact ⟨x, by simp [hψdef, hx, hy]⟩
  have hΦK : Function.Surjective (ε₁.prod (ε.prod ψ)) := by
    rintro ⟨e1, e, z⟩
    obtain ⟨y, hy1, hy2⟩ := hpp e1 z
    obtain ⟨x, hx1, hx2⟩ := pre e y
    exact ⟨x, by simp [hε₁def, hψdef, hx1, hx2, hy1, hy2]⟩
  have hcM : Fintype.card G = (2 * c) * M := by rw [hcard]; ring
  have hcard8 : Fintype.card G = (8 * c) * Fintype.card (ZMod v) := by
    rw [hcard, ZMod.card, hM]; ring
  have hcardK : Fintype.card G = (2 * c) * Fintype.card (ZMod 2 × ZMod 2 × ZMod v) := by
    rw [hcard, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, hM]; ring
  have hcardΦ : Fintype.card G = c * Fintype.card (ZMod 2 × ZMod M) := by
    rw [hcard, Fintype.card_prod, ZMod.card, ZMod.card]
  -- the real level, as in `Klein3`
  have hn0' : (k : ℤ) - lam ≠ 0 := by rw [← hn]; exact_mod_cast hn0.ne'
  have hcop' : IsCoprime (Fintype.card (ZMod v) : ℤ) ((k : ℤ) - lam) := by
    rw [← hn, ZMod.card]; exact Nat.isCoprime_iff_coprime.2 hcop
  have ht' : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (k : ℤ) - lam →
      ∃ f : ℕ, ∀ x : ZMod v, t • x = p ^ f • x :=
    fun p hp hpn => ht p hp (by rw [← hn] at hpn; exact_mod_cast hpn)
  have htH' : Nat.Coprime t (Fintype.card (ZMod v)) := by rw [ZMod.card]; exact htH
  have hfib := card_fibre_eq hψ hcard8
  have hda : Demands (8 * c) k lam (contract ψ D) :=
    { bound := fun h => by have := abs_contract_le ψ D h; rwa [hfib] at this
      sq := by
        have hc1 : 1 ≤ 8 * c := by
          rcases Nat.eq_zero_or_pos c with h0 | h0
          · have := (Fintype.card_pos : 0 < Fintype.card G)
            rw [hcard, h0] at this
            simp at this
          · omega
        rw [hD.contract_sq ψ, hfib 0, Nat.cast_sub hc1, Nat.cast_one]
      corr := fun g hg => by rw [hD.contract_autocorr ψ g hg, hfib]
      abs := hD.sum_abs_contract_le ψ
      parity := hD.sum_abs_contract_parity ψ }
  have hma : (k : ℤ) ≤ ∑ h, maxMarked ((8 * c : ℕ) : ℤ) (contract ψ D h) := by
    rw [← hD.sum_marked ψ]
    refine Finset.sum_le_sum fun h _ => marked_le_maxMarked _ D h ?_
    have := marked_le_card ψ D h
    rw [hfib] at this
    exact_mod_cast this
  obtain ⟨b₀, hb₀⟩ := hD.exists_translate_fixed_contract' ψ hψ hcard8 hn0' hcop'
  have hsa : (∑ h, contract ψ D h) * (∑ h, contract ψ D h) = s₀ * s₀ := by
    rw [← sq, hD.sum_contract_sq ψ hψ hcard8, hs]
  obtain ⟨e₀, he₀, σ₀, hσ₀, hv₀⟩ := exists_entry (H := ZMod v) hc hda hma (hb₀ t htH' ht') hsa
  have chan : ∀ (ε' : G →+ ZMod 2) (u : G), ψ u = 0 → ε' u = 1 →
      ∃ e ∈ L1, ∃ b : ZMod v, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ x : ZMod v,
        entryVal (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v)) t (8 * c) e
          (Indexed.equiv x) = σ * twist ε' ψ D (x + b) := by
    intro ε' u hu hεu
    have hdx : Demands (8 * c) n 0 (twist ε' ψ D) := twist_demands hD ε' ψ hψ hcard8 hu hεu hn
    have hmx := twist_le_sum_maxMarked hD ε' ψ hψ hcard8 hn hlam
    obtain ⟨b₁, hb₁⟩ := hD.exists_translate_fixed_twist ε' ψ hu hεu hn0' hcop'
    have hsx : (∑ h, twist ε' ψ D h) * (∑ h, twist ε' ψ D h) = s₂ * s₂ := by
      rw [twist_sum_sq_of_isSDS hD ε' ψ hu hεu, hs₂, hn]
    obtain ⟨e, he, σ, hσ, hxv⟩ := exists_entry (H := ZMod v) hx hdx hmx (hb₁ t htH' ht') hsx
    exact ⟨e, he, b₁, σ, hσ, hxv⟩
  obtain ⟨dv, hdv1, hdv0⟩ := hpp 1 0
  obtain ⟨u₁, hu₁e, hu₁⟩ := pre 0 dv
  obtain ⟨u₂, hu₂e, hu₂⟩ := pre 1 0
  have hψ₁ : ψ u₁ = 0 := by simp [hψdef, hu₁, hdv0]
  have hψ₂ : ψ u₂ = 0 := by simp [hψdef, hu₂]
  have hε₁u₁ : ε₁ u₁ = 1 := by simp [hε₁def, hu₁, hdv1]
  have hε₃u₁ : (ε₁ + ε) u₁ = 1 := by
    rw [AddMonoidHom.add_apply, hε₁u₁, hu₁e, add_zero]
  obtain ⟨e₁, he₁, b₁, σ₁, hσ₁, hr₁⟩ := chan ε₁ u₁ hψ₁ hε₁u₁
  obtain ⟨e₂, he₂, b₂, σ₂, hσ₂, hr₂⟩ := chan ε u₂ hψ₂ hu₂e
  obtain ⟨e₃, he₃, b₃, σ₃, hσ₃, hr₃⟩ := chan (ε₁ + ε) u₁ hψ₁ hε₃u₁
  -- the order-4 level
  obtain ⟨f₁, d₁, hd₁, hdv₁⟩ := hD.exists_listed φ₁ hφ₁ hcM hch hcert
  obtain ⟨f₂, d₂, hd₂, hdv₂⟩ := hD.exists_listed φ₂ hφ₂ hcM hch hcert
  -- alignment
  obtain ⟨y₀, -, hy₀⟩ := hpp 0 b₀
  have h01 : ∀ p : ZMod 2, p = 0 ∨ p = 1 := by decide
  have hb1 : bitSign 1 = -1 := by decide
  have hb0 : bitSign 0 = 1 := by decide
  have hτ₀ : bitSign (par y₀) = 1 ∨ bitSign (par y₀) = -1 := by
    rcases h01 (par y₀) with h | h <;> rw [h]
    · exact Or.inl hb0
    · exact Or.inr hb1
  set τ₀ := bitSign (par y₀) with hτ₀def
  set t₀ : ZMod M := if σ₀ = 1 then 0 else s with ht₀
  have hanti : ∀ (F : ZMod M → ℤ) (Y : ZMod M),
      ChannelPowSearch.delta F s (Y + t₀) = σ₀ * ChannelPowSearch.delta F s Y := by
    intro F Y
    rcases hσ₀ with h | h
    · simp [ht₀, h]
    · have : t₀ = s := by simp [ht₀, h]
      rw [this, delta_add_self hss, h]; ring
  have hsg : ∀ σ σ' : ℤ, (σ = 1 ∨ σ = -1) → (σ' = 1 ∨ σ' = -1) →
      σ * σ' = 1 ∨ σ * σ' = -1 := by
    rintro σ σ' (rfl | rfl) (rfl | rfl) <;> norm_num
  have hστ := hsg _ _ hσ₀ hτ₀
  have mem (e : List ℕ) (he : e ∈ L1) (b : ZMod v) (σ τ : ℤ) (hσ : σ = 1 ∨ σ = -1)
      (hτ : τ = 1 ∨ τ = -1) :
      transl (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v))
        (vecOf (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v)) t (8 * c) e)
        (Indexed.equiv (b₀ - b)) (τ * σ) ∈ A :=
    hA ▸ transl_mem_cands (hv1 ▸ List.mem_map_of_mem he) (Indexed.equiv _).isLt (hsg _ _ hτ hσ)
  set E₀ := vecOf (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v)) t (8 * c) e₀ with hE₀def
  set a₁ := transl (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v))
    (vecOf (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v)) t (8 * c) e₁)
    (Indexed.equiv (b₀ - b₁)) ((σ₀ * τ₀) * σ₁) with ha₁
  set a₂ := transl (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v))
    (vecOf (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v)) t (8 * c) e₂)
    (Indexed.equiv (b₀ - b₂)) (σ₀ * σ₂) with ha₂
  set a₃ := transl (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v))
    (vecOf (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v)) t (8 * c) e₃)
    (Indexed.equiv (b₀ - b₃)) ((σ₀ * τ₀) * σ₃) with ha₃
  set B : ℕ := 2 * (2 * c) with hB
  set C₁ := (d₁.rotate (y₀ + t₀ - f₁).val).map fun a : ℕ => (a : ℤ) - B with hC₁
  set C₂ := (d₂.rotate (y₀ + t₀ - f₂).val).map fun a : ℕ => (a : ℤ) - B with hC₂
  have hl₁ : C₁.length = M := by rw [hC₁, List.length_map, List.length_rotate, hLD d₁ hd₁]
  have hl₂ : C₂.length = M := by rw [hC₂, List.length_map, List.length_rotate, hLD d₂ hd₂]
  have hCv : ∀ (F : ZMod M → ℤ) (d : List ℕ) (f : ZMod M), d.length = M →
      (∀ x < M, ((d.getD x 0 : ℕ) : ℤ) =
        (B : ℤ) + ChannelPowSearch.delta F s ((x : ZMod M) + f)) →
      ∀ y < M, ((d.rotate (y₀ + t₀ - f).val).map fun a : ℕ => (a : ℤ) - B).getD y 0 =
        σ₀ * ChannelPowSearch.delta F s ((y : ZMod M) + y₀) := by
    intro F d f hdl hd y hy
    rw [getD_rot hdl hy, hd _ (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne M))), ← hanti,
      add_sub_cancel_left]
    congr 1
    rw [ZMod.natCast_mod]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  have hC₁m : C₁ ∈ CC := hCC ▸ rot_mem_rots hd₁ (ZMod.val_lt _)
  have hC₂m : C₂ ∈ CC := hCC ▸ rot_mem_rots hd₂ (ZMod.val_lt _)
  -- Klein's level at every point of `V`
  have hkl : kl (2 * (c : ℤ)) v E₀ a₁ a₂ a₃ = true := by
    simp only [kl, List.all_eq_true, List.mem_range]
    intro z hz
    obtain ⟨x, rfl⟩ := exists_equiv_eq (H := ZMod v) hz
    rw [hE₀def, ha₁, ha₂, ha₃, getD_vecOf (Indexed.equiv x).isLt, hv₀, transl_val hσ₁ hr₁,
      transl_val hσ₂ hr₂, transl_val hσ₃ hr₃]
    have hk := fullPt_channels ε₁ ε ψ D hΦK hcardK (x + b₀)
    push_cast at hk
    rcases hτ₀ with h | h
    · rw [h, mul_one, fullPt_sign hσ₀]; exact hk
    · rw [h, show σ₀ * -1 * twist ε₁ ψ D (x + b₀) = -(σ₀ * twist ε₁ ψ D (x + b₀)) by ring,
        show σ₀ * -1 * twist (ε₁ + ε) ψ D (x + b₀) = -(σ₀ * twist (ε₁ + ε) ψ D (x + b₀)) by ring,
        fullPt_flip, fullPt_sign hσ₀]
      exact hk
  -- the order-8 level at every point of `ZMod M`
  have hfv : fV (c : ℤ) (mix v M E₀ a₁) (mix v M a₂ a₃) C₁ C₂ = true := by
    refine all4_of _ _ _ _ (by rw [length_mix, length_mix]) (by rw [length_mix, hl₁])
      (by rw [length_mix, hl₂]) fun y hy => ?_
    rw [length_mix] at hy
    have hYv : (y : ZMod M).val = y := ZMod.val_cast_of_lt hy
    have hr : y % v = (Indexed.equiv (π (y : ZMod M)) : ℕ) := by
      change y % v = (π (y : ZMod M)).val
      rw [hπv, hYv]
    have hlt : (Indexed.equiv (π (y : ZMod M)) : ℕ) < Indexed.size (ZMod v) :=
      (Indexed.equiv _).isLt
    rw [getD_mix hy, getD_mix hy, hr, hE₀def, ha₁, ha₂, ha₃, getD_vecOf hlt, hv₀,
      transl_val hσ₁ hr₁, transl_val hσ₂ hr₂, transl_val hσ₃ hr₃,
      hCv _ d₁ f₁ (hLD d₁ hd₁) hdv₁ y hy,
      hCv _ d₂ f₂ (hLD d₂ hd₂) hdv₂ y hy]
    set Y := (y : ZMod M) + y₀ with hY
    have hπY : π (y : ZMod M) + b₀ = π Y := by rw [hY, map_add, hy₀]
    have hsgY : sgY y * τ₀ = bitSign (par Y) := by
      rw [hY, map_add, bitSign_add, hpar (y : ZMod M), hYv]
    rw [hπY]
    have e1 : ∀ X R : ℤ, σ₀ * X + sgY y * (σ₀ * τ₀ * R) = σ₀ * (X + bitSign (par Y) * R) :=
      fun X R => by rw [← hsgY]; ring
    rw [e1, e1, fullZ_sign hσ₀]
    have h0 := comboZ_eq π par j hK hs0 hss hj1 φ₁ ε D Y 0
    have h1 := comboZ_eq π par j hK hs0 hss hj1 φ₁ ε D Y 1
    rw [← hψdef, ← hε₁def, ← hφ₂def] at h0 h1
    have hb (b : ZMod 2) := abs_le.1 (abs_contract_le (ε.prod φ₁) D (b, Y))
    simp only [card_fibre_eq hΦ hcardΦ] at hb
    have w0 := hb 0
    have w1 := hb 1
    rw [bitSign_add, hb1] at h1
    rw [add_zero, hb0] at h0
    rcases (show bitSign (par Y) = 1 ∨ bitSign (par Y) = -1 by
      rcases h01 (par Y) with h | h <;> rw [h]
      · exact Or.inl hb0
      · exact Or.inr hb1) with h | h <;>
    · rw [h] at h0 h1 ⊢
      simp only [fullZ, decide_eq_true_eq]
      omega
  exact false_of_joinZ (hj E₀ (hv0 ▸ List.mem_map_of_mem he₀)) (mem e₁ he₁ b₁ σ₁ (σ₀ * τ₀) hσ₁ hστ)
    (mem e₂ he₂ b₂ σ₂ σ₀ hσ₂ hσ₀) (mem e₃ he₃ b₃ σ₃ (σ₀ * τ₀) hσ₃ hστ) hC₁m hC₂m hl₁ hl₂ hkl hfv

open KleinJoin CosetSearch KleinTomography Klein3 in
/-- A row `Grp ms`, `λ ≥ 0`, with `Φ = (form 2 a₂, form M A₁)` onto `ZMod 2 × ZMod M`
(`us₁ ↦ (0, 1)`, `us₂ ↦ (1, 0)`), fibres `c`, `M = 4v`; `π`, `par` the reductions of `ZMod M`
to `ZMod v` and `ZMod 2`, `j = 2v ·`, their facts by `decide`; C10's hypotheses on `ZMod v`
(`n = k − λ`, the multiplier `t`) by trial division; lists `L0`, `L1` (`cosetListCheck`),
vectors, candidates `A`; the order-4 lists (`ChanList`, `CertLOK`, `rots`); `joinZ` finds no
choice: no SDS. -/
theorem not_hasSDS_of_z4z2Row {ms A₁ a₂ us₁ us₂ : List ℕ} {v M c k n t : ℕ} {lam s₀ s₂ : ℤ}
    (hM : M = 4 * v) (hv : 0 < v) (hdv : v ∣ M) (h2 : 2 ∣ M) (hjM : M ∣ 2 * v * 2)
    (hF₁ : FormOk M A₁ ms) (hF₂ : FormOk 2 a₂ ms)
    (hu₁ : form M A₁ ms hF₁ (Grp.ofList ms us₁) = 1)
    (hu₁' : form 2 a₂ ms hF₂ (Grp.ofList ms us₁) = 0)
    (hu₂ : form M A₁ ms hF₁ (Grp.ofList ms us₂) = 0)
    (hu₂' : form 2 a₂ ms hF₂ (Grp.ofList ms us₂) = 1)
    (hprod : ms.prod = c * (2 * M))
    (hK : ∀ d : ZMod M, ((ZMod.castHom hdv (ZMod v)) d = 0 ∧ (ZMod.castHom h2 (ZMod 2)) d = 0) ↔
      d = 0 ∨ d = ((2 * v : ℕ) : ZMod M))
    (hs0 : ((2 * v : ℕ) : ZMod M) ≠ 0)
    (hj1 : zmodMul 2 M (2 * v) hjM 1 = ((2 * v : ℕ) : ZMod M))
    (hpar : ∀ y : ZMod M, bitSign ((ZMod.castHom h2 (ZMod 2)) y) = sgY y.val)
    (hπv : ∀ y : ZMod M, ((ZMod.castHom hdv (ZMod v)) y).val = y.val % v)
    (hpp : ∀ e : ZMod 2, ∀ z : ZMod v,
      ∃ y : ZMod M, (ZMod.castHom h2 (ZMod 2)) y = e ∧ (ZMod.castHom hdv (ZMod v)) y = z)
    (hn : (n : ℤ) = k - lam) (hn0 : 0 < n) (hlam : 0 ≤ lam) (hcop : Nat.Coprime v n)
    (htH : Nat.Coprime t v)
    (hpf : ∀ p ∈ List.range (n + 1), n % p = 0 → IsPrimeTD p →
      ∃ f ∈ List.range v, t % v = p ^ f % v)
    (hs : s₀ * s₀ = k + lam * ((ms.prod : ℤ) - 1)) (hs₂ : s₂ * s₂ = n)
    {L0 L1 : List (List ℕ)} {VL0 VL1 A : List (List ℤ)}
    (hc : onGrp [v] (fun v add => cosetListCheck v add (8 * c) k lam t s₀ L0) = true)
    (hx : onGrp [v] (fun v add => cosetListCheck v add (8 * c) n 0 t s₂ L1) = true)
    (hv0 : onGrp [v] (fun v add => decide (L0.map (vecOf v add t (8 * c)) = VL0)) = true)
    (hv1 : onGrp [v] (fun v add => decide (L1.map (vecOf v add t (8 * c)) = VL1)) = true)
    (hA : onGrp [v] (fun v add => decide (cands v add VL1 = A)) = true)
    {T₁ L₁ T₂ L₂ u : ℕ} {R₁ : List (ℕ × Bool)} {certs : List Cert} {LD : List (List ℕ)}
    (hch : ChanList M k lam 2 1 v (2 * v) T₁ L₁ T₂ L₂ u R₁ certs)
    (hcert : ∀ ct ∈ certs,
      CertLOK M (2 * (2 * c)) ((k : ℤ) - lam).toNat (2 * v) T₁ T₂ (2 == 2) LD ct)
    {CC : List (List ℤ)} (hCC : rots M (2 * (2 * c)) LD = CC) (hLD : ∀ d ∈ LD, d.length = M)
    {BkR BkC BkD : List (ℕ × List (List ℤ))}
    (hj : ∀ E₀ ∈ VL0, joinZ c v M E₀ A CC BkR BkC BkD = true)
    (inst : Fintype (Grp ms)) : ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  have : NeZero v := ⟨hv.ne'⟩
  have : NeZero M := ⟨by omega⟩
  obtain ⟨hds, hc⟩ := onGrp_spec hc
  obtain ⟨hds1, hx⟩ := onGrp_spec hx
  obtain ⟨hds2, hv0⟩ := onGrp_spec hv0
  obtain ⟨hds3, hv1⟩ := onGrp_spec hv1
  obtain ⟨hds4, hA⟩ := onGrp_spec hA
  have hΦ : Function.Surjective ((form 2 a₂ ms hF₂).prod (form M A₁ ms hF₁)) := by
    rintro ⟨e, y⟩
    refine ⟨y.val • Grp.ofList ms us₁ + e.val • Grp.ofList ms us₂, ?_⟩
    rw [map_add, map_nsmul, map_nsmul, AddMonoidHom.prod_apply, AddMonoidHom.prod_apply, hu₁,
      hu₁', hu₂, hu₂', Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, smul_zero, smul_zero,
      add_zero, zero_add, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
  have hcard : Fintype.card (Grp ms) = c * (2 * M) := by rw [Grp.card_eq, hprod]
  refine false_of_z4z2 hD hM (form M A₁ ms hF₁) (form 2 a₂ ms hF₂) hΦ hcard
    (ZMod.castHom hdv (ZMod v)).toAddMonoidHom (ZMod.castHom h2 (ZMod 2)).toAddMonoidHom
    (zmodMul 2 M (2 * v) hjM) hK hs0 hj1 hpar hπv hpp hn hn0 hlam hcop htH
    (fun p hp hpn => ?_) (by rw [hs, hprod, ZMod.card, hM]; push_cast; ring) hs₂
    hc hx (of_decide_eq_true hv0) (of_decide_eq_true hv1) (of_decide_eq_true hA) hch hcert hCC hLD
    hj
  obtain ⟨f, -, hf⟩ := hpf p (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hn0 hpn)))
    (Nat.mod_eq_zero_of_dvd hpn) (isPrimeTD_of_prime hp)
  exact ⟨f, zmod_nsmul_eq_of_mod hf⟩

end SignedDifferenceSets
