module

public import SignedDifferenceSets.LiftFibre
public import SignedDifferenceSets.LiftSearch
public import SignedDifferenceSets.MultiplierPartial
public import SignedDifferenceSets.Rigid

/-!
# RL: a rigid image and its lift (O2's rule, hand-over H127, H147)

On a quotient `H = Grp ds` with `n = q²`, every prime of `q` self-conjugate on `H` and `|H|`
prime to `q`, the coset sums of an SDS are rigid: `Y = b + ε q [h]` (`Rigid.eq_rigid`). Take
`H̃ = Grp hs` with `H` a quotient of `H̃` and `|H̃|` prime to `n`: C10 fixes a translate `a` of the
coset sums on `H̃` by `t`, its fibre sums over `H` are the translate `Y(· + ψ b)` of `Y`, again
rigid, with its point `h'` fixed by `t` and `N b + ε q = s`. So for the sign `ε` and the fixed
point `h'`, `a` meets C3 on `H̃`, is fixed by `t` and has fibre sums `b + ε q [h']`: `fibSearch`
finds none (`rigidCover`, `JobsPass`: one job per sign and fixed point of `t` on `H`), and the row
has no SDS (`not_hasSDS_of_rigidRow`).
-/

@[expose] public section

namespace SignedDifferenceSets

open CosetSearch OrbitSearch LiftFibre LiftSearch

/-- The position of `x` in `js`, `js.length` when absent. -/
def posIn : List ℕ → ℕ → ℕ
  | [], _ => 0
  | j :: js, x => if x = j then 0 else posIn js x + 1

theorem posIn_eq_iff : ∀ {js : List ℕ}, js.Nodup → ∀ {i : ℕ} (hi : i < js.length) (x : ℕ),
    posIn js x = i ↔ x = js[i]
  | [], _, _, hi, _ => absurd hi (by simp)
  | j :: js, _, 0, _, x => by
    change (if x = j then 0 else posIn js x + 1) = 0 ↔ x = j
    by_cases h : x = j
    · rw [ite_eq_left h]
      exact iff_of_true rfl h
    · rw [ite_eq_right h]
      exact iff_of_false (Nat.add_one_ne_zero _) h
  | j :: js, hnd, i + 1, hi, x => by
    have hnd' := List.nodup_cons.1 hnd
    have hi' : i < js.length := by simpa using hi
    have ih := posIn_eq_iff hnd'.2 hi' x
    change (if x = j then 0 else posIn js x + 1) = i + 1 ↔ x = js[i]
    by_cases h : x = j
    · rw [ite_eq_left h]
      have hne : x ≠ js[i] := fun hx => hnd'.1 (by rw [← h, hx]; exact List.getElem_mem _)
      exact iff_of_false (fun h0 => Nat.add_one_ne_zero i h0.symm) hne
    · rw [ite_eq_right h, Nat.add_right_cancel_iff]
      exact ih

/-- The fibre search on `Grp hs` tracking the fibres `js` of `Grp hs → Grp ds` (`qIdx`; a number
in an untracked fibre maps past the end). -/
def fibRow (hs ds js : List ℕ) (c k : ℕ) (lam : ℤ) (t : ℕ) (s : ℤ) (tgt : List ℤ) : Bool :=
  nodupB js && js.all (fun j => Nat.blt j ds.prod) &&
    onGrp hs fun v add =>
      fibCheck v js.length add (fun y => posIn js (qIdx hs ds y)) c k lam t s tgt

/-- The split search's top: the fibres checked, labels checked, targets of length `|js|`, at most
`M` nodes `d` levels down. -/
def fibTop (hs ds js : List ℕ) (c k : ℕ) (lam : ℤ) (t : ℕ) (s : ℤ) (tgt : List ℤ) (d M : ℕ) :
    Bool :=
  nodupB js && js.all (fun j => Nat.blt j ds.prod) &&
    onGrp hs fun v add => cycLabelsOK v add t && Nat.beq tgt.length js.length &&
      decide ((fibNodes v js.length add (fun y => posIn js (qIdx hs ds y)) c k lam t s tgt
        d).length ≤ M)

/-- The split search's nodes `a, …, b − 1`, `d` levels down, all pass. -/
def fibSlice (hs ds js : List ℕ) (c k : ℕ) (lam : ℤ) (t : ℕ) (s : ℤ) (tgt : List ℤ)
    (d a b : ℕ) : Bool :=
  onGrp hs fun v add => LiftFibre.sliceAll
    (fibNodes v js.length add (fun y => posIn js (qIdx hs ds y)) c k lam t s tgt d)
    (fibRun v add c k lam t s) a b

/-- The fibre search from its top and slices `[0, c₁), [c₁, c₂), …` of the nodes `d` levels
down. -/
theorem fibRow_of_slices {hs ds js : List ℕ} {c k : ℕ} {lam : ℤ} {t : ℕ} {s : ℤ}
    {tgt : List ℤ} {d : ℕ} (cuts : List ℕ)
    (htop : fibTop hs ds js c k lam t s tgt d (lastCut 0 cuts) = true)
    (hsl : SlicesPass (fibSlice hs ds js c k lam t s tgt d) (0 :: cuts)) :
    fibRow hs ds js c k lam t s tgt = true := by
  simp only [fibTop, Bool.and_eq_true] at htop
  obtain ⟨⟨hnd, hall⟩, htop⟩ := htop
  obtain ⟨hh, htop⟩ := onGrp_spec htop
  simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at htop
  have e : fibSlice hs ds js c k lam t s tgt d = fun a b =>
      LiftFibre.sliceAll (fibNodes (@Indexed.size (Grp hs) _ (Grp.indexed hs hh)) js.length
          (@Indexed.addIdx (Grp hs) _ (Grp.indexed hs hh)) (fun y => posIn js (qIdx hs ds y))
          c k lam t s tgt d)
        (fibRun (@Indexed.size (Grp hs) _ (Grp.indexed hs hh))
          (@Indexed.addIdx (Grp hs) _ (Grp.indexed hs hh)) c k lam t s) a b := by
    funext a b
    simp only [fibSlice, onGrp, dite_eq_left hh]
  rw [e] at hsl
  simp only [fibRow, hnd, hall, Bool.true_and, onGrp, dite_eq_left hh]
  exact fibCheck_of_nodes htop.1.1 htop.1.2 fun n hn =>
    LiftFibre.all_of_sliceAll cuts 0 hsl htop.2 n (by rwa [List.drop_zero])

/-- No `a` on `Grp hs` fixed by `t` meets C3's demands (fibres `c`), has `Σ a = s` and fibre sums
`tgt` over `Grp ds` when `fibRow` holds. -/
theorem false_of_fibRow {hs ds js : List ℕ} (hde : Dvds ds hs) (hd : ∀ x ∈ ds, 0 < x)
    {c k : ℕ} {lam : ℤ} {t : ℕ} {s : ℤ} {tgt : List ℤ} {g : ℕ → ℤ}
    (h : fibRow hs ds js c k lam t s tgt = true) (htgt : tgt = js.map g) [Fintype (Grp hs)]
    {a : Grp hs → ℤ} (hdm : Demands c k lam a) (hm : (k : ℤ) ≤ ∑ x, maxMarked c (a x))
    (ht : ∀ x, a (t • x) = a x) (hsum : ∑ x, a x = s)
    (hY : ∀ y : Grp ds, ∑ x ∈ Finset.univ.filter (fun x => quot hs ds hde x = y), a x =
      g (@Indexed.equiv _ _ (Grp.indexed ds hd) y : ℕ)) : False := by
  classical
  simp only [fibRow, Bool.and_eq_true] at h
  obtain ⟨⟨hnd, hall⟩, h⟩ := h
  have hnd' := nodup_of_nodupB js hnd
  have hlt : ∀ j ∈ js, j < ds.prod := fun j hj => by
    simpa using List.all_eq_true.1 hall j hj
  obtain ⟨hh, hchk⟩ := onGrp_spec h
  let _ : Indexed (Grp hs) := Grp.indexed hs hh
  let _ : Indexed (Grp ds) := Grp.indexed ds hd
  let f : ℕ → ℤ := fun y =>
    if hy : y < Indexed.size (Grp hs) then a (Indexed.equiv.symm ⟨y, hy⟩) else 0
  have hfe (x : Grp hs) : f (Indexed.equiv x) = a x := by simp [f]
  have hsurj (y : ℕ) (hy : y < Indexed.size (Grp hs)) :
      ∃ x : Grp hs, (Indexed.equiv x : ℕ) = y :=
    ⟨Indexed.equiv.symm ⟨y, hy⟩, by simp⟩
  have hsumF (F : ℤ → ℤ) :
      ∑ y ∈ Finset.range (Indexed.size (Grp hs)), F (f y) = ∑ x, F (a x) := by
    rw [← sum_equiv (G := Grp hs) fun y => F (f y)]
    simp only [hfe]
  refine fibCheck_sound hchk f (fun y hy => ?_) (fun y hy => ?_) ?_ ?_ ?_ ?_ ?_
    (fun y g hy hg => ?_) (fun g hg0 hg => ?_) (fun j hj => ?_)
  · obtain ⟨x, rfl⟩ := hsurj y hy
    rw [hfe]
    exact hdm.bound x
  · obtain ⟨x, rfl⟩ := hsurj y hy
    rw [← Indexed.equiv_nsmul x t t le_rfl, hfe, hfe, ht]
  · rw [← hsum]
    exact hsumF fun x => x
  · rw [hsumF fun x => x * x]
    exact hdm.sq
  · rw [hsumF fun x => |x|]
    exact hdm.abs
  · rw [hsumF fun x => |x|]
    exact hdm.parity
  · rw [hsumF fun x => maxMarked c x]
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
    rw [← hdm.corr gH hne,
      ← sum_equiv (G := Grp hs) fun y => f y * f (Indexed.addIdx (Grp hs) y (Indexed.equiv gH))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Indexed.equiv_add, hfe, hfe]
  · rw [← sum_equiv (G := Grp hs) (fun i => if posIn js (qIdx hs ds i) = j then f i else 0)]
    simp only [posIn_eq_iff hnd' hj, hfe, qIdx_spec hs ds hde hh hd]
    have hj' : js[j] < Indexed.size (Grp ds) := by
      rw [size_grp]; exact hlt _ (List.getElem_mem _)
    set y0 : Grp ds := Indexed.equiv.symm ⟨js[j], hj'⟩
    have hj0 : js[j] = (Indexed.equiv y0 : ℕ) := by simp [y0]
    rw [htgt, List.getD_eq_getElem _ 0 (by simpa using hj), List.getElem_map, hj0, ← hY y0,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hq : quot hs ds hde x = y0 <;> simp [hq, Fin.val_inj]

/-- The rigid image's value at `j`: `b + e` at `h0`, `b` elsewhere. -/
def rigidG (b e : ℤ) (h0 j : ℕ) : ℤ := if j = h0 then b + e else b

/-- The jobs `(h0, b, e)` cover the rigid lift: for each sign `ε` with `N ∣ s − ε q` and each fixed
point `h0` of `x ↦ t x` on `Grp ds` (`N = |Grp ds|`), the job `(h0, (s − ε q) / N, ε q)`. -/
def rigidCover (ds : List ℕ) (q t : ℕ) (s : ℤ) (jobs : List (ℕ × ℤ × ℤ)) : Bool :=
  onGrp ds fun N addH => [(1 : ℤ), -1].all fun ε =>
    !((s - ε * q) % N == 0) || (List.range N).all fun h0 =>
      !(mulIdx addH h0 t t == h0) || jobs.contains (h0, (s - ε * q) / N, ε * q)

/-- The fibre search of each job `(h0, b, e)` on the tracked fibres `js`: targets `rigidG`. -/
def JobsPass (hs ds js : List ℕ) (ct k : ℕ) (lam : ℤ) (t : ℕ) (s : ℤ) :
    List (ℕ × ℤ × ℤ) → Prop
  | [] => True
  | (h0, b, e) :: rest => fibRow hs ds js ct k lam t s (js.map (rigidG b e h0)) = true ∧
      JobsPass hs ds js ct k lam t s rest

theorem JobsPass.cons {hs ds js : List ℕ} {ct k : ℕ} {lam : ℤ} {t : ℕ} {s : ℤ} {h0 : ℕ}
    {b e : ℤ} {rest : List (ℕ × ℤ × ℤ)}
    (h : fibRow hs ds js ct k lam t s (js.map (rigidG b e h0)) = true)
    (h' : JobsPass hs ds js ct k lam t s rest) :
    JobsPass hs ds js ct k lam t s ((h0, b, e) :: rest) :=
  ⟨h, h'⟩

theorem JobsPass.nil {hs ds js : List ℕ} {ct k : ℕ} {lam : ℤ} {t : ℕ} {s : ℤ} :
    JobsPass hs ds js ct k lam t s [] := trivial

theorem JobsPass.mem {hs ds js : List ℕ} {ct k : ℕ} {lam : ℤ} {t : ℕ} {s : ℤ} :
    ∀ {jobs : List (ℕ × ℤ × ℤ)}, JobsPass hs ds js ct k lam t s jobs → ∀ {h0 : ℕ} {b e : ℤ},
      (h0, b, e) ∈ jobs → fibRow hs ds js ct k lam t s (js.map (rigidG b e h0)) = true
  | [], _, _, _, _, hm => by simp at hm
  | (h0', b', e') :: rest, h, h0, b, e, hm => by
    rcases List.mem_cons.1 hm with he | hm
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact h.1
    · exact JobsPass.mem h.2 hm

/-- A row `Grp ms`, `k`, `λ` for RL: `Grp hs` a quotient of `Grp ms` (fibres `ct`) and `Grp ds` a
quotient of `Grp hs` (fibres `c` over `Grp ms`, `|Grp ds| > 1`); `n = k − λ = q²` with `|Grp hs|`
prime to `q`; `t` prime to `|Grp hs|` and a power of each prime of `q` on every factor of `hs`;
each prime of `q` self-conjugate on `Grp ds` (`d ∣ p^i + 1`); `s ≥ 0` with `s² = k + λ (v − 1)`.
All by trial division, for `decide +kernel`. -/
def RigidRow (ms hs ds : List ℕ) (c ct k : ℕ) (lam : ℤ) (q t : ℕ) (s : ℤ) : Prop :=
  Dvds hs ms ∧ Dvds ds hs ∧ (∀ x ∈ hs, 0 < x) ∧ ms.prod = c * ds.prod ∧
    ms.prod = ct * hs.prod ∧ (k : ℤ) - lam = (q : ℤ) * q ∧ 0 < q ∧ 1 < ds.prod ∧
    Nat.Coprime hs.prod q ∧ Nat.Coprime t hs.prod ∧
    (∀ p ∈ List.range (q + 1), q % p = 0 → IsPrimeTD p →
      ∃ f ∈ List.range hs.prod, ∀ d ∈ hs, t % d = p ^ f % d) ∧
    (∀ p ∈ List.range (q + 1), q % p = 0 → IsPrimeTD p →
      ∃ i ∈ List.range (ds.prod + 1), 0 < i ∧ ∀ d ∈ ds, (p ^ i + 1) % d = 0) ∧
    0 ≤ s ∧ s * s = k + lam * ((ms.prod : ℤ) - 1)

instance (ms hs ds : List ℕ) (c ct k : ℕ) (lam : ℤ) (q t : ℕ) (s : ℤ) :
    Decidable (RigidRow ms hs ds c ct k lam q t s) := by
  unfold RigidRow; infer_instance

/-- An RL row has no SDS: the coset sums on `Grp ds` are rigid, the fixed translate on `Grp hs`
has them (translated) as fibre sums, and every job (`rigidCover`, `JobsPass`) is empty. -/
theorem not_hasSDS_of_rigidRow {ms hs ds : List ℕ} {c ct k : ℕ} {lam : ℤ} {q t : ℕ} {s : ℤ}
    {js : List ℕ} {jobs : List (ℕ × ℤ × ℤ)} (h : RigidRow ms hs ds c ct k lam q t s)
    (hc : rigidCover ds q t s jobs = true) (hj : JobsPass hs ds js ct k lam t s jobs)
    (inst : Fintype (Grp ms)) : ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D₀, hD₀⟩
  obtain ⟨hhv, hde, hhs, hprod, hprodt, hn, hq0, hN1, hcop, htH, hpf, hsc, hs0, hss⟩ := h
  obtain ⟨hd, hjobs⟩ := onGrp_spec hc
  let _ : Fintype (Grp hs) := Grp.fintype hs hhs
  let _ : Fintype (Grp ds) := Grp.fintype ds hd
  let _ : Indexed (Grp ds) := Grp.indexed ds hd
  have hφ := quot_surjective ms hs hhv
  have hψ := quot_surjective hs ds hde
  set φ := quot ms hs hhv
  set ψ := quot hs ds hde
  have hχ : Function.Surjective (ψ.comp φ) := hψ.comp hφ
  have hcardt : Fintype.card (Grp ms) = ct * Fintype.card (Grp hs) := by
    rw [Grp.card_eq, Grp.card_eq, hprodt]
  have hcard : Fintype.card (Grp ms) = c * Fintype.card (Grp ds) := by
    rw [Grp.card_eq, Grp.card_eq, hprod]
  have hq0' : (q : ℤ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hn0 : (k : ℤ) - lam ≠ 0 := by rw [hn]; exact mul_ne_zero hq0' hq0'
  have hdvd : ds.prod ∣ hs.prod := Dvds.prod_dvd _ _ hde
  have hcopq : IsCoprime (Fintype.card (Grp hs) : ℤ) (q : ℤ) := by
    rw [Grp.card_eq]; exact Nat.isCoprime_iff_coprime.2 hcop
  have hcopn : IsCoprime (Fintype.card (Grp hs) : ℤ) ((k : ℤ) - lam) := by
    rw [hn]; exact hcopq.mul_right hcopq
  have hcopqH : IsCoprime (Fintype.card (Grp ds) : ℤ) (q : ℤ) := by
    rw [Grp.card_eq]; exact Nat.isCoprime_iff_coprime.2 (Nat.Coprime.coprime_dvd_left hdvd hcop)
  have hc1 : 1 ≤ c := one_le_of_card hcard
  have hct1 : 1 ≤ ct := one_le_of_card hcardt
  -- every prime of `q` is self-conjugate on `Grp ds`, and `t` is a multiplier on `Grp hs`
  have hscH : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ q →
      ∃ i : ℕ, 0 < i ∧ ∀ x : Grp ds, p ^ i • x = -x := by
    intro p hp hpq
    have hpq' : p ∣ q := Int.natCast_dvd_natCast.1 hpq
    obtain ⟨i, -, hi, hdi⟩ := hsc p (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hq0 hpq')))
      (Nat.mod_eq_zero_of_dvd hpq') (isPrimeTD_of_prime hp)
    refine ⟨i, hi, fun x => ?_⟩
    have := Grp.nsmul_eq_zero (N := p ^ i + 1) ds
      (fun d hd' => Nat.dvd_of_mod_eq_zero (hdi d hd')) x
    rw [add_smul, one_smul] at this
    exact eq_neg_of_add_eq_zero_left this
  have htp : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (k : ℤ) - lam →
      ∃ f : ℕ, ∀ x : Grp hs, t • x = p ^ f • x := by
    intro p hp hpn
    rw [hn] at hpn
    have hpq : (p : ℤ) ∣ q := ((Nat.prime_iff_prime_int.1 hp).dvd_or_dvd hpn).elim id id
    have hpq' : p ∣ q := Int.natCast_dvd_natCast.1 hpq
    obtain ⟨f, -, hf⟩ := hpf p (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hq0 hpq')))
      (Nat.mod_eq_zero_of_dvd hpq') (isPrimeTD_of_prime hp)
    exact ⟨f, Grp.nsmul_eq_of_mod hs hf⟩
  have hbijH : Function.Bijective fun x : Grp hs => t • x :=
    Finite.injective_iff_bijective.1 (by
      simpa only [natCast_zsmul] using zsmul_injective_of_isCoprime (G := Grp hs) (z := t)
        (Nat.isCoprime_iff_coprime.2 (by rw [Grp.card_eq]; exact htH)))
  have hinjD : Function.Injective fun x : Grp ds => t • x := by
    simpa only [natCast_zsmul] using zsmul_injective_of_isCoprime (G := Grp ds) (z := t)
      (Nat.isCoprime_iff_coprime.2 (by
        rw [Grp.card_eq]; exact Nat.Coprime.coprime_dvd_right hdvd htH))
  have hsize : Indexed.size (Grp ds) = ds.prod := size_grp ds hd
  -- an SDS whose coset sums on `Grp hs` add up to `s` dies
  have key : ∀ D : Grp ms → SignType, IsSDS k lam D → ∑ x, contract φ D x = s → False := by
    intro D hD hsum
    obtain ⟨bt, hbt⟩ := hD.exists_translate_fixed_contract' φ hφ hcardt hn0 hcopn
    have hfix := hbt t (by rw [Grp.card_eq]; exact htH) htp
    -- the image on `Grp ds` is rigid
    have hYac : ∀ g, ∑ y, contract (ψ.comp φ) D y * contract (ψ.comp φ) D (y + g) =
        (if g = 0 then (q : ℤ) * q else 0) + lam * c := by
      intro g
      by_cases hg : g = 0
      · subst hg
        simp only [add_zero, ite_true]
        rw [hD.contract_sq (ψ.comp φ), card_fibre_eq hχ hcard, Nat.cast_sub hc1, Nat.cast_one,
          ← hn]
        ring
      · rw [hD.contract_autocorr (ψ.comp φ) g hg, card_fibre_eq hχ hcard, ite_eq_right hg,
          zero_add]
    have hcong := Rigid.congr_mod_of_selfConj hq0' hYac hscH hcopqH (Grp.exists_ne_zero ds hN1)
    obtain ⟨bY, h0, ε, hε, hYx⟩ :=
      Rigid.eq_rigid hq0' hYac hcong (by rw [Grp.card_eq]; omega)
    -- the fixed translate's fibre sums are the translated image
    set a' : Grp hs → ℤ := fun x => contract φ D (x + bt) with ha'
    have hfib (y : Grp ds) : ∑ x ∈ Finset.univ.filter (fun x => ψ x = y), a' x =
        contract (ψ.comp φ) D (y + ψ bt) := by
      rw [MF.contract_comp_sum φ ψ D (y + ψ bt), Finset.sum_filter, Finset.sum_filter]
      exact Fintype.sum_equiv (Equiv.addRight bt) _ _ fun x => by simp [ha', map_add]
    have hfixY := MF.contract_comp_fixed φ ψ D hbijH hinjD hfix
    -- its point is fixed by `t`
    set h' := h0 - ψ bt with hh'
    have hh0 : h' + ψ bt = h0 := by rw [hh', sub_add_cancel]
    have hth' : t • h' = h' := by
      by_contra hne
      have h1 := hfixY h'
      rw [hh0, hYx, hYx, ite_eq_left rfl, ite_eq_right] at h1
      · rcases hε with rfl | rfl <;> [exact hq0' (by linarith); exact hq0' (by linarith)]
      · intro heq
        exact hne (add_right_cancel (heq.trans hh0.symm))
    -- `N bY + ε q = s`
    have hsY : ∑ y, contract (ψ.comp φ) D y = s := by
      rw [MF.sum_contract, ← MF.sum_contract φ, hsum]
    have hsY2 : ∑ y, contract (ψ.comp φ) D y = (ds.prod : ℤ) * bY + ε * q := by
      simp only [hYx, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Grp.card_eq]
    have hNpos : (0 : ℤ) < ds.prod := by exact_mod_cast (by omega : 0 < ds.prod)
    have hdivN : (s - ε * q) % (ds.prod : ℤ) = 0 := by
      rw [← hsY, hsY2, add_sub_cancel_right, Int.mul_emod_right]
    have hbY : (s - ε * q) / (ds.prod : ℤ) = bY := by
      rw [← hsY, hsY2, add_sub_cancel_right, Int.mul_ediv_cancel_left _ hNpos.ne']
    -- the job for `ε` and `h'`
    have hjob : fibRow hs ds js ct k lam t s
        (js.map (rigidG bY (ε * q) (Indexed.equiv h' : ℕ))) = true := by
      rw [hsize] at hjobs
      have hε' : ε ∈ [(1 : ℤ), -1] := by rcases hε with rfl | rfl <;> simp
      have h1 := List.all_eq_true.1 hjobs ε hε'
      simp only [hdivN, beq_self_eq_true, Bool.not_true, Bool.false_or, List.all_eq_true,
        List.mem_range] at h1
      have h2 := h1 (Indexed.equiv h' : ℕ) (hsize ▸ (Indexed.equiv h').isLt)
      rw [← Indexed.equiv_nsmul h' t t le_rfl, hth', beq_self_eq_true, Bool.not_true,
        Bool.false_or, List.contains_iff_mem, hbY] at h2
      exact hj.mem h2
    -- the demands of the translate on `Grp hs`
    have hfibt := card_fibre_eq hφ hcardt
    have hdem : Demands ct k lam (contract φ D) :=
      { bound := fun x => by
          have := abs_contract_le φ D x
          rwa [hfibt] at this
        sq := by rw [hD.contract_sq φ, hfibt 0, Nat.cast_sub hct1, Nat.cast_one]
        corr := fun g hg => by rw [hD.contract_autocorr φ g hg, hfibt]
        abs := hD.sum_abs_contract_le φ
        parity := hD.sum_abs_contract_parity φ }
    have hmm : (k : ℤ) ≤ ∑ x, maxMarked ct (contract φ D x) := by
      rw [← hD.sum_marked φ]
      refine Finset.sum_le_sum fun x _ => marked_le_maxMarked _ D x ?_
      have := marked_le_card φ D x
      rw [hfibt] at this
      exact_mod_cast this
    refine false_of_fibRow hde hd hjob rfl (a := a') (hdem.translate bt) ?_ hfix ?_ fun y => ?_
    · rw [Fintype.sum_equiv (Equiv.addRight bt) (fun x => maxMarked ct (a' x))
        (fun u => maxMarked ct (contract φ D u)) fun _ => rfl]
      exact hmm
    · rw [← hsum]
      exact Fintype.sum_equiv (Equiv.addRight bt) _ _ fun _ => rfl
    · rw [hfib, hYx, rigidG]
      by_cases hy : y = h'
      · subst hy
        rw [ite_eq_left hh0, ite_eq_left rfl]
      · have hy' : (Indexed.equiv y : ℕ) ≠ Indexed.equiv h' := fun e =>
          hy (Indexed.equiv.injective (Fin.ext e))
        rw [ite_eq_right hy', ite_eq_right fun e => hy (add_right_cancel (e.trans hh0.symm)),
          add_zero]
  -- the sign of `Σ D`
  have hac : ∀ g, ∑ x, contract φ D₀ x * contract φ D₀ (x + g) =
      (if g = 0 then (k : ℤ) - lam else 0) + lam * ct := by
    intro g
    by_cases hg : g = 0
    · subst hg
      simp only [add_zero, ite_true]
      rw [hD₀.contract_sq φ, card_fibre_eq hφ hcardt, Nat.cast_sub hct1, Nat.cast_one]
      ring
    · rw [hD₀.contract_autocorr φ g hg, card_fibre_eq hφ hcardt, ite_eq_right hg, zero_add]
  have hsq := sum_sq_of_autocorr hac
  have hv : ((ms.prod : ℕ) : ℤ) = ct * Fintype.card (Grp hs) := by
    rw [Grp.card_eq, hprodt, Nat.cast_mul]
  have hss' : (∑ x, contract φ D₀ x) * (∑ x, contract φ D₀ x) = s * s := by
    rw [← sq, hsq, hss, hv]
    ring
  rcases mul_self_eq_mul_self_iff.1 hss' with h1 | h1
  · exact key D₀ hD₀ h1
  · refine key (fun x => -D₀ x) hD₀.neg ?_
    simp only [MF.contract_neg, Finset.sum_neg_distrib, h1, neg_neg]

end SignedDifferenceSets
