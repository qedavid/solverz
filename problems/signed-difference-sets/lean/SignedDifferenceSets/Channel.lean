module

public import SignedDifferenceSets.CosetSearchWitt
public import SignedDifferenceSets.KleinTomography
public import SignedDifferenceSets.LinearMaps

/-!
# Channels of order 2 (Tan 2018, Thm 3.4 for `u = 2`) and rows with no channel

For an SDS `D` on `G`, `ψ : G →+ H` with `|H|` prime to `n = k − λ`, and `ε : G →+ ZMod 2`
nontrivial on `ker ψ`, the channel `X = twist ε ψ D`, `X(h) = Σ_{ψ x = h} (−1)^{ε x} D(x)`, has
autocorrelation `n δ` (`twist_autocorr_of_isSDS`). C10's lemma for integer vectors
(`exists_translate_fixed_of_autocorr'` with `μ = 0`) is then Tan's Thm 3.4 for `u = 2` in normal
form A: one translate of `X` is fixed by every multiplier `t` of `H` at once
(`IsSDS.exists_translate_fixed_twist`). The unit is `1`, and form B is never needed: `Σ X = ±√n`
is prime to `|H|`, so the centroid fixes the translate.

With fibres of size `c`, `X` meets `Demands c n 0` (`Σ |X| ≤ Σ X² = n`, `twist_demands`) and, for
`λ ≥ 0`, `n ≤ Σ maxMarked c X` (`X ≡ contract (mod 2)`). So the coset search with `(k, λ) = (n, 0)`
and sum `√n` covers every channel of order 2; when it is empty the row dies
(`false_of_twistCheck`; on the table's groups `not_hasSDS_of_twistRow`, `ε` a form).
-/

@[expose] public section

namespace SignedDifferenceSets

open KleinTomography CosetSearch OrbitSearch

section Channel

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
  [DecidableEq H] {k : ℕ} {lam : ℤ} {D : G → SignType}

theorem abs_bitSign (e : ZMod 2) : |bitSign e| = 1 := by
  unfold bitSign
  split_ifs <;> simp

omit [Fintype H] in
/-- A channel value is at most its fibre's size. -/
theorem abs_twist_le (ε : G →+ ZMod 2) (ψ : G →+ H) (D : G → SignType) (h : H) :
    |twist ε ψ D h| ≤ (fibre ψ h).card := by
  unfold twist
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [abs_mul, abs_bitSign, one_mul]
  rcases D x with _ | _ | _ <;> simp

/-- Tan 2018, Thm 3.4 for a channel of order 2, in normal form A: some translate of the channel
`twist ε ψ D` is fixed by every multiplier `t` of `H` (prime to `|H|`, a power of each prime of
`n` on `H`) at once. -/
theorem IsSDS.exists_translate_fixed_twist (hD : IsSDS k lam D) (ε : G →+ ZMod 2)
    (ψ : G →+ H) {u : G} (hu : ψ u = 0) (hεu : ε u = 1) (hn0 : (k : ℤ) - lam ≠ 0)
    (hcop : IsCoprime (Fintype.card H : ℤ) ((k : ℤ) - lam)) :
    ∃ b : H, ∀ t : ℕ, Nat.Coprime t (Fintype.card H) →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ (k : ℤ) - lam → ∃ f : ℕ, ∀ x : H, t • x = p ^ f • x) →
        ∀ h, twist ε ψ D (t • h + b) = twist ε ψ D (h + b) :=
  exists_translate_fixed_of_autocorr' (μ := 0)
    (fun g => by rw [add_zero]; exact twist_autocorr_of_isSDS hD ε ψ hu hεu g) hn0 hcop

theorem abs_le_mul_self (x : ℤ) : |x| ≤ x * x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have h1 : 1 ≤ |x| := Int.one_le_abs hx
    nlinarith [abs_mul_abs_self x]

/-- A channel of order 2 meets what the coset search demands with `(k, λ) = (n, 0)`. -/
theorem twist_demands (hD : IsSDS k lam D) (ε : G →+ ZMod 2) (ψ : G →+ H)
    (hψ : Function.Surjective ψ) {c : ℕ} (hcard : Fintype.card G = c * Fintype.card H)
    {u : G} (hu : ψ u = 0) (hεu : ε u = 1) {n : ℕ} (hn : (n : ℤ) = k - lam) :
    Demands c n 0 (twist ε ψ D) where
  bound h := by
    have := abs_twist_le ε ψ D h
    rwa [card_fibre_eq hψ hcard] at this
  sq := by rw [twist_sq_of_isSDS hD ε ψ hu hεu, hn]; ring
  corr g hg := by rw [twist_autocorr_of_isSDS hD ε ψ hu hεu g]; simp [hg]
  abs := by
    rw [hn, ← twist_sq_of_isSDS hD ε ψ hu hεu]
    exact Finset.sum_le_sum fun h _ => abs_le_mul_self _
  parity := by
    rw [hn, ← twist_sq_of_isSDS hD ε ψ hu hεu, ← Finset.sum_sub_distrib, ← Int.even_iff]
    refine Finset.even_sum _ fun h _ => ?_
    rw [← abs_mul_abs_self, show |twist ε ψ D h| * |twist ε ψ D h| - |twist ε ψ D h| =
      |twist ε ψ D h| * (|twist ε ψ D h| - 1) by ring]
    exact Int.even_mul_pred_self _

/-- For `λ ≥ 0`, `n ≤ k` marked elements fit in the fibres: `n ≤ Σ maxMarked c X`. -/
theorem twist_le_sum_maxMarked (hD : IsSDS k lam D) (ε : G →+ ZMod 2) (ψ : G →+ H)
    (hψ : Function.Surjective ψ) {c : ℕ} (hcard : Fintype.card G = c * Fintype.card H)
    {n : ℕ} (hn : (n : ℤ) = k - lam) (hlam : 0 ≤ lam) :
    (n : ℤ) ≤ ∑ h, maxMarked c (twist ε ψ D h) := by
  have e (h : H) : maxMarked c (twist ε ψ D h) = maxMarked c (contract ψ D h) := by
    have := two_dvd_twist_sub ε ψ D h
    unfold maxMarked
    split_ifs <;> omega
  simp only [e]
  calc (n : ℤ) ≤ k := by rw [hn]; linarith
    _ = ∑ h, (marked ψ D h : ℤ) := (hD.sum_marked ψ).symm
    _ ≤ _ := Finset.sum_le_sum fun h _ => marked_le_maxMarked ψ D h (by
        have := marked_le_card ψ D h
        rw [card_fibre_eq hψ hcard] at this
        exact_mod_cast this)

omit [DecidableEq H] in
/-- No SDS has a channel of order 2 when the coset search with `(k, λ) = (n, 0)`, sum `s = √n`
and a multiplier `t` of `H` is empty (`λ ≥ 0`). -/
theorem false_of_twistCheck [Indexed H] (hD : IsSDS k lam D) (ψ : G →+ H)
    (hψ : Function.Surjective ψ) {c : ℕ} (hcard : Fintype.card G = c * Fintype.card H)
    (ε : G →+ ZMod 2) {u : G} (hu : ψ u = 0) (hεu : ε u = 1) {n : ℕ}
    (hn : (n : ℤ) = k - lam) (hn0 : 0 < n) (hlam : 0 ≤ lam)
    (hcop : Nat.Coprime (Fintype.card H) n) {t : ℕ} (htH : Nat.Coprime t (Fintype.card H))
    (ht : ∀ p : ℕ, p.Prime → p ∣ n → ∃ f : ℕ, ∀ x : H, t • x = p ^ f • x) {s : ℤ}
    (hs : s * s = n) (h : cosetCheck (Indexed.size H) (Indexed.addIdx H) c n 0 t s = true) :
    False := by
  classical
  set X := twist ε ψ D with hX
  have hd : Demands c n 0 X := twist_demands hD ε ψ hψ hcard hu hεu hn
  have hm : (n : ℤ) ≤ ∑ h, maxMarked c (X h) := twist_le_sum_maxMarked hD ε ψ hψ hcard hn hlam
  have hn0' : (k : ℤ) - lam ≠ 0 := by rw [← hn]; exact_mod_cast hn0.ne'
  have hcop' : IsCoprime (Fintype.card H : ℤ) ((k : ℤ) - lam) := by
    rw [← hn]; exact Nat.isCoprime_iff_coprime.2 hcop
  obtain ⟨b, hb⟩ := hD.exists_translate_fixed_twist ε ψ hu hεu hn0' hcop'
  have hfix := hb t htH fun p hp hpn => ht p hp (by rw [← hn] at hpn; exact_mod_cast hpn)
  let X' : H → ℤ := fun h => X (h + b)
  have hd' : Demands c n 0 X' := hd.translate b
  have hm' : (n : ℤ) ≤ ∑ h, maxMarked c (X' h) := by
    rw [Fintype.sum_equiv (Equiv.addRight b) (fun h => maxMarked c (X' h))
      (fun h => maxMarked c (X h)) fun _ => rfl]
    exact hm
  have hsum : ∑ h, X' h = ∑ h, X h := Fintype.sum_equiv (Equiv.addRight b) _ _ fun _ => rfl
  have hsq : (∑ h, X' h) * (∑ h, X' h) = s * s := by
    rw [hsum, hX, twist_sum_sq_of_isSDS hD ε ψ hu hεu, hs, hn]
  have hta : ∀ x, X' (t • x) = X' x := hfix
  rcases mul_self_eq_mul_self_iff.1 hsq with h1 | h1
  · exact false_of_cosetCheck h hd' hm' hta h1
  · refine false_of_cosetCheck h hd'.neg (by simpa only [maxMarked_neg] using hm')
      (fun x => by simp only [hta]) ?_
    rw [Finset.sum_neg_distrib, h1, neg_neg]

end Channel

/-! ### Rows -/

/-- A row `Grp ms`, `k`, `λ ≥ 0` dies when its channel of order 2 along `quot ms ds` is empty: `ε`
is the form `as`, nontrivial at `us ∈ ker (quot ms ds)`, `CosetRow` holds for `(k, λ) = (n, 0)`
and sum `s = √n`, and the coset search with these parameters is empty. -/
theorem not_hasSDS_of_twistRow {ms ds as us : List ℕ} {c k n t : ℕ} {lam : ℤ} {s : ℤ}
    (hdv : Dvds ds ms) (hF : FormOk 2 as ms) (hu : quot ms ds hdv (Grp.ofList ms us) = 0)
    (hεu : form 2 as ms hF (Grp.ofList ms us) = 1) (hn : (n : ℤ) = k - lam) (hlam : 0 ≤ lam)
    (h : CosetRow ms ds c n 0 t s) (hs : cosetSearch ds c n 0 t s = true)
    (inst : Fintype (Grp ms)) : ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨-, hprod, hn', hcop, htH, hpf, hss⟩ := h
  obtain ⟨hds, hchk⟩ := onGrp_spec hs
  let _ : Fintype (Grp ds) := Grp.fintype ds hds
  have hφ := quot_surjective ms ds hdv
  have hcard : Fintype.card (Grp ms) = c * Fintype.card (Grp ds) := by
    rw [Grp.card_eq, Grp.card_eq, hprod]
  have hnn : ((n : ℤ) - 0).toNat = n := by simp
  rw [hnn] at hcop hpf
  have hn0 : 0 < n := by omega
  refine @false_of_twistCheck (Grp ms) (Grp ds) _ inst _ _ k lam D (Grp.indexed ds hds) hD
    (quot ms ds hdv) hφ c hcard (form 2 as ms hF) _ hu hεu n hn hn0 hlam
    (by rw [Grp.card_eq]; exact hcop) t (by rw [Grp.card_eq]; exact htH) (fun p hp hpn => ?_) s
    (by simpa using hss) hchk
  obtain ⟨f, -, hf⟩ := hpf p (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hn0 hpn)))
    (Nat.mod_eq_zero_of_dvd hpn) (isPrimeTD_of_prime hp)
  exact ⟨f, Grp.nsmul_eq_of_mod ds hf⟩

end SignedDifferenceSets
