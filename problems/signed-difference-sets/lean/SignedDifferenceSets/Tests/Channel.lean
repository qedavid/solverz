module

public import SignedDifferenceSets.Channel

/-!
# Tests of the order-2 channel (Tan 2018, Thm 3.4 for `u = 2`)

The theorem's conclusion on a known SDS (O61, N236 (42, 18, 2) in `C₄₂`): its channel along
`C₄₂ → C₂₁` has a translate fixed by `x ↦ 2x`, and the coset search with `(k, λ) = (16, 0)` finds
it (an `exists` control). A row killed through `not_hasSDS_of_twistRow`, and broken certificates
refused.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.Channel

open KleinTomography

/-- O61: the SDS (42, 18, 2) in `C₄₂` (`objects/O61.txt`). -/
def o61 (x : ZMod 42) : SignType :=
  if x.val ∈ [0, 9, 15, 39] then 1
  else if x.val ∈ [3, 6, 7, 12, 14, 18, 21, 24, 27, 28, 30, 33, 35, 36] then -1 else 0

theorem o61_isSDS : IsSDS 18 2 o61 := by
  unfold IsSDS
  decide +kernel

/-- `C₄₂ → C₂₁`. -/
def ψ : ZMod 42 →+ ZMod 21 := (ZMod.castHom (by norm_num : 21 ∣ 42) (ZMod 21)).toAddMonoidHom

/-- The character of order 2 of `C₄₂`. -/
def ε : ZMod 42 →+ ZMod 2 := (ZMod.castHom (by norm_num : 2 ∣ 42) (ZMod 2)).toAddMonoidHom

/-- `n = 16`, `M = ⟨2⟩` on `C₂₁`: the channel has a translate fixed by `x ↦ 2x`, as
`IsSDS.exists_translate_fixed_twist` says. -/
example : ∃ b : ZMod 21, ∀ h : ZMod 21, twist ε ψ o61 (2 • h + b) = twist ε ψ o61 (h + b) := by
  decide +kernel

/-- The same from the theorem. -/
example : ∃ b : ZMod 21, ∀ h : ZMod 21, twist ε ψ o61 (2 • h + b) = twist ε ψ o61 (h + b) := by
  have hD : IsSDS 18 2 o61 := o61_isSDS
  obtain ⟨b, hb⟩ := hD.exists_translate_fixed_twist ε ψ (u := 21) (by decide) (by decide)
    (by norm_num) (by rw [ZMod.card, Int.isCoprime_iff_gcd_eq_one]; decide)
  refine ⟨b, hb 2 (by rw [ZMod.card]; decide) fun p hp hpn => ⟨1, fun x => ?_⟩⟩
  have h16 : p ∣ 2 ^ 4 := by
    have : (p : ℤ) ∣ 16 := by norm_num at hpn; exact hpn
    exact_mod_cast this
  obtain rfl : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h16)
  rw [pow_one]

/-- `exists` control: the coset search with `(k, λ) = (n, 0) = (16, 0)`, `c = 2`, sum `4` on `C₂₁`
finds O61's channel. -/
example : cosetSearch [21] 2 16 0 2 4 = false := by decide +kernel

/-- N2532, (110, 94, 30) in `C₁₁₀`, `n = 64`: no channel of order 2 on `C₅₅`. -/
example : ¬ HasSDS (ZMod 110) 94 30 :=
  not_hasSDS_of_twistRow (ms := [110]) (ds := [55]) (as := [1]) (us := [55]) (c := 2) (n := 64)
    (t := 2) (s := 8) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) _

/-! ### Broken certificates are refused -/

-- The sum must square to `n`.
example : ¬ CosetRow [110] [55] 2 64 0 2 7 := by decide +kernel

-- `x ↦ 3x` on `C₅₅` is not a power of `2`.
example : ¬ CosetRow [110] [55] 2 64 0 3 8 := by decide +kernel

-- `ε` must be nontrivial at the kernel element: `110 ↦ 0`.
example : form 2 [1] [110] (by decide) (Grp.ofList [110] [110]) = 0 := by decide +kernel

-- The element must lie in the kernel of `C₁₁₀ → C₅₅`.
example : quot [110] [55] (by decide) (Grp.ofList [110] [1]) ≠ 0 := by decide +kernel

end SignedDifferenceSets.Tests.Channel
