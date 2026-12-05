module

public import SignedDifferenceSets.MaComb

/-!
# CW(195, 100) does not exist (C31)

A circulant weighing matrix CW(n, k) is an SDS (n, k, 0) in `ZMod n`: its first row, with exactly
k nonzero entries and zero periodic autocorrelation off the peak. C29 (`MaCombCert.not_hasSDS`)
rules out CW(195, 100), open in Arasu–Gordon–Zhang's Table 10, with row N9200's certificate:
contract to `ZMod 5 × ZMod 13` (c = 3); Ma's lemma at p = 5 (5² ≡ −1 mod 13) and q = 2
(2⁶ ≡ −1 mod 65) give 2c = 6 < 5 · 2.
-/

@[expose] public section

namespace SignedDifferenceSets

/-- No SDS (195, 100, 0) in `ZMod 195`, i.e. no CW(195, 100). -/
theorem cw195_100_not_hasSDS : ¬ HasSDS (ZMod 195) 100 0 :=
  MaCombCert.not_hasSDS (w := ⟨0, [195], 100, 0⟩)
    (c := ⟨5, 1, 2, 2, 1, [13], [[1], [1]], [[26], [40]], [(2, 6, 1)]⟩) (by decide +kernel) _

/-- The same, unfolded: no first row in {−1, 0, 1} with 100 nonzero entries and zero periodic
autocorrelation at every shift g ≠ 0. -/
theorem not_exists_cw195_100 : ¬ ∃ w : ZMod 195 → SignType,
    (Finset.univ.filter fun x => w x ≠ 0).card = 100 ∧
      ∀ g : ZMod 195, g ≠ 0 → ∑ x, ((w x : ℤ) * (w (x + g) : ℤ)) = 0 :=
  cw195_100_not_hasSDS

end SignedDifferenceSets
