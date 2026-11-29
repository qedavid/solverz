import SignedDifferenceSets.CosetOwnership
import SignedDifferenceSets.General.Ma

open SignedDifferenceSets CosetOwnership

/-- prop:ownership, first alternative, without `CycloFacts p 1`. -/
theorem own_pigeon_printed {p : ℕ} [hp : Fact p.Prime] {W : Type} [AddCommGroup W] [Fintype W]
    [DecidableEq W] {k i n' : ℕ} {lam : ℤ} (hn : (k : ℤ) - lam = p ^ 2 * n')
    (hn' : 0 < n') (hi : 0 < i) (hc : ∀ x : W, p ^ i • x = -x)
    (hsc : SupportCert p n' W) (hloc : LocalOk p n' (BothSigns p))
    (hW : Fintype.card W < p + 1) : ¬ HasSDS ((ZMod p × ZMod p) × W) k lam :=
  not_hasSDS_pigeon hn hn' hi hc (General.cycloFacts_pow hp.out 0) hsc hloc hW

/-- prop:ownership, second alternative, without `CycloFacts p 1`. -/
theorem own_notdvd_printed {p : ℕ} [hp : Fact p.Prime] {W : Type} [AddCommGroup W] [Fintype W]
    [DecidableEq W] {k i n' : ℕ} {lam : ℤ} (hn : (k : ℤ) - lam = p ^ 2 * n')
    (hi : 0 < i) (hc : ∀ x : W, p ^ i • x = -x)
    (hsc : SupportCert p n' W) (hloc : LocalOk p n' (AllSigns p)) (hk : ¬ p ^ 2 ∣ k) :
    ¬ HasSDS ((ZMod p × ZMod p) × W) k lam :=
  not_hasSDS_of_not_dvd hn hi hc (General.cycloFacts_pow hp.out 0) hsc hloc hk

#print axioms own_pigeon_printed
#print axioms own_notdvd_printed
