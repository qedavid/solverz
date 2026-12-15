module

public import SignedDifferenceSets.FibreRules
public import SignedDifferenceSets.MaRows.Polys

/-!
# F3's rules on the table's groups: classes as data

A row names its group `Grp ms`, `V = Grp (v :: vs)` with `ρ = linMap ms (v :: vs) vA`, and its
classes as data (`ClsData`: `r`, the forms `A` of `Grp ms → ZMod (r p) × V`, preimages `P` of
the unit vectors). `ClsData.Ok` checks a datum by `decide`: the forms are maps, onto, `r > 0`, the
`V`-forms are `ρ`'s and `(p, r)` has its cyclotomic facts (`maPairs`). The row's bracket identity
is a `decide +kernel` over the group. `not_hasSDS_of_blocking` (rule B) and
`not_hasSDS_of_mass` (rule M1) turn these checks and the row's arithmetic (the rigid fibre sums
`t = b + ε q [c₀]`, `|V| b + ε q = s`, `s² = k + λ (v − 1)`) into `¬ HasSDS`.
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets

namespace FibreBlock

open MaRows

/-- A class as data. -/
structure ClsData where
  /-- `d / p`. -/
  r : ℕ
  /-- The forms: the cyclic coordinate's, then `V`'s. -/
  A : List (List ℕ)
  /-- Preimages of the unit vectors. -/
  P : List (List ℕ)

/-- What a row checks per class. -/
def ClsData.Ok (ms : List ℕ) (v : ℕ) (vs : List ℕ) (vA : List (List ℕ)) (p : ℕ)
    (c : ClsData) : Prop :=
  MapOk ms (c.r * p :: v :: vs) c.A ∧ SurjCert ms (c.r * p :: v :: vs) c.A c.P ∧ 0 < c.r ∧
    c.A.tail = vA ∧ (p, c.r) ∈ maPairs

instance (ms : List ℕ) (v : ℕ) (vs : List ℕ) (vA : List (List ℕ)) (p : ℕ) (c : ClsData) :
    Decidable (c.Ok ms v vs vA p) := by
  unfold ClsData.Ok; infer_instance

/-- The class of a checked datum. -/
def ClsData.toCls {ms : List ℕ} {v : ℕ} {vs : List ℕ} {vA : List (List ℕ)} {p : ℕ}
    (c : ClsData) (h : c.Ok ms v vs vA p) : Cls (Grp ms) (Grp (v :: vs)) p :=
  ⟨c.r, linMap ms (c.r * p :: v :: vs) c.A h.1⟩

theorem linMap_snd {ms vs : List ℕ} {d v : ℕ} {A vA : List (List ℕ)}
    (h : MapOk ms (d :: v :: vs) A) (h' : MapOk ms (v :: vs) vA) (hA : A.tail = vA)
    (y : Grp ms) : (linMap ms (d :: v :: vs) A h y).2 = linMap ms (v :: vs) vA h' y := by
  subst hA
  rfl

variable {ms : List ℕ} {v : ℕ} {vs : List ℕ} [Fintype (Grp ms)] [Fintype (Grp (v :: vs))]

/-- The rigid fibre sums along `ρ` for `q = p^a`, `p` self-conjugate on `V`. -/
theorem rigid_fibres_data {k : ℕ} {lam : ℤ} {p a i : ℕ} [hp : Fact p.Prime] {D : Grp ms → SignType}
    (hD : IsSDS k lam D) {vA Pρ : List (List ℕ)} (hρ : MapOk ms (v :: vs) vA)
    (hρs : SurjCert ms (v :: vs) vA Pρ) (hn : (k : ℤ) - lam = (p : ℤ) ^ (2 * a)) (hi : 0 < i)
    (hc : ∀ x : Grp (v :: vs), p ^ i • x = -x)
    (hcop : IsCoprime (Fintype.card (Grp (v :: vs)) : ℤ) ((p ^ a : ℕ) : ℤ))
    (hV : 2 ≤ Fintype.card (Grp (v :: vs))) :
    ∃ b : ℤ, ∃ c₀ : Grp (v :: vs), ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (∀ c, contract (linMap ms (v :: vs) vA hρ) D c = b + if c = c₀ then ε * (p ^ a : ℕ) else 0)
      ∧ (Fintype.card (Grp (v :: vs)) : ℤ) * b + ε * (p ^ a : ℕ) = ∑ x, (D x : ℤ) := by
  refine IsSDS.rigid_fibres hD (q := p ^ a) (linMap_surjective hρ hρs)
    (by push_cast; rw [hn]; ring)
    (pow_ne_zero _ hp.out.ne_zero) (fun q hq hqp => ⟨i, hi, ?_⟩) hcop hV
  have h1 : q ∣ p ^ a := by exact_mod_cast hqp
  rw [(Nat.prime_dvd_prime_iff_eq hq hp.out).1 (hq.dvd_of_dvd_pow h1)]
  exact hc

/-- Rule B on a row given as data. -/
theorem not_hasSDS_of_blocking {k : ℕ} {lam : ℤ} {p a i J : ℕ} [hp : Fact p.Prime]
    (data : Fin J → ClsData) (vA Pρ : List (List ℕ)) (hρ : MapOk ms (v :: vs) vA)
    (hρs : SurjCert ms (v :: vs) vA Pρ) (hok : ∀ j, (data j).Ok ms v vs vA p)
    (hr1 : ∀ j, (data j).r = 1 ∨ p ∣ (data j).r)
    (hn : (k : ℤ) - lam = (p : ℤ) ^ (2 * a)) (hi : 0 < i)
    (hc : ∀ x : Grp (v :: vs), p ^ i • x = -x)
    (hId : ∀ y, linMap ms (v :: vs) vA hρ y = 0 →
      (p : ℤ) ^ (a + 1) ∣ bracket (fun j => (data j).toCls (hok j)) y)
    (hcount : (univ.filter fun j => (data j).r = 1).card < Fintype.card (Grp (v :: vs)))
    (hcop : IsCoprime (Fintype.card (Grp (v :: vs)) : ℤ) ((p ^ a : ℕ) : ℤ))
    (hV : 2 ≤ Fintype.card (Grp (v :: vs)))
    (harith : ∀ s b ε : ℤ, s ^ 2 = k + lam * ((Fintype.card (Grp ms) : ℤ) - 1) →
      (ε = 1 ∨ ε = -1) → (Fintype.card (Grp (v :: vs)) : ℤ) * b + ε * (p ^ a : ℕ) = s →
      ¬ (p : ℤ) ^ (a + 1) ∣ b ∧ ¬ (p : ℤ) ^ (a + 1) ∣ b + ε * (p ^ a : ℕ)) :
    ¬ HasSDS (Grp ms) k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨b, c₀, ε, hε, ht, hs⟩ := rigid_fibres_data hD hρ hρs hn hi hc hcop hV
  obtain ⟨h1, h2⟩ := harith _ b ε hD.sum_sq hε hs
  refine false_of_blocking hD hn hi hc (fun j => (data j).toCls (hok j)) (fun j => (hok j).2.2.1)
    hr1 (fun j => cycloFacts_of_mem_maPairs (hok j).2.2.2.2)
    (fun j => linMap_surjective _ (hok j).2.1) (linMap ms (v :: vs) vA hρ)
    (fun j y => linMap_snd (hok j).1 hρ (hok j).2.2.2.1 y) (linMap_surjective hρ hρs) hId
    hcount
    fun c => ?_
  rw [ht c]
  split_ifs
  · exact h2
  · simpa using h1

/-- Rule M1 on a row given as data (`p = 2`, `q = 2^a`, `a ≥ 2`): `harith` puts the special
fibre at `b + ε q + q = |ker ρ|` and `μ = v − 2 s + λ < q` when `s ≥ 0`. -/
theorem not_hasSDS_of_mass {k : ℕ} {lam : ℤ} {a i J : ℕ} (data : Fin J → ClsData)
    (vA Pρ : List (List ℕ)) (hρ : MapOk ms (v :: vs) vA) (hρs : SurjCert ms (v :: vs) vA Pρ)
    (hok : ∀ j, (data j).Ok ms v vs vA 2) (hn : (k : ℤ) - lam = 2 ^ (2 * a)) (ha : 2 ≤ a)
    (hi : 0 < i) (hc : ∀ x : Grp (v :: vs), 2 ^ i • x = -x) {N : ℤ} (hN : N ≠ 0)
    (hId : ∀ y, linMap ms (v :: vs) vA hρ y = 0 →
      bracket (fun j => (data j).toCls (hok j)) y = N * if y = 0 then 1 else 0)
    (hcop : IsCoprime (Fintype.card (Grp (v :: vs)) : ℤ) ((2 ^ a : ℕ) : ℤ))
    (hV : 2 ≤ Fintype.card (Grp (v :: vs))) {c : ℕ}
    (hcard : Fintype.card (Grp ms) = c * Fintype.card (Grp (v :: vs)))
    (harith : ∀ s b ε : ℤ, s ^ 2 = k + lam * ((Fintype.card (Grp ms) : ℤ) - 1) →
      (ε = 1 ∨ ε = -1) → (Fintype.card (Grp (v :: vs)) : ℤ) * b + ε * (2 ^ a : ℕ) = s →
      0 ≤ s → b + ε * (2 ^ a : ℕ) + (2 ^ a : ℕ) = c ∧
        (Fintype.card (Grp ms) : ℤ) - 2 * s + lam < 2 ^ a) :
    ¬ HasSDS (Grp ms) k lam := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hρs' := linMap_surjective hρ hρs
  have key : ∀ D : Grp ms → SignType, IsSDS k lam D → 0 ≤ ∑ x, (D x : ℤ) → False := by
    intro D hD hs0
    obtain ⟨b, c₀, ε, hε, ht, hs⟩ := rigid_fibres_data (p := 2) hD hρ hρs hn hi hc hcop hV
    obtain ⟨h1, h2⟩ := harith _ b ε hD.sum_sq hε hs hs0
    refine false_of_mass hD hn ha hi hc (fun j => (data j).toCls (hok j))
      (fun j => (hok j).2.2.1) (fun j => cycloFacts_of_mem_maPairs (hok j).2.2.2.2)
      (fun j => linMap_surjective _ (hok j).2.1) (linMap ms (v :: vs) vA hρ)
      (fun j y => linMap_snd (hok j).1 hρ (hok j).2.2.2.1 y) hN hId c₀ ?_ h2
    rw [card_fibre_eq hρs' hcard, ht c₀, ite_eq_left rfl, ← h1]
    push_cast
    ring
  rintro ⟨D, hD⟩
  rcases le_or_gt 0 (∑ x, (D x : ℤ)) with h | h
  · exact key D hD h
  · refine key _ hD.neg ?_
    simp only [SignType.coe_neg, sum_neg_distrib]
    linarith

end FibreBlock

end SignedDifferenceSets
