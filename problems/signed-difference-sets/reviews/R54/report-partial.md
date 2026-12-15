# Brief 4: exact second engine for the number theory round (ant, 2026-11-15)

Agent: Fable 5.2, 2026-11-16, started 14:19. Everything here is in `scratch/parallel/4-ant/`; nothing else was written.
Verdict and summary: section 0 (written last). Findings are appended as they become final.

## 1. What was built (own code, nothing shared with `eng/`)
- `xeng.py`: all α ∈ ℤ[ζ_M] with αᾱ = n, exactly.
  - Lattices are integer kernels and congruence lattices (exact Euclid steps on Python ints).
  - Enumeration: Fincke–Pohst on the integral LDLᵀ form (leading minors D_j and λ_ij, Cohen Alg. 2.6.7), all bounds by
    integer square roots. Floating point only *chooses* unimodular row operations (LLL); they are applied to the exact
    integer basis, so a wrong float can slow the enumeration, never make it incomplete.
  - Primes above q by exact valuations, not by cofactor congruences: M = q^b·M₁, x = Σ_k c_k π^k with π = 1 − ζ_{q^b},
    c_k ∈ ℤ[ζ_{M₁}]; v_P(x) ≥ a ⟺ v_𝔭(c_k) ≥ ⌈(a − k)/E⌉ for every k < E = φ(q^b), and v_𝔭(c) ≥ m ⟺ c ≡ 0 modulo
    the Hensel lift of the factor of Φ_{M₁} mod q^m. Factors of Φ_{M₁} mod q by the trace map on random elements.
  - Galois action and conjugation on the primes computed from the definition (σ_t f_i(ζ) lies in exactly one prime),
    the stabiliser H of all primes above n by testing every unit t; no "decomposition group = ⟨q⟩" formula.
  - Descent with the whole of H (up to two generators), twisted-invariant lattice = exact integer kernel of
    (σ_t − ε), one per class of twists; the target uses one cyclic subgroup and a twisted trace plus saturation.
  - Prime information is used as a tree: a node is closed when all vectors of trace norm ≤ φ(M)·n of its lattice are
    listed; otherwise it branches on one conjugate pair of primes. At full depth a vector shorter than φ(M)·n would
    contradict AM–GM; the engine counts them (always 0).
- `xrow.py`: decision of a row from those lists: depth-first over the Galois classes of characters, tests at every
  subgroup of the dual, translation fixed at the prime-power basis characters, every leaf re-checked by exact
  autocorrelation.
- Self-tests: `t_basic.py` (22 pairs (M, n): box brute force, and five variants of the engine against each other:
  with/without descent, with/without primes, cap 0: all equal); `t_ideal.py` (valuation conditions against ideals
  computed by definition as Hermite forms of products); `t_row.py` (rows against brute force over {0, ±1}^G).

## 2. The 59 sets (36 new): all valid
`check_sets.py`: exact autocorrelation of the stored digits with my own code, for all 59 sets of `sets.tsv`: support k
and every nonzero difference λ times, 0 failures. Each key equals the key `instances.csv` has for that id, and all 59
rows are `open` there. The 36 ids marked `new` are exactly the 36 the report lists.

## 3. Soundness of the descent step (read `spec4.full_solutions`, lines 583–641; proof; own implementation)
Claim used: if σ_t fixes every prime of ℤ[ζ_M] above n and αᾱ = n, then σ_t(α) = ε·α with ε a root of unity.
- Proof. (α)(ᾱ) = (n), so (α) is a product of primes above n and σ_t(α) generates the same ideal: u = σ_t(α)/α is a
  unit. The Galois group is abelian, so every conjugate τ satisfies |τ(u)|² = τσ_t(αᾱ)/τ(αᾱ) = n/n = 1. An algebraic
  integer with all conjugates of modulus 1 is a root of unity (Kronecker). ∎ No multiplier theorem enters.
- The group. The target takes T' = {t : t mod M_q ∈ ⟨q⟩ mod M_q for every prime q | n} (M_q the q-free part of M; all
  t when M_q = 1) and inside it one element t of largest order r. T' is the intersection of the decomposition groups
  (for q | M it contains the inertia group, which is right: the primes above q are totally ramified over ℚ(ζ_{M_q})).
  Using a subgroup of T' is sound (less reduction). My engine does not use the formula: it tests every unit t on every
  prime (σ_t f_i(ζ) lies in exactly one prime) and uses the whole group with up to two generators.
- The twists. σ_t(α) = ζ_μ^j α (μ = M or 2M) forces j·(1 + t + … + t^(r−1)) ≡ 0 (mod μ) (apply σ_t r times); replacing
  α by ζ_μ^a α changes j by a(t − 1). The target lists the j with the first property, takes one per class of the
  second, enumerates the lattice {β : σ_t β = ζ^j β} and at the end multiplies every solution by all μ roots of
  unity. That covers every solution: α has some j, its class has a representative j₀ = j + a(t − 1), and ζ_μ^a·α
  lies in the lattice of j₀. The action on ζ_2M for odd M (t replaced by t + M when t is even) is right:
  ζ_2M = −ζ_M^((M+1)/2).
- The lattice. It is taken as the image of the twisted trace Σ_i ζ^(−j·g_i) σ^i, saturated at the primes dividing r.
  Since the twisted trace is r times the identity on the eigen-lattice, the image has index dividing a power of r
  in it, so saturation at the primes of r gives exactly the eigen-lattice; the code then asserts σ_t b = ζ^j b on
  the basis. My engine takes the integer kernel of (σ_t − ε) directly. Both give the same lists (section 4).
- Galois orbits of ideals inside `norm_solutions` (one ideal per orbit of the stabiliser of the lattice, solutions
  moved by σ_s): the stabiliser is confirmed exactly (`(X @ Bo == img).all()`), the permutation of the primes comes
  from the roots ρ^c of the factors, and whether σ_s or σ_s⁻¹ is the right direction does not matter: the group is
  abelian, a transversal of the stabiliser of an ideal stays a transversal after inversion. Sound.
- What remains unproved in code and is only tested: floating point (`latmin3.rs`: LLL with f64 Gram–Schmidt from the
  exact Gram, Fincke–Pohst on an f64 Cholesky form with slack 1e-9 relative + 1e-6). If the f64 Cholesky pivot of a
  badly reduced basis came out ≤ 0, `rad` would be NaN and the level would silently take only x_i = 0. That is the
  one place where a list could lose a vector without a message; sections 4 and 5 test it on the real lattices.

Verdict on the descent: sound as a theorem and as implemented. For Lean it is the statement above plus "the twisted
eigen-lattices, one per class of j, times the roots of unity, contain every solution".

## 4. Soundness of A3's subgroup tests (read `spec6.spectral_all`, `sdfs.rs`, `spec4.spectral_setup`; proof; control)
For a subgroup H of the dual, with H^⊥ = {g : χ(g) = 1 for all χ ∈ H} of order f = v/|H|:
Σ_{χ∈H} χ(D)·χ̄(g) = |H|·c_g, where c_g = sum of D over the coset g·H^⊥. For D with entries in {0, ±1} and support k,
with z_g the number of nonzero entries in the coset: c_g ∈ ℤ, |c_g| ≤ f, z_g ≥ |c_g|, z_g ≡ c_g (mod 2), z_g ≤ f and
Σ z_g = k. Hence the three tests of `ok_sums` (and of `stage_ok`): divisibility by |H|; |c_g| ≤ f; Σ|c_g| ≤ k with
k − Σ|c_g| even and k − Σ|c_g| ≤ Σ 2⌊(f − |c_g|)/2⌋. All three are necessary, none assumes anything else.
- The hash join on residues mod w at a cyclic subgroup is the divisibility test, nothing more.
- A subgroup is skipped as "cyclic" exactly when it contains a class of order |H|; those are tested at that class
  (all classes inside ⟨χ⟩ come earlier in the order: asserted).
- Leaf: every class chosen, D = total/v must be integral with entries in {0, ±1} and support k; then `exact_ok` and the
  separate `check_set.check`. So a `none` is exactly "no assignment of list elements passes", and it is complete if
  the lists are.
- Translation normal form: only at the characters e_i·(a_i/p^a) (one per cyclic factor and prime). By the Chinese
  remainder theorem the map g ↦ (χ(g))_χ over these characters is a bijection of G onto Π μ_{p^a}, so one translate
  of D has all of these values least in their ζ_w-orbit at once. Sign: s ≥ 0. Sound. If the class representative is
  not literally that character the filter is skipped, which is also sound.
- Time: a search that hits its cap returns `cut` and the row stays undecided (checked in `sdfs.rs` and `spec6.py`).
- Control in my own implementation (`t_row.py`): the search with all subgroup tests, the search with integrality only
  (everything else at the leaf) and brute force over all of {0, ±1}^G give the same counts (section 6).

## 5. A4: the 14 empty lists and its 44 rows: all confirmed (`a4_rows.py`, lines `a4list` and `row` in `checked.tsv`)
| (M, n) | descent + primes | descent, no prime theory | no descent, primes | note |
|---|---|---|---|---|
| (23, 46), (23, 69) | empty (rank 2) | empty (rank 2) | empty (rank 22) | M divides n |
| (23, 127), (23, 151), (23, 163), (23, 193), (23, 331) | empty (rank 2) | empty (rank 2) | empty (rank 22) | x² + 23y² = 4n has no integer solution (brute force over x, y) |
| (31, 157), (31, 163) | empty (rank 6) | empty (rank 6, ~10⁶ nodes) | empty (rank 30) | |
| (31, 217) | empty (rank 2) | empty (rank 2) | empty (rank 30) | M divides n |
| (71, 142) | empty (rank 2) | empty (rank 2) | not finished in 45 s (rank 70) | M divides n |
| (73, 251), (89, 271), (89, 331) | empty (rank 8) | not finished in 60 s | not finished in 45 s | rests on descent + primes only |

- "Descent, no prime theory" lists every vector of trace norm ≤ φ(M)·n of the twisted-invariant lattices and keeps those
  with αᾱ = n: no ideal enters. "No descent" works in the full ring with the prime tree. For M = 23 and 31 (10 of
  the 14 lists) each of the two theories alone gives the empty list, so those 10 are confirmed twice over.
- For the three lists at M = 73 and 89 only one route finished (descent and primes together, rank 8, about 11,000 exact
  enumeration nodes each), which is the same mathematics as the target's, in independent code.
- The hand proof in the report for M = 23, gcd(23, n) = 1 is right: the stabiliser of the primes above n is the group
  of squares mod 23 (n is a nontrivial square mod 23 in all five cases), the only twist class is the trivial one, so
  α = ±ζ^a·β with β in the ring of integers of ℚ(√−23), and ββ̄ = n reads x² + 23y² = 4n. No solution for
  n = 127, 151, 163, 193, 331 (checked by brute force; also for 4·46 and 4·69).
- Rows: each of the 44 rows with A4 in its idea column has a character order M | exp(G) with (M, n) among the 14
  (37 A4-only rows, 7 where A4 is one of several ideas): 44 of 44 confirmed.

## 6. What my own engines were checked against
| Control | Result |
|---|---|
| `t_basic.py`: `xeng.full_list` against brute force over a coefficient box, 22 pairs (M, n), M ≤ 24 | all equal |
| same 22 pairs, five variants of the engine against each other (descent + primes; no primes; no descent; neither; node cap 0) | all equal |
| `t_ideal.py`: my valuation conditions against ideals by definition: P_i = (q, 1 − ζ_{q^b}, f_i(ζ)) has index q^f; Π P_i^E = (q); {x : v_P(x) ≥ a} = P^a as lattices for a up to 7; σ_t(P_i) = P_{perm(i)} for t = −1 and two more units. 33 pairs (M, q), M from 7 to 65, 26 of them with M > 24 (all of those with q | M) | all true |
| `t_stab.py`: the group fixing every prime above n, computed from the action on the primes, against the formula "t mod M_q ∈ ⟨q⟩"; conjugation pairing against "−1 ∈ ⟨q⟩ mod M_q"; number of primes against φ(M_q)/ord(q). 982 lists of the universe with φ(M) ≤ 130, 573 of them with M > 24 | 0 disagreements |
| `t_row.py`: `xrow.decide` against brute force over all of {0, ±1}^G: counts of D with ΣD = s ≥ 0, every admissible (k, λ) with n ≥ 1. Python search: 17 groups up to order 16 (ℤ₄…ℤ₁₆, [2,4], [2,2,2], [3,3], [2,6]), 164 parameter sets, 1,749 sets. Rust search: ℤ₁₆, [2,8], [4,4], [2,2,4], [2,2,2,2] (70 parameter sets, 5,920 sets) and six smaller groups (56 parameter sets) | 0 differences |
| same runs, search with integrality only (no bound, no support test before the leaf) | same counts: the subgroup tests remove no solution |
| same runs, translation normal form on | existence agrees in every parameter set |
| AM–GM check inside `xeng`: vectors shorter than φ(M)·n in a full ideal lattice (would mean a wrong lattice) | 0 in every run |

Two things the controls do not cover: my own engine above rank 8 without primes (too many vectors), and the lists at
M = 73, 89 of section 5 by a second route.
