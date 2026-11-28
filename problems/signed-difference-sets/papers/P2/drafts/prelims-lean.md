# Section 2 (preliminaries): printed statement vs Lean (2026-11-28)

Every numbered statement of `sections/preliminaries.tex` against the Lean it cites. Names resolved with
`scratch/p2-work/appendix-fix/idx.py --rebuild`: each exists exactly once and is imported by the root
`lean/SignedDifferenceSets.lean`, except `General.no_autocorr_inertia` (General/Inertia.lean, built clean and
axiom-checked, **not yet imported by the root**). Short names as in the appendix (namespace `SignedDifferenceSets`;
`IsSDS.hasSDS_divided` is `DividedDescent.IsSDS.hasSDS_divided`, unique as a suffix like the other short names).

Verdicts: **matches** (up to harmless extra hypotheses such as n > 0 or a routine rewriting of a hypothesis, said in
the difference column), **Lean stronger**, **printed stronger** (mismatch), **no Lean**.

| Label | Printed statement (short) | Lean name(s) | Verdict | Difference | Proposed wording |
|---|---|---|---|---|---|
| lem:square | s² = k + λ(v−1) | `IsSDS.sum_sq` | matches | — | — |
| lem:translate | translates and −D are SDS | `IsSDS.translate`, `IsSDS.neg` | matches | — | — |
| lem:contraction | π onto H, fibres c: \|a\| ≤ c, Σa = s, Σa² = k+λ(c−1), autocorr λc, Σ\|a\| ≤ k, same parity | `abs_contract_le`, `card_fibre_eq`, `sum_fibre`, `IsSDS.contract_sq`, `IsSDS.contract_autocorr`, `IsSDS.sum_abs_contract_le`, `IsSDS.sum_abs_contract_parity` | matches | Lean states the bounds with the fibre's card for any hom; `card_fibre_eq` gives c for a surjection; Σa = s is `sum_fibre` with f = D | — |
| thm:turyn | p^{2j} ∣ n, H ≠ 0, p ∤ \|H\| self-conjugate mod exp H ⇒ a(h) ≡ a(h′) mod p^j | `IsSDS.contract_congr_pow` | matches | self-conjugacy as `∃ i > 0, p^i h = −h` (equivalent for p ∤ \|H\|, H ≠ 0) | — |
| thm:ma | H = Z_{p^j} × K, p^{2b} ∣ n, (C) ⇒ a(h+u) ≡ a(h) mod p^b; p^b ≤ 2c if n ≠ 0; p ∣ λc if b ≥ 1, H ≠ Z_p | `Ma.dvd_contract_sub`, `maRule` (`MaRule`), `IsSDS.dvd_lam_mul_of_ma` | matches (Lean stronger in r) | Lean: Z_{rp} × K for any r > 0 with `CycloFacts p r`; r = p^{j−1} gives Z_{p^j} and `CycloFacts p p^{j−1}` = (C) verbatim. Lean's u is r = p^{j−1}; another generator m·r (p ∤ m) follows by iterating | optional: "Let $u = p^{j-1}$, which generates the subgroup $P$ of order $p$ of $\mathbb{Z}_{p^j}$". Optional (needs root import): `General.cyclo_cert` proves (C) for all p, j, so (C) could leave the statement and "Lean proves it for each pair $(p,j)$ it uses, by a polynomial identity in $\mathbb{Z}[x]$" → "Lean proves it for all $p$ and $j$" |
| thm:modq | q prime ∣ n, 𝔽 field of char q, Σψ = 0 ⇒ ψ(D)ψ(D^{(−1)}) = 0 | `IsSDS.charSum_mul_charSum_neg` | Lean stronger | Lean: any q with `CharP K q`, q ∣ n (q need not be prime) | — |
| thm:selfconjvalue | n = m², ψ: Q → Z_d onto, primes of m self-conjugate mod d ⇒ one ε, i with χ(a) = εmζ^i for all primitive ζ | `ImageSearch.exists_tv_eq` | matches (equivalent form) | Lean's conclusion is the class-vector identity Σ_q a(q) c_d(ψ(x−q)) = εm c_d(ψx − i) for all x (c_d the Ramanujan sum), equivalent to the printed one by independence of the characters ζ^ψ (checked by hand), as the text after the theorem says. ψ is given as a table on an `Indexed Q` (`HomOK`), surjectivity by a point with ψ = 1; every finite Q and ψ can be so encoded. Self-conjugacy as `DecompTD (m·m) d (d−1)` | — |
| thm:descent | m = q^j, q ∤ \|H\| self-conjugate, n = m²n₁, m ∣ s − \|H\|b, box condition ⇒ SDS (\|H\|, n₁+λ′, λ′), where m²λ′ = λc + \|H\|b² − 2bs | `IsSDS.hasSDS_divided` | **printed stronger** | Lean takes λ′ ∈ ℤ with m²λ′ = λc+\|H\|b²−2bs and k′ ∈ ℕ with k′ = n₁+λ′ as hypotheses. The printed "where m²λ′ = …" asserts that m² divides λc+\|H\|b²−2bs, and the parameters assert n₁+λ′ ≥ 0; Lean proves neither (a reader could use either as a necessary condition) | "Let $b$ be an integer with $m\mid s-\|H\|b$ such that every integer $y$ with $\|y\|\le c$ and $y\equiv b\pmod m$ has $\|y-b\|\le m$, and let $\lambda'$ and $k'\ge0$ be integers with $m^2\lambda' = \lambda c+\|H\|b^2-2bs$ and $k' = n_1+\lambda'$. Then there is a signed difference set on $H$ with parameters $(\|H\|,k',\lambda')$." |
| thm:mcfarland | n ≠ 0, gcd(v,n) = 1 ⇒ one translate fixed by every t prime to v with t ≡ p^{f_p} mod exp G | `IsSDS.exists_translate_fixed'` | matches | — (rem:mcfarland's integer form with the common translate is also in Lean: `exists_translate_fixed_of_autocorr'`, MultiplierWitt.lean) | — |
| thm:exempt | contraction to H, n ≠ 0, gcd(\|H\|,n) = 1 ⇒ one translate fixed by t, each prime of n a power of t or self-conjugate with even exponent | `IsSDS.exists_translate_fixed_contract_selfConj` | matches | "even power" is `SelfConjEven`: p^{2j} ∥ n | — |
| thm:partial | a: H → ℤ, autocorr n[g=0]+μ, n ≠ 0, gcd(\|H\|,n) = 1, \|a\| ≤ c, Σa = s, n = n₁n₂, n₁ > 0, t ≡ p^f for p ∣ n₁, (1), (2) ⇒ a(x) = a(tx−g) | `MF.exists_multiplier_of_partial` | matches | (2) is `PointMass H n₂ L` verbatim | — |
| thm:fbound | contraction to Z_u, chain u = d₀ → … → d_r = F ⇒ ϕ(u)n ≤ uFc² | `IsSDS.totient_mul_le_of_chain` (one step: `IsSDS.totient_mul_le_of_descent`) | matches | Lean adds n > 0 and u > 1 (harmless: n ≥ 0 for an SDS, n = 0 or u = 1 trivial); Lean's step does not need p_i prime | optional: add "$n>0$" |
| thm:kronecker | contraction to Z_p, p odd, t ≠ 1 of odd order, primes of n = p or powers of t ⇒ fixed translate | `IsSDS.exists_translate_fixed_of_prime` | matches | Lean adds n > 0 (n = 0 makes a constant) | optional: add "$n>0$" |
| thm:leungschmidt (1) | e ≠ p odd primes, t ≡ 1 mod e a primitive root mod p ⇒ no f: Z_{pe} → ℤ with autocorr p[g=0]+μ | `General.no_autocorr_inertia` (**needs root import**); imported: `InertiaDescent.false_of_inertia` | Lean stronger (General); printed stronger than the imported lemma | `General.no_autocorr_inertia` needs no t. `false_of_inertia` needs, besides t, `t^{p−1} ≡ 1 (mod pe)` and w with (t−1)w ≡ 1 (mod p): both follow from the printed hypotheses, but the text after the theorem mentions only w | with the General citation: (1) "Let $e\neq p$ be an odd prime. Then no $f\colon\mathbb{Z}_{pe}\to\mathbb{Z}$ has autocorrelation $p[g=0]+\mu$." and "A $t$ as in~(1) exists by the Chinese remainder theorem; Lean takes it, and an inverse of $t-1$ modulo $p$, as hypotheses." → "Lean builds the element $t\equiv1\pmod e$ that is a primitive root modulo $p$ (Chinese remainder theorem) and an inverse of $t-1$ modulo $p$." Without the root import: "Lean takes it, with $t^{p-1}\equiv1\pmod{pe}$ and an inverse of $t-1$ modulo $p$, as hypotheses" (then (1) stays printed stronger by these two derivable hypotheses) |
| thm:leungschmidt (2) | p² ∣ u, f ∈ {0,±1}, t ≡ 1 mod u/p, t ≢ 1 mod u, χ_{zt}(f) = ζ^{zy}χ_z(f) for p ∤ z ⇒ p(p−1)n ≤ (u/p)(p²−1) | `Confinement.mul_le_of_confined` | matches | Lean's hypotheses on T = t−1 (T² = pT = T·u/p = 0, T b₀ = u/p, T x generates P for p ∤ x, \|P\| = p, \|pZ_u\| = u/p, t a unit) all follow from t ≡ 1 mod u/p, t ≢ 1 mod u, p² ∣ u (t − 1 = j·u/p with p ∤ j; checked by hand) | — |
| thm:ils | π: G → Q, D ∈ {0,±1}, f_i: Q → Z_p with each z in all kernels or exactly α ⇒ Σ y_i(q) = αs + (N−α)Z(q) | `TomographyFlat.sum_contract_flat` (r = 2 on Z_p²: `Tomography.sum_contract_lines`) | matches | Lean adds α ≤ N (automatic unless all f_i vanish, where the identity is trivial) | — |
| thm:tan | contraction to Z_u, u = p^{b+1}w, n > 0, gcd(n,w) = 1, T in the decomposition groups ⇒ a(Tx) = εa(x−x₀) + C(x), C of period u/p; u = pr, r ∤ n, T ≡ 1 mod p ⇒ ε = 1, rx₀ = 0 | `IsSDS.exists_channel_twist`, `IsSDS.exists_channel_shift` | matches | decomposition group as `∃ a e, q^a ∣ u ∧ T ≡ q^e (mod u/q^a)` (equivalent); T ≡ 1 mod p as rT = r | — |
| thm:arasuma | λ = 0 on Z_{pw}, n = p^e, n/p ≡ 3 mod 4, t ≡ 1 mod w primitive root mod p, 4-torsion condition on Z_w ⇒ X₀, A with the stated properties and Σ A(pA + 2X₀) = 0 | `ArasuMa.exists_x0_of_a1Base` | matches (Lean stronger: any λ) | `A1Base` unfolded: n/p ≡ 3 mod 4 forces p odd, so t − 1 is a unit mod p (b₀), t^{p−1} ≡ 1 mod pw, K is the CRT idempotent, `GenV`/`GenP` = t primitive mod p, the cards hold, and `TwistsSeen` is the 4-torsion condition read in V = {z : wz = 0} ≅ Z_w as rings (CRT); checked by hand | — |
| thm:wilbrink | v odd, n ≡ 2 mod 4, gcd(v,n) = 1, 2 a multiplier ⇒ 2k+1 = v or 2k = v+1 | `IsSDS.wilbrink_two` | matches | — | — |
| thm:pds | P = P^{(−1)}, 0 ∉ P, λ_P − μ_P = 2 ⇒ P − [0] SDS (v, k_P+1, μ_P) | `IsPDS.isSDS_minusZero`, `IsPDS.hasSDS` | matches | — | — |

Counts (20 rows; thm:leungschmidt split in two): matches 17 (of which Lean stronger in part: ma, arasuma), Lean
stronger 2 (modq, leungschmidt (1) via General), printed stronger 1 (descent), no Lean 0. Against imported Lean only,
leungschmidt (1) is printed stronger too (two derivable hypotheses).

## Not numbered, checked in passing

- rem:ma-cyclic cites `Tests.sds981_isSDS`: exists once, imported.
- rem:mcfarland (integer form + common translate) is in Lean (`exists_translate_fixed_of_autocorr'`), though marked
  "proved in"; rem:exempt's form without parity and rem:pds are not in Lean, as the text says.
- Stale for the researcher: `data/scope.tsv` still gives the pre-rewrite verdicts/differences for the section-2 rows
  (e.g. ma, tan, partial, mcfarland "special form"), and the appendix still prints the scope column (decision 31 drops
  it). Decision 32 moves leungschmidt and arasuma to section 3.

## Changes made

- `appendix.py`: CLOSER for every section-2 row, the matching theorem first (new: lem:square, lem:translate, thm:ma,
  thm:descent, thm:mcfarland, thm:exempt, thm:fbound, thm:tan, thm:wilbrink; reordered: lem:contraction,
  thm:leungschmidt (+ `General.no_autocorr_inertia`), thm:ils); a claim's names already in CLOSER are no longer repeated.
  No RENAME needed. `python appendix.py`: 64 statements, only the 6 section-2 rows of appendix.tex changed.
