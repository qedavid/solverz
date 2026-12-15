# Step 1: the derivation, point by point

Source read: Tan 2018 (L4), PDF pp. 6–9, text in `tan2018.txt` l. 285–420 (Def 3.1, Result 3.2, Lemma 3.3, Thm 3.4,
Cor 3.5–3.6). Not the note.

**The theorem as printed (Thm 3.4).** X ∈ ℤ[ζ_u][G], G abelian, u any positive integer, m = lcm(u, exp G).
If XX⁽⁻¹⁾ = n with gcd(n, |G|) = 1 and σ_t fixes every prime ideal above n in ℤ[ζ_m], then X^(t) = ±ζ_u^e·g·X.
X^(t) applies σ_t to the coefficients and g ↦ g^t to the group; X⁽⁻¹⁾ is t = −1, so it conjugates the coefficients.

| Point | Finding |
|---|---|
| Coefficient ring | No transfer is needed. The theorem has no hypothesis on the coefficients of X beyond X ∈ ℤ[ζ_u][G]; "weighing matrix" appears only in Tan's applications. The SDS channel X = (χ ⊗ id)(D) is such an element. u may share primes with n (it does here: u is built from the primes of gcd(v, n)); the theorem only needs gcd(n, \|V\|) = 1. |
| λ | κ = χ ⊗ id: ℤ[U × V] → ℤ[ζ_u][V] is a ring homomorphism and κ(D⁽⁻¹⁾) = κ(D)⁽⁻¹⁾ (inverse on V, conjugate coefficient). κ(G) = χ(U)·V = 0 for χ ≠ 1. So κ(DD⁽⁻¹⁾) = κ(n + λG) = n exactly, for every λ. Checked exactly (in ℤ[x]/Φ_u) on every control set: 0 failures. It needs G = U × V as a direct product, which the Sylow decomposition gives. |
| Coprimality | U = all Sylow subgroups for the primes of gcd(v, n) gives gcd(n, \|V\|) = 1. It is used once, in the inversion step (χ(F) ≡ 0 mod n for all χ ⇒ F ≡ 0 mod n); the coefficient lies in ℚ(ζ_u) ∩ n·ℤ[ζ_m] = n·ℤ[ζ_u]. Sound. |
| Signs and units | Lemma 3.3 (EE⁽⁻¹⁾ = 1 ⇒ E = ±ζ_u^e·g) is Kronecker on each coefficient; no positivity. The unit is a root of unity of ℚ(ζ_u), order dividing lcm(2, u). |
| "Multiplier" | Def 3.1: X^(t) = ±ζ_u^e·g·X, with gcd(t, u\|G\|) = 1. Weaker than "D^(t) is a translate of D": each channel has its own sign, unit and translate (seen on O21), so D need not have t as a multiplier. The route claims nothing more. |
| The ideal condition | "σ_t fixes every prime above n in ℤ[ζ_m]" ⇔ for each prime q ∣ n, t mod (q-free part of m) ∈ ⟨q⟩ (decomposition group = inertia × ⟨q⟩). Correct also when q ∣ u. The report's (b) stands. |
| Self-conjugacy, other side conditions | None. Tan's Cor 3.6 (odd p, V a p-group, XX̄ = k²) is a special case that is not used. |
| Normalisation (the card's "constant on the orbits of t^(2u)") | Correct, and it can be sharpened. Take t ≡ 1 mod u, so σ_t fixes the coefficients and X^(t) = z·g·X with z = ±ζ_u^e. Apply the trivial character ψ₀ of V: ψ₀(X^(t)) = ψ₀(X) = z·ψ₀(X), and \|ψ₀(X)\|² = n ≠ 0, so z = 1: **the sign and the unit vanish**, X^(t) = g·X, that is X_h = X_(th − g) for all h. (g is unique: zgX = X with g ≠ 1 would put zn ≠ 0 at g in XX⁽⁻¹⁾.) Translating X moves g by (t − 1)V, and relabelling V by a unit s moves g to g/s; so X is constant on the orbits of h ↦ th − g for one g among the classes of V/(t − 1)V up to units. With gcd(t − 1, exp V) = 1 there is one class, g = 0: the card's form, without the power 2u. Without it (always when \|V\| is even: the card's 7 unnormalised `exists` rows) the form still applies with a few classes. Confirmed on the controls: unit 1 in 53,724 of 53,724 cases. |

**Why D14x set it aside.** `scratch/d14x/notes.md` l. 14–17 and `report.md` ("Other sources checked, nothing applicable:
Tan's non-cyclic results (multipliers, p ∤ n)"). D14x's question was an exponent bound for a non-cyclic Sylow
p-subgroup with p ∣ n; Thm 3.4 acts on the part of the group prime to n, so it did not answer that question. The
note adds that the results "transfer to SDS on characters nontrivial on U, but that is the C/A7/N1 line". That is a
scope decision plus a misfiling, not an objection: the C/A7/N1 line (C10, C25) only ever used the trivial channel
(the contraction), which is Result 3.2, not Thm 3.4. The reason does not stand against the route.

**What the theorem does not give.** A row dies only if some channel has no solution at all. A channel solution is
not a set: the channels and the contraction still have to be joined (Fourier inversion on U, relative translates).
