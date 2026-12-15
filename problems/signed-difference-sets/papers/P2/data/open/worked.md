# Worked open case: N280, SDS(45, 33, 2) on Z3 x Z15 (A9)

Numbers from `python worked.py N280` (recomputed from the key) and the records named; exploration only.

**The row.** v = 45, k = 33, λ = 2, n = k − λ = 31 (prime), s² = n + λv = 121, so s = ±11: 22 entries +1 and
11 entries −1 (s = 11). G = Z3 x Z15 ≅ Z3² x Z5, exp G = 15. Type L1 (gcd(v, n) = 1, trivial multiplier group),
the smallest open row of that type; N282 (45, 36, 5) is its twin (n = 31 again).

| Tool (claim) | What it needs | On N280 | Stops because |
|---|---|---|---|
| Multiplier theorem with a fixed translate (C9, Lean) and the multiplier-fixed coset sums (C10) | gcd(v, n) = 1; the group M = ⟨31⟩ mod 15 | 31 ≡ 1 (mod 15), so M = {1}: 45 orbits on 45 elements | no reduction: every orbit tool (C10, the orbit lattices C55/C62, Rule Q C91) works on all 45 coordinates |
| Self-conjugacy family (C5, C13, C14, C23; rigid image C54) | a prime of n with p^j ≡ −1 mod some w > 2 dividing 15 | ord₃(31) = ord₅(31) = ord₁₅(31) = 1: −1 ∉ ⟨31⟩ for w = 3, 5, 15 | no congruence at all; 31 splits completely in Q(ζ₁₅) (8 primes), so χ(D)χ̄(D) = 31 has solutions for every character order |
| Real characters (C17); Wilbrink at 2 (C59) | a C₂ quotient; n ≡ 2 (mod 4) | v odd; n odd | not applicable |
| Ma's lemma and the p-local rules (C21, C22, C26, C33, C56, C72, field descent C27/C32/C35) | a prime p dividing gcd(v, n) | gcd(45, 31) = 1 | not applicable |
| Contraction and coset bounds (C3, C4, C7, C14, C48) | an integer W on a quotient H with W W⁽⁻¹⁾ = n + λcH, \|W(h)\| ≤ c, Σ W = s, C4's counts | exist on each quotient enumerated: Z3 (c = 15) 6 vectors, e.g. (0, 5, 6); Z5 (c = 9) 20, e.g. (0, 0, 3, 2, 6); Z3 x Z3 (c = 5) 144 (Z15 not enumerated) | the images exist, so no rule local to these quotients can kill |
| Line tomography on the Z3 x Z3 quotient (C41) | the p + 1 = 4 line contractions must reassemble W mod p | 144 candidate W on Z3 x Z3 meet the norm equation exactly | integrality mod 3 is the weak end of C41 (understanding: "weak at p = 3, 5") |
| All 41 verified-rule mirrors of the reach scan | — | `rules_open/`: no line for N280 (no kill, no time-out) | — |
| Exhaustive contraction + lift (C103, Lean) | lift from a quotient coset by coset | reaches v ≤ 36 in minutes; at v = 39–49 the same search times out in Python (understanding) | v = 45 with no multiplier symmetry |

**Searches** (`searches.tsv`; none is exhaustive in the sense of decision 5d):

| Search | Output | Kind |
|---|---|---|
| Search round, lattice closing of the mod-31 tree on the C9 orbits (r = 45, 22 inverse pairs by C24), plain metric (`2026-11-15-search/b1*.tsv`) | CUT at 45 s, 150 s and 600 s (6.0·10⁸ closed nodes, depth 22) | no-proof (cut) |
| F2, the same engine with the spectral metric A = 3 (`F2-cutsearch/results.tsv`) | NONE, 9.6·10⁷ nodes, float Gram–Schmidt; second engine not run | no-proof (float only) |
| F4, the ant round's spectral decision A3 on a gcd-1 row (`F4-missed`) | NONE in 3.6 s: rank 8, 22 ideals, float LLL, one engine | no-proof (float only; A3 reviewed on gcd > 1 rows only) |
| E10/E11 orbit exhaust on the C9 orbits (`e11.out`) | cut at 10,000,001 nodes, no set | no-proof (partial) |

**Where it stops.** Every verified rule is silent because N280 has neither a multiplier nor a self-conjugate prime and
its quotient images all exist; what is left is a search on G itself. Two float searches say "none", neither re-done
exactly, so P2 can only say "our search found none, but we have no proof that none exists". The cheapest route is
small: the A3 route's estimated Lean certificate is 0.4 h (132,931 nodes, 22 rank-8 lattice certificates;
`kernel-cost/cost.tsv`), but A3 has a verified claim only on cyclic groups (C52), and N280's group is not cyclic. So
the row needs (1) an exact re-run of the spectral decision or the lattice closing, and (2) a Lean form of that
decision on Z3 x Z15 (C52 generalised, or C55's mod-q split on the quotient Z15).
