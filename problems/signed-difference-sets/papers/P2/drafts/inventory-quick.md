# Quick inventory of all findings (2026-11-29)

Agent read claims/ (C1–C107), ideas/, solutions.md, understanding.md, drafts/findings.md, reviews/_reviews.md, then all of P2 (sections and the three drafts). Rows: `inventory-quick-rows.md`. Counts are rough (±5).

## Counts (107 claims)

- Origin: ~25 classical DS results in SDS form; ~17 CW results extended past λ = 0; ~10 earlier SDS work (Gordon, He–Wu, Tan 2018); ~55 ours (mostly a classical step plus a new reduction or search; ~15 with no classical ancestor).
- Relation: ~35 same statement, ~45 changed (box [−c,c] and 2c, λ ≠ 0, c > 1, positivity via G∓D), ~25 no counterpart. No claim records a classical result failing; every counterexample lives only in P2 drafts, findings or understanding.md.
- Evidence: 104 Lean (C105–C107 not yet in the root), 1 paper only (C6, superseded), 1 open (C12), none refuted.
- Role: ~85 criteria, ~5 constructions, ~12 structural, ~6 computation or method.
- In P2: all claims but C6, C23, C103–C107; P2 has ~24 findings with no claim file.
- Reach: ~60 rules settle 1–50 rows each; 83% of the 18,605 nonexistence cases come from classical tools.

## Most important findings (agent's judgement)

1. Multiplier conjecture and Hall's first multiplier theorem fail for SDS, even with gcd(v,n) = 1: (217,112,12) 2 not a multiplier; (285,213,17) neither 2 nor 7; (343,99,1) Hall fails at p = 2 > λ. Only McFarland's form survives. Computed only: unreviewed, no claim, Lean pending.
2. Ma's lemma needs a cyclic Sylow subgroup: (9,8,−1) on Z_3^2; the lossless version would exclude 441 cases that have a set.
3. What carries over: character-value proofs transfer verbatim; steps needing nonnegative coefficients return only through G∓D at cost μ' = v∓2s+λ (C48, C65, C92, point mass).
4. Slice lemma for p ∥ n (C69), rule P, ramified multiplier theorem (C73): new, stronger than Miller and Arasu–Xiang on their hypotheses.
5. Sylow divisibility (C22), cube rule (C96, sharp at Paley GF(27), GF(243)).
6. Inertia theorem (C56): Lander's prime-order case for integer functions.
7. Halving and doubling (C26, C37, I21): D = (1+u)Z + (1−u)T for 4 | n on C2 × K, converse a construction; extends the CW version to λ ≠ 0.
8. C33: cyclic Sylow of order ≥ p², p² | n ⇒ p | λ; ours, but P2 presents it inside the Ma theorem as if known.
9. Line tomography (C40–C44): uses all quotients at once; pairs provably too weak (D15x, only in understanding.md).
10. k = v−1 converse (C68 D): minus set a PDS with λ−μ = −1; with AJMP excludes (243,22,1,2) in exponent 27.
11. Constructions: R−N with q = (n+1)² (C18; three of Gordon's sporadic cyclic sets), four RDS families (C30), PDS lemma (C11), skew Hadamard minus PDS (P2 draft only).
12. No CW(195,100): settles an AGZ open entry; modest (Turyn Thm 6 on Z_65).
13. Census: 19,082 of 22,459 settled (85%), each a Lean theorem; 17 corrections; Gordon's update agrees on all 105 common cases.
14. Johnsen's restrictions on −1 as multiplier: parity conditions carry over, counting conditions fail (P2 draft only).

## Record but not P2 (or underplayed)

C23 (composite modulus, 132 cases; only "CRT" in a method table); C103–C106 (forced zeros, 87 cases; contraction then lift); C107 (known content); C33 presented as known; the local-versus-global picture (one quotient vs all; pairs too weak; understanding.md, I23); the hard core analysis (no exponent bound reaches it, D14x); the ten open twins of the I19 sets; the NL family only as one open question.

## P2 but no claim

All "fails" material (multiplier conjecture and Hall, (9,8,−1), Johnsen, the carry-over principle); doubling's weaker condition, skew-PDS, five sets as Feng–Momihara–Xiang Gauss periods, the transfer method; paper-only strengthenings (parity equality case, PDS converse, ramified at a second prime, coset defects, one active slice for 2-groups, slice lemma over Z[ζ_h], partly refuted by R106); reach and unique table, structure statistics, open-case typology and search labels, open problems, method statistics and tool errors.

## Frame

- (a) extending the classical theory: too thin as the spine. "Holds" is one remark, "changed" is substantial, "fails" has 3–4 items, all computed or remark-level, none a claim, the multiplier one unreviewed. A strong section, not a skeleton.
- (b) new criteria: overstates novelty; 83% of kills are classical; most new rules are certificate templates for < 50 cases; ~8–10 citable theorems.
- (c) the core: supported. Classical tools extended, a "what carries over and what fails" section (F1, F3, F4, F7), the real new theorems (slice lemma with P and R, Sylow divisibility, cube rule, inertia, halving, C33, k = v−1 converse), the census as the result.
- If (a) anyway: the multiplier and Johnsen findings first need claims plus Lean or a refuter pass.

## Surprises

No claim records a classical failure: the most "classical-theory" material has the weakest evidence. Credit reviews moved much of "ours" to "known" (C24, C29, C40–C43, C87, C107; 23 credit lines in R96). C95 settles no open case. ~25 rules settle < 10 cases each.
