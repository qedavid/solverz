# Experiments

| ID | Experiment | Tests | Outcome |
|---|---|---|---|
| [E1](E1.md) | I1 engine, exhaustive | I1 on N3, N32 | exhausted both (rechecked by the triage script; both proved in Lean) |
| [E4](E4.md) | I1 engine to the first set | I1 on open, v ≤ 40 (53) | inconclusive, stopped at 31 of 53: 15 found (6 Lean-checked), 16 exhausted (no Lean proof) |
| [E5](E5.md) | Contraction engine, open v ≤ 40 | C3 on open, v ≤ 40 | 12 killed (Lean rechecks: `Answer/N<id>`), 34 not decided |
| [E6](E6.md) | I2 engine, every q ≡ 1 mod 8 up to 10⁵ | I2 on q ≤ 10⁵ | found: O12 for N35840 (Lean-checked); otherwise sporadic sets, none for another open Instance |
| [E7](E7.md) | I1 engine to the first set, E4's unreached Instances | I1 on 22 open, v ≤ 40 | suspended at 11 of 22: N131 found (O13, Lean pending), 9 exhausted, N133 cut |
| [E10](E10.md) | Orbit exhaust (C9 multipliers), open with gcd(v, n) = 1 | I5 (A5) on 12,209 open | stopped at 8,626 (all ≤ 50 orbits): 7,762 none, 14 found (O34–O38 new), 850 cut |
| [E11](E11.md) | Orbit exhaust, E10's remaining rows, cap 10⁵ | I5 (A5) on 3,583 open | 110 none, 3,473 cut |
| [E20](E20/README.md) | Cross-tables: our rules on other tables' open entries (Python scan) | C5–C96 rules on Gordon's DS/CW tables, the DS fold, Arasu–Hollon/Tan, Gordon 2021 | hit 14 of 68 (AH), 1,176 of 2,622 (CW), 3,790 of 18,868 (DS, v ≤ 10⁵), 4,140 of 35,310 (fold), 0 of 14 (λ = 3); no fire on 7,682 existing; computed, not in Lean ([R112](../reviews/R112.md) SURVIVES) |
| [E21](E21/README.md) | Cross-tables, independent Rust re-check of E20 | 16 of E20's rules, same tables | no fire on 33,668 existing; reproduces 8,551 of E20's 9,120 hits (93.8 %), every miss a rule it lacks |
| [E23](E23/README.md) | DS(4606,1536,512) on Z₂ × Z₇² × Z₄₇: 2-invariant enumeration on the quotient Z₇ × Z₄₇ (three engines) | the complement (4606,3070,2046), given Lemma M(a) (McFarland, n₁ = n; R114) | no X̄ even without entry bounds: no such DS; computed, not in Lean ([R114](../reviews/R114.md) SURVIVES) |
| [E24](E24/README.md) | (243,177,96) twins: index-3 building sets on Z₉² and Z₃² × Z₉ (piece MILPs, HiGHS) | building-set constructions for N14830, N14831, N14833 | none on either subgroup, up to HiGHS's floating-point verdicts (non-exhaustive); the cases stay open |
| [E25](E25/README.md) | N74 (27,17,8) on Z₃ × Z₉, exhaustive with the minus at 0 | Gordon's "Yes" (R67's filing-error question) | 108 sets: "Yes" stands, no correction; controls Z₃³ 3,042 (O11 among them), Z₂₇ 0 |
