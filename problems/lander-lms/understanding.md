# Understanding

**Holds.** Reviewed in exploration (../signed-difference-sets reviews, not yet claims here, not in Lean):
- Even fibres for signed sets on ℤ₂ × V (H0) would give the goal in three lines (R94, R114).
- Biplanes (m = 1): no member for t ≤ 149 in any abelian group (Lemma S, R1, R2, V1 to V6: R133, R136).
- Family (ii) (m = 4^t − 1): no member for 3 ≤ t ≤ 84 in any abelian group (MR, MR2, QSOLVE: R135).
- All m: t = 3, 4, 5, 7, 8, 9, 13 closed in every abelian group (R136); Theorem R closes 14 members at
  t = 14, 15, 18 (R134); the rest of t ≤ 20 in progress.
- Heuristic: no counterexample to H0 among 74 stored signed sets (R94).

**Blocks.** No argument is uniform in t:
- arguments character by character (valuations, norms, X ≡ W mod 2) cannot be, since in fields like ℚ(√−7)
  every valuation pattern occurs (R134; round-2 notes `adic.md` s.2.2);
- local flatness on quotients fails (ℤ₁₅₁, ℤ₂₁, ℤ₉₁; `global.md` s.5);
- m = 1 for every t reduces to (N*), number theory of the "n ∣ 2^n − 1" kind (`fable.md`, unreviewed);
- family (ii): the per-t tools miss about 5% of t (`fam2.md`).

**So a Solution must** use the 0/1 structure across characters (H0 for difference sets, or another global
argument), or settle (N*) and its analogue for each m; finite ranges need a Lean certificate per member.
