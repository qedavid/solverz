# P2 work notes

What not to forget for P2. Newest first under each heading.

## For Gordon (the user asks him)

- **N63320, SDS(475, 241, 120) on C₄₇₅.** Gordon's table: "Yes" (Prime Power Pair, no stored set). Lean proves no SDS
  exists there: `n63320_not_hasSDS` (`Tests/RuleQ.lean`), with three independent arguments (C72 confinement at p = 5,
  t = 381; Rule Q's closed form at q = 5, n ≤ 114 < 121; IndexQSign). The same parameters on C₅ × C₉₅ (N63319) have a
  Lean-checked set (our O107), and Gordon lists that row Open. Gordon's Thm 4.1 (q = 19, q + 6 = 25) builds its set in
  GF(19)⁺ × GF(25)⁺ ≅ C₅ × C₉₅, never cyclic: the two entries look swapped. Reviews R67, R88. Our `instances.csv` still
  copies Gordon's "exists" for N63320 until this is settled with him.
- Earlier corrections are in `corrections.md` (database lags N14604, N31832, N63319; stored sets that fail the SDS check).

## New results (Solutions) to present

- Z34 (2026-11-24): SDS(343, 99, 1) and SDS(343, 100, 2) on C₇³ (N31751, N31757), by the cyclic-quotient transfer of
  our O500, O501 on C₇ × C₄₉; Open in Gordon's table.
- 12 more sets for rows Open in Gordon's table, from the 2026-11-15/17 rounds (O151–O159, O374–O376: N3010, N3245, N3387,
  N3389, N3406, N3540–N3543, N16891, N16915, N16916); Lean checks building, credit not yet checked.
- 235 undecided rows settled `none` on 2026-11-24 (approved by the user): new nonexistence results, by C82–C97.

## Theorems for the paper (2026-11-23/24 rounds)

- C96 cube rule (Frobenius at 3 bounds the 3-rank; no search, no k or λ): candidate headline theorem.
- C94 descent, C95 W2Q (contains C59), C97 quadratic period pair, C98 halved join, C93 SC2, C92 RM (credit: Miller 2025
  Thm 7), C91 Rule Q, C89 Rule E, C90 order-8 joins, C88 Arasu–Ma in SDS form.
- Monomial-channel theorem R (R90): one statement behind C64 and C57's block lemma; key step is Tan 2018 Lemma 3.3
  (cite); not formalized yet.
- The paper presents about 10 theorem families, not the ~98 claims; claims become lemmas in an appendix (thin Lean layer
  importing existing modules, no rebuild).

## Remarks and open questions worth a sentence

- H0 (no odd-fibre branch on Z₂ × V for λ > 0) contains open cases (i) and (ii) of Leung–Ma–Schmidt 2009 Thm 1.3
  (Lander's conjecture), R94. The spike rule and K1–K3 are the provable parts. K3's corollary for difference sets
  (D ≥ 0) touches those open cases and may be new: outside the SDS baseline, the user decides.
- Table categories for the paper: by theorem + arithmetic; by theorem + finite check; by search certificate; `exists` by
  set; open A (none by search, not Lean-checked); open B (undecided).
