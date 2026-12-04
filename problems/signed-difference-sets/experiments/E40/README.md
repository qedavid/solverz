# E40 Line tomography level by level on Z_(p^a) × Z_p, on every open case

**Tests.** Whether line tomography, carried level by level up a quotient Q_a = Z_(p^a) × Z_p of G (a ≥ 2), excludes a
case open in the input. On Q_l = Z_(p^l) × Z_p the p + 1 subgroups L of order p (the lines of Q_l[p] ≅ Z_p²) give
Σ_L Y_L(x + L) = p·D_l(x) + Z(x + Q_l[p]), with Y_L the contraction to Q_l/L (Z_(p^l) for p of them, Q_(l−1) for the
last) and Z the contraction to Q_l/Q_l[p] ≅ Z_(p^(l−1)); at l = 1 this is eq. `eq:linesum`. Level l takes every
admissible contraction to Z_(p^l) (Result `lem:contraction`, a complete list) and every vector kept at level l − 1, and
keeps the D_l that are integral with |D_l| ≤ v/p^(l+1), Σ|D_l| ≤ k and k − Σ|D_l| even. None at some level: KILL there
(`solver/src/bin/x_tomo_cyc.rs`, I23's step 4) · **Uses.** C3, C4, C40 (the line identity) · **Scope.** every pair
(case, p) of the input's 3,296 open cases with a Sylow p-subgroup of rank ≥ 2 and exponent p^a, a ≥ 2, run with that a
(levels 1..a): 1,473 pairs on 1,434 cases · **Decides.** audit row 2.1 (2) of P2 (I23, 2026-11-10: "Z_(p^a) × Z_p level by
level: 0 of 609", a scan stopped at the cheapest pairs): the clause that the level-by-level test excludes none of the
cases not settled here where it finished. A KILL at l ≥ 2 refutes the clause; a KILL at l = 1 is plain line tomography
on a quotient Z_p² (a lead, reported apart). Computed, not in Lean.
**Command.** From the problem folder, with `cargo build --release --bin x_tomo_cyc --target-dir scratch/e39/target` (in
`solver/`): `python experiments/E40/e40.py validate <instances> scratch/e39/target/release/x_tomo_cyc.exe scratch/e40`,
then the same with `run` · **Commit.** this folder; `solver/src/bin/x_tomo_cyc.rs` (7300d725, unchanged) · **Date.**
2026-12-04.
**Inputs.** `instances.csv` at commit bb022e87 (sha256 d7d9df63…de02f2), copied to `scratch/e39/instances.snapshot.csv`;
`e8kill.ref`, the 38 lines of `scratch/tomo3/c_e8kill.out` (2026-11-10). The input is byte-identical to `instances.csv`
at the tag `signed-difference-sets/p2-baseline-5`.
**Limits per pair.** One process, one thread, 60 s, 2·10⁶ nodes per list of contractions to Z_(p^l), 10⁵ vectors kept per
level; a pair starts only with 6 GB RAM free. A pair that hits a limit is TIMEOUT or CUT: undecided, not a kill.
**Validated.** (2026-12-04, before the run; `validate-exists.tsv`, `validate-e8kill.tsv`) No KILL on the 317 pairs of
the cases with a set: 209 FOUND, 108 stopped at a limit (CUT at l = 1: 4, l = 2: 42, l = 3: 1, l = 4: 61), no TIMEOUT,
no ERROR. The 38 reference pairs (settled cases with a quotient Z_p² or Z_(p²) × Z_p, killed by the same binary on
2026-11-10) are killed again at the same level: 17 at l = 1, 21 at l = 2.
**Machine, Runtime.** Ryzen 7 3700X, 4 processes at a time (beside E39's 8 threads), below-normal priority.
**Checked.** No Review.

**Outcome.** (2026-12-04, 20:13-20:18; `tomography.tsv`) 1,473 pairs on the 1,434 open cases of the input: 611 FOUND,
853 CUT at a limit (l = 1: 16, l = 2: 366, l = 3: 275, l = 4: 196), 5 TIMEOUT (p = 7), no ERROR, and **4 KILL, all at
l = 2 on a quotient Z_9 × Z_3**: N8521 (189,148,81) in Z_3 × Z_63, N23592 (297,28,1) in Z_3 × Z_99, N33274 (351,29,2) and
N33715 (351,326,299) in Z_3 × Z_117. All four are among the 3,065 cases not settled at p2-baseline-5
(`papers/P2/data/census/open.tsv`). On those 3,065: 1,280 cases have such a quotient (1,319 pairs); the test finishes on
every pair of 511 of them without a kill, kills 4, and stops at a limit on the rest. So the clause of audit row 2.1 (2)
("excludes none") is refuted, and the four cases are leads (computed, not in Lean). In three of them no integral D on
Z_9 × Z_3 exists at all (n = 27); in N8521 (n = 67) the integral ones leave the box [−7, 7].
**Independent check.** `check_kill.py` (Python, its own lists, all translates; `check_kill.out` collects its runs): on all four, the lists
on Z_9 and Z_3² have the sizes x_tomo_cyc reports (36 and 16 · 9; 108 and 144 · 9 twice; 72 and 128 · 9) and no D on
Z_9 × Z_3 is admissible. Controls with a set: (27,10,1) in Z_3 × Z_9 and (54,38,2) in Z_3 × Z_18, 9,234 admissible D each; (162,93,12)
in Z_3² × Z_18, 2,183,409.

## Limits

- Undecided pairs (CUT, TIMEOUT) are not kills; the test was not run on cases with a Sylow subgroup Z_p² only (that is
  E38 and the Lean rows of C40, C41).
- The `levels` column carries a tail of the case's key before the per-level counts (the driver's pattern is greedy);
  the counts after `p=` are the binary's.
