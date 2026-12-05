# Signed difference sets solver

Import (`import/`, Python): `import.py` writes `instances.csv` from Gordon's
`sds.json` and He–Wu's obstructions; `settle.py` writes our answers into it.

## Engines
| Engine | What | Checked against |
|---|---|---|
| I1 exhaustive (`src/lib.rs`, `search`) | every SDS of one case, 0 marked, sign sum +s | known sets O1–O5 and three more found (E1); the triage Python search agrees on N3, N32; E4 repeats E1's node counts |
| I2 cyclotomic (`src/cyclotomic.rs`, `search`) | every SDS on (GF(q), +) constant on the classes of order e and on 0 | every sign choice for q ≤ 200 agrees with `is_sds`; the Paley sets, Lehmer's (73, 9, 1), O6's (25, 12, 1) (E6) |
| Contraction (`src/contraction.rs`, `search`) | integer vectors on a quotient H meeting C3's demands, as Lean's `noVector` | no existing Instance with v ≤ 40 killed; N32 dies at C₅ (E5) |
| I5 orbit exhaust (`src/orbits.rs`, `OrbitCase::exhaust`) | with gcd(v, n) = 1: every SDS constant on the orbits of C9's multiplier group M, sign sum +s, to the first set | unit tests: M and orbits by hand and against the definition, every case with ≤ 11 orbits on 20 groups of order ≤ 27 against a naive enumeration; a set on 83 of the 88 existing Instances with gcd(v, n) = 1, 5 cut, none missed; the ideator's and the refuter's Python verdicts on all 4,159 Instances they ran (E10) |
| Cross-table check (`src/bin/xcheck_tables.rs`, exploration) | rules C5, C8, C13, C14, C21, C23, C27, C29, C32, C35, C59, C64, C72, C91 (L0, signed), C96 from their Lean statements, on Gordon's DS and CW tables, the DS fold to SDS(v/2, n, 0) and the Arasu–Hollon table; self-contained | fires on no listed existing case (DS, fold, CW, AH); reproduces DS(416,166,66) on Z2×Z2×Z104; per rule equal to the stage-2 Python scan except where `scratch/xcheck-rs/progress.md` explains |
