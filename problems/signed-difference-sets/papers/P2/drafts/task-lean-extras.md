# Task: four small Lean additions for P2 (2026-12-04, for a second Claude session)

Worktree `F:\WIN_DATA\Documents\Coding\solverz\.worktrees\signed-difference-sets` (branch `solve/signed-difference-sets`);
library `problems/signed-difference-sets/lean/SignedDifferenceSets/`. Rules: `CLAUDE.md` in the worktree root (Trust,
Lean, Conventions). No `sorry`, `axiom` or `native_decide`; `#print axioms` only `propext`, `Classical.choice`,
`Quot.sound`; Lean and Mathlib v4.35.0; module system as in the existing files. Models to copy:
`General/EPattern.lean`, `General/Defect.lean`, `General/SelfConjEven.lean` (today's additions).

## The four items, in this order
1. **N29069** (no SDS (325, 324, 99) in Z5 x Z65; instances.csv key `[5,65]`). The argument (review `reviews/R144.md`,
   F4): for k = v - 1 and n = m^2 = 1 (mod 4), the set is symmetric (Theorem A.2's count, Lean `FullWeight.*`), so every
   nontrivial character value is +-m; Fourier inversion gives m | (v D(g) - s) for all g and m | s, hence m | v; here
   m = 15 does not divide 325. Prove the general lemma (k = v - 1, v >= 2, n = m^2 = 1 mod 4 implies m | v) and the row
   theorem `¬ HasSDS (ZMod 5 × ZMod 65) 324 99` in the library's usual row form (see how other rows state the key).
2. **Proposition 3.6(b)** (`papers/P2/sections/counting.tex`): for k = v - 1, v >= 2 and n = 3 (mod 4), D is skew and
   lambda = -1. R144 F1 has the proof (e(g) + e(-g) = 1); `FullWeight.e_neg` and `e_add_N` cover only part (a); a short
   lemma from `FullWeight.autocorr_eq` should do.
3. **Theorem 7.11's last statement** (`multipliers.tex`, review `reviews/R138.md` M3): one theorem composing
   `RM.pow_dvd_cross_ram` and `General.pointmass`, as printed.
4. **The formula for k in Theorem 8.4** (`lines.tex`, `thm:lineblocks`; review `reviews/R142.md` M4): a standalone
   lemma; today it exists only inside `LineBlocks.not_hasSDS`.

Each item: a new file `General/<Topic>.lean` (namespace `SignedDifferenceSets.General`, a `/-! … -/` doc-string) and a
test file under `Tests/`. If one needs more than about 150 lines or the printed statement cannot be matched, stop it
and write down exactly what differs; go on with the next.

## How to build and commit
- Build only through the scheduler, never lake directly: `sh problems/signed-difference-sets/scratch/lean-slot.sh build
  <owner> <Module> <GB>` (read the script's usage first; it keeps 4 GB RAM free and queues behind other jobs), then
  `#print axioms` through its `env` mode.
- Commit each file pair alone: `git add <the two paths>` then `git commit -- <the two paths>`; never `-a`, `add -A`,
  `add .`. Conventional Commits `feat(signed-difference-sets): …` with a body.
- Do NOT edit existing theorems, the library root `SignedDifferenceSets.lean`, anything under `papers/` or `claims/`,
  `solutions.md` or `instances.csv`: the main session adds the imports, the index rows and the Solution.

## Report back (paste to the main session, or write it here under "Result")
Per item: the theorem names and statements (copied), module paths, build and axioms results, commits, and any
difference to the printed statement.

## Result
