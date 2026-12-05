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

2026-12-04, second session. All four done. Every file is new, every module was built through `lean-slot.sh build`
(`lake build --wfail`, about 22 s each, peak about 2.55 GB), and nothing is imported by the root yet. `#print axioms`
ran through `env` mode on `scratch/lean-extras/Axioms.lean` and shows only `propext`, `Classical.choice`, `Quot.sound`
for all ten new theorems below (and for the tests' named sets). No `sorry`, `native_decide`, `axiom` or `set_option`.
Namespace `SignedDifferenceSets.General`. Items 1–2 use `{G : Type} [AddCommGroup G] [Fintype G] {lam : ℤ}
{D : G → SignType}` (`G : Type` because `FullWeight` uses it). Item 3 has the same with `G : Type*` and `{k : ℕ}`.
Item 4 uses `{G V : Type}` with `AddCommGroup`, `Fintype`, `DecidableEq`.

### 1. N29069 and m | v: `General/OneZeroDvd.lean`, `Tests/GeneralOneZeroDvd.lean`, commit f87e00aa
```lean
theorem IsSDS.dvd_of_oneZero (hD : IsSDS (Fintype.card G - 1) lam D) (hv : 2 ≤ Fintype.card G)
    {m : ℤ} (hm : m * m = (Fintype.card G : ℤ) - 1 - lam)
    (h4 : ((Fintype.card G : ℤ) - 1 - lam) % 4 = 1) :
    m ∣ ∑ x, (D x : ℤ) ∧ m ∣ (Fintype.card G : ℤ)
theorem n29069_not_hasSDS : ¬ HasSDS (ZMod 5 × ZMod 65) 324 99
```
The file has three helpers:
- `dvd_of_isIntegral_div`: if `(a : ℂ) / m` is integral over ℤ, then `m ∣ a`.
- `sum_charSum_mul`: Fourier inversion, `Σ_ψ ψ(D) ψ(−g) = v D(g)`.
- `dvd_sub_of_oneZero`: with the zero at `0`, `m ∣ v D(g) − s` for every `g`.

The proof is R144 F4's: the set is symmetric by `FullWeight.e_neg`, and `IsSDS.charSum_mul_conj` gives `ψ(D) = ±m`.

Differences:
- The paper prints only `m | s` (Prop. 3.6 (a), "s = 0, or n = m² with m | s"). The `m | v` part is new.
- Lean assumes `n = m²` and gives both `m ∣ s` and `m ∣ v`.
- `v ≥ 2` is needed: the test's `(1, 0, −9)` on `ZMod 1` has `n = 9`, and `3 ∤ 1`.

The row theorem is in the General namespace (key `[5, 65]` = `ZMod 5 × ZMod 65`), not in a `*Rows` file.

The test also shows that N29069 passes the trace form `OneZeroRow` (`15 ∣ s = 180`), so only `m ∣ v` excludes it.

Credit: per R144 F4, the first public claim is Johnson's v1.0.

### 2. Prop. 3.6 (b): `General/OneZeroSkew.lean`, `Tests/GeneralOneZeroSkew.lean`, commit e716120b
```lean
theorem IsSDS.skew_of_oneZero (hD : IsSDS (Fintype.card G - 1) lam D) (hv : 2 ≤ Fintype.card G)
    (h4 : ((Fintype.card G : ℤ) - 1 - lam) % 4 = 3) :
    Odd (Fintype.card G) ∧ lam = -1 ∧ ∀ z, D z = 0 → ∀ x, D (-x + z) = -D (x + z)
```
Two helpers, both with the zero at `0`:
- `e_add_e_neg`: `e(g) + e(−g) = 1` for `g ≠ 0`, from `FullWeight.autocorr_eq`.
- `skew_of_zero`: `D(−x) = −D(x)`, `v` odd and `λ = −1`.

Differences:
- No `n > 0` hypothesis, so Lean is more general than the printed statement.
- "The translate D' with D'(0) = 0 satisfies D'^(−1) = −D'" is the last conjunct, with `D'(x) = D(x + z)`.
- The printed "(not formalized)" can go.

The tests show both hypotheses are needed: `v ≥ 2` (`(1, 0, −3)` on `ZMod 1`) and `n ≡ 3 (mod 4)` (`G − [0]` on `ZMod 5` is not skew).

### 3. Thm. 7.11, last statement: `General/RamifiedOne.lean`, `Tests/GeneralRamifiedOne.lean`, commit 573bd4cd
```lean
theorem exists_fixed_of_ramified_one (hD : IsSDS k lam D) {q E f t v' : ℕ} (hq : q.Prime)
    {n' : ℤ} (hn : (k : ℤ) - lam = (q : ℤ) ^ E * n') (hn' : ¬ (q : ℤ) ∣ n')
    (hv : Fintype.card G = q * v') (hqv : ¬ q ∣ v') (htv : Nat.Coprime t (Fintype.card G))
    (htf : t % v' = q ^ f % v')
    (hL : (Fintype.card G : ℤ) - 2 * ∑ x, (D x : ℤ) + lam < (q : ℤ) ^ (E - 1)) :
    (∃ g : G, (∃ x₀ : G, g = t • x₀ - x₀) ∧ ∀ x, D x = D (t • x - g)) ∧
      ∃ c : G, ∀ x, D (t • x + c) = D (x + c)
```
It composes `RM.pow_dvd_cross_ram` (with `a = D`, `μ = λ`) and `pointmass` (with `n₁ = q^(E−1)`).

Differences:
- "q divides n" is not assumed (`E = 0` is allowed), so Lean is more general.
- "t is a multiplier" is in the `pointmass` form, `D x = D (t x − g)` with `g ∈ (t − 1)G`, i.e. `D^(t) = [g]D`.
- The bound is in `s`, as printed.

### 4. Thm. 8.4, the formula for k: `General/LineBlocks.lean`, `Tests/GeneralLineBlocks.lean`, commit af223725
```lean
theorem IsSDS.k_eq_of_lineBlocks {p k i : ℕ} {lam : ℤ} [hp : Fact p.Prime] (hodd : p % 2 = 1)
    {D : G → SignType} (hD : IsSDS k lam D) (hn : (k : ℤ) - lam = (p : ℤ) ^ 2)
    (hi : 0 < i) (hc : ∀ x : V, p ^ i • x = -x) (cls : Fin (p + 1) → Cls G V p)
    (hr : ∀ j, (cls j).r = 1) (hψ : ∀ j, Function.Surjective (cls j).ψ)
    (ρ : G →+ V) (hρ : ∀ j y, ((cls j).ψ y).2 = ρ y) (hρs : Function.Surjective ρ)
    (hId : ∀ y, ρ y = 0 → bracket cls y = ((p : ℤ) * p) * if y = 0 then 1 else 0)
    (hcard : Fintype.card G = p * p * Fintype.card V) (hV : 2 ≤ Fintype.card V) :
    ∃ b ε : ℤ, ∃ y₀ : V, (ε = 1 ∨ ε = -1) ∧
      (∀ y, contract ρ D y = p * (b + if y = y₀ then ε else 0)) ∧
      (k : ℤ) = p ^ 2 + Fintype.card V * b ^ 2 + 2 * ε * b
```
This is the step `hkeq` of `LineBlocks.not_hasSDS`, lifted out: `fibreTypes` plus `rigid_fibres`. `CycloFacts p 1` is discharged by `cycloFacts_pow`.

Differences: the hypotheses are those of `LineBlocks.IsSDS.fibreTypes`, as already mapped in R142's table:
- the classes `Cls` with `r = 1` stand for the ψ_j;
- `hId` is "each nonzero element of K is in exactly one kernel";
- `|G| = p²|V|` replaces `|K| = p²`.

Beyond that mapping:
- Lean adds `|V| ≥ 2` (the printed "V ≠ 0").
- The printed "p ∤ |V|" is not a hypothesis: it follows from self-conjugacy (`not_dvd_card_of_selfConj`).
- The conclusion states `Δ_y = b + ε δ_{y,y₀}` as the fibre sums `p (b + ε [y = y₀])`.

The test uses the (50, 29, 4) control `D50`. It shows that `(b, ε, y₀)` is not unique when `|V| = 2`: both `(1, 1, 1)` and `(2, −1, 0)` fit, and both give 29.

### Left to the main session
- Root imports.
- Index rows.
- The paper text: Prop. 3.6 (a) "m | s and v", and (b) without "(not formalized)".
- `instances.csv` and the Solution for N29069.

I left this task file uncommitted.
