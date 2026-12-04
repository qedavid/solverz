# Review of the settled rows no review covers row by row (C62 orbit form, C56 rest, C64 rest, C80 rest)

Refuter, 2026-11-26. Target: the rows R97 (`reviews/R97/report.md`, F1, F3) found without a row-level review:
`scratch/solutions-draft/rows-C62.tsv` (45 rows, C62, `OrbitLatticeRows`), `rows-C56.tsv` (44 rows, C56, `InertiaRows`),
`rows-C64.tsv` (75 rows, C64, `LineBlockRows`), `rows-C80.tsv` (48 rows, C80, `TwoAdicJoinRows`). Paths are relative to
`problems/signed-difference-sets/`; my scripts are in `scratch/refuter/unreviewed/` (Python 3.11 + numpy, none of the
project's `solver/` code imported). The statement attacked, per group: "each listed row's Lean theorem `¬ HasSDS G k λ` follows
from the group's rule, the rule's Lean theorem says what the claim says, and the rule kills no row or set known to exist".
Note: during this review the draft's B9 file was split by the researcher into `rows-C55.tsv` and `rows-C62.tsv` (03:19).

## Group 1: C62, orbit form of the mod-q split with lattice closing (B9's 45 `OrbitLatticeRows` rows; no earlier review)

**Statement against Lean.** `lean/SignedDifferenceSets/OrbitLattice.lean:1409` `not_hasSDS_of_orbLat`: from
`ModQSplit.RowOK v k λ t q …` (`ModQSplit.lean:760`: `0 < k < v`, `n = k − λ > 0`, `gcd(v, n) = 1`, `q ∣ n`, `gcd(t, v) = 1`,
for every prime `p ∣ n` some `f` with `t ≡ p^f (mod v)`, the orbit labels of `x ↦ t x`, each pair's periods), `s² = k + λ(v − 1)`
and the closed branch tree `TC`, it concludes `¬ HasSDS (ZMod v) k λ`. The proof opens with `exists_translate_fixed'` (C9:
a translate fixed by `t`), so the whole search is over `t`-orbit vectors in `{0, ±1}`; that matches C62's text ("the orbit
vector y of the t-fixed translate … per branch … if no leaf meets the row conditions in every branch, no SDS exists").
For all 45 rows `t = q` (parsed from each row's `RowOK` in `OrbitLatticeRows/Part01–07.lean`, `c62_rows.py`), the
`RowOK` arguments equal the key, the group is `ZMod v` with `[v]` the key's group, and my own check confirms
`gcd(v, n) = 1` and `t ≡ p^f (mod v)` for every prime `p ∣ n` (`c62_count.py`, column `mult`; this matters for the eight rows
with composite n: N7872, N10056, N25580, N46784, N47822, N49278, N60141, N63057).
Stale text, not an error: `claims/C62.md` Status still says "24 rows settled … Part04–07 (21 rows) building", while
`lean/SignedDifferenceSets.lean` imports Part01–07 and the draft lists 45 rows; the claim's Lean paragraph likewise.

**Independent recomputation (`c62_search.py`, `c62_big2.py`).** No mod-q split, no lattice, no branch tree: a plain
exhaustive meet-in-the-middle over all `t`-orbit vectors `y ∈ {0, ±1}^orbits` with `Σ w|y| = k` and `Σ w y = s > 0` (the sign
by `D ↦ −D`), filtered by `|Ŷ(χ_a)|² = n` on one character per class (floating point, tolerance 1e-6, used only to discard),
every survivor checked by exact integer autocorrelation. The number of vectors enumerated equals, for every row, an
independent dynamic-programming count of the vectors with those two moments (`c62_count.py`; 0 mismatches), so nothing is
skipped. Validation first: on 8 `exists` rows (N6, N24, N25, N26, N31, N40, N101, N157; cyclic, `gcd(v,n) = 1`, `t` a prime
divisor of n meeting the same multiplier condition) the search finds SDSs every time (2 to 6 each, exact check), including
C62's own control (19, 10, 3) with `t = 7`.

**Results, 40 rows (`c62_search.out`).** No SDS on any of them. Vectors enumerated per row (= the DP count):
N592 3.880e+07; N822 2.910e+07; N832 1.492e+06; N1942 3.450e+08; N3921 6.374e+08; N3924 2.390e+08; N7872 2.116e+07; N10056 1.680e+03; N15641 8.288e+06; N15642 3.355e+07; N18004 4.521e+06; N18114 1.512e+03; N18293 8.113e+06; N19585 1.856e+04; N21574 1.378e+04; N24436 2.804e+05; N24501 1.980e+04; N25580 7.344e+03; N26085 4.119e+07; N26953 1.680e+03; N27019 2.240e+03; N27026 3.360e+03; N29759 2.520e+03; N39055 2.621e+05; N39063 3.669e+06; N39071 8.237e+05; N39109 3.844e+05; N39155 1.176e+05; N46784 4.032e+03; N47822 1.201e+05; N49202 1.423e+08; N49278 2.328e+08; N55221 1.495e+04; N60141 1.550e+05; N60552 1.201e+05; N62110 2.002e+04; N63017 9.504e+05; N63057 6.653e+05; N63075 8.976e+03; N63096 3.300e+03.

**The five large rows.**

`c62_big2.py` (same search, an outer loop over 7 orbits to bound memory) did N41556 (387, 98, 1): 1.869e9 vectors (= the
DP count), no SDS, 1181 s (`c62_big_a.out`). For N50961, N70038, N70039, N70070 (7.6e9 to 1.5e11 vectors) I added an exact
necessary condition, `c62_ckey.py`: all four have 7 ∣ v, and the fixed translate's contraction `h` to `Z_7` is
`t`-invariant with `Σh = s`, `Σh² = k + λ(v/7 − 1)` and off-peak autocorrelation `λ v/7`; the set of such `h` is enumerated
exhaustively, and the meet-in-the-middle joins on (weight, `h`), then checks every character class and the exact
autocorrelation. Validated against the plain search on (35, 19, 3) with `t = 2` (`d = 7` and `d = 5`) and (21, 5, 1) with
`t = 2` (same SDSs found), and on N10056 (same empty result). Results (`c62_ckey_a.out`, `c62_ckey_b.out`): N50961 2 valid
contractions, 1.398e9 matched vectors, no SDS; N70038 2 valid contractions, none matched, no SDS; N70070 2 valid
contractions, 1.633e9 matched vectors, no SDS.
N70039 (497, 256, 23), 1.47e11 plain vectors, the largest: still running when this report was handed back (started
04:28, `nice`, about 0.7 GB; result to `scratch/refuter/unreviewed/c62_ckey_a.out`, line "N70039 … SDS found …").

**Controls, group 1.** Besides the 8 positive controls above: no `exists` row is in this group's file (all 45 are `none`),
and the search is exact enumeration, so it cannot kill a set that exists in the searched space (the positive controls show it
finds them).

**Verdict, group 1: SURVIVES for 44 of 45 rows** (independent exhaustive search, no SDS), **N70039 pending** (its Lean
theorem stands as Lean checks it; my independent search had not finished). The search uses C9's fixed translate, not
C62's mod-q split or lattice, so it confirms the rows, not C62's method as such; C62's method is confirmed only in the sense
that it never claimed a row that my search could reproduce as open.

## Group 2: C56, inertia rule (B10, all 44 rows; R97 F3 counted 23 without a row-level check)

**Statement against Lean.** `lean/SignedDifferenceSets/InertiaDescent.lean:604` `false_of_inertia`: `m = p e`, `p ≠ e` odd primes,
`f : ZMod m → ℤ` with `Σ_h f h f(h+g) = p[g=0] + μ`, `t % e = 1`, `t^(p−1) % m = 1`, `(t−1)w % p = 1`, every nonzero
`a : ZMod p` a power of `t` ⇒ `False`. This is C56's statement word for word. `InertiaRow` (line 791) asks for a surjective
linear map onto `ZMod M` (`MapOk`, `SurjCert`), `ms.prod = c M`, `M = p e`, primes by trial division, `k − λ = p` and the four
conditions on `t, w`; `not_hasSDS_of_inertiaRow` (line 811) contracts the SDS (autocorrelation `p[g=0] + λc`, from
`contract_sq`/`contract_autocorr`) and applies the lemma. No gap: `μ = λc` is free in the lemma, so no fibre bound is needed.
Remark (not an error): `t` always exists by CRT (a primitive root mod `p` that is `≡ 1 (mod e)`), so the rule is simply
"n = k − λ an odd prime p, and v divisible by p and by some odd prime e ≠ p".

**Rows (`c56_check.py`).** For each of the 44 rows I parsed the theorem text in `InertiaRows/Part01.lean`/`Part02.lean`
and checked with my own code: the group in the statement is the key's group, `k`, `λ` match, `M = p e`, `c M = v`,
`p = k − λ` prime, `e` an odd prime factor of `v` other than `p`, the linear form is well defined (`A_j ms_j ≡ 0 mod M`) and
`P` maps to 1, `t ≡ 1 (mod e)`, `t^(p−1) ≡ 1 (mod pe)`, `t` primitive mod `p`, `(t−1)w ≡ 1 (mod p)`. All 44 pass; 0 mismatches.

**Controls.** Over all 70,543 rows of `instances.csv` the rule's hypotheses hold for 76 rows, all `none` (the 44, N491 and 31
rows settled by other rules); no `exists` row and no `open` row satisfies them.
An independent exhaustive test of the lemma itself (`c56_lemma_z21.py`) on `ZMod 21`, `p = 7`, `e = 3`: `(Σf)² = 7(1 + 3μ)`
forces `μ = (7m² − 1)/3`; for `m = 1, 2` (μ = 2, 9) every integer vector with those moments (5.9M vectors over four value
types, sign fixed by `f ↦ −f`) was checked: none has autocorrelation `7[g=0] + μ`. Positive control: the same enumeration
finds the Singer set (21, 5, 1). (On `ZMod 15` and for `p = 3` on `ZMod 21` the moments alone are already impossible.)

**Verdict, group 2: SURVIVES.** 44/44 rows reproduced (hypotheses re-derived; the kill itself is the lemma, which Lean
proves and which my Z21 test and the table-wide control did not break).

## Group 3: C64, S8 line blocks (B16, all 75 rows; R72/R55 covered about 50)

**Statement against Lean.** `lean/SignedDifferenceSets/LineBlocks.lean:538` `not_hasSDS`: `q` an odd prime, `k − λ = q²`,
`q^i x = −x` on `V` (`i > 0`), the `q + 1` classes with `r = 1` (lines of `U = Z_q²`), `ρ : G → V` onto, the bracket
`q²[y = 0]` on `ker ρ`, `|V| = c ≥ 2` prime to `q`, `|G| = q² c`, `excluded q c k = true` ⇒ `¬ HasSDS G k λ`.
`excluded` (line 108) enumerates `t ∈ [−(q+1), q+1]` (justified by `TypeOk.abs_le`), `ε = ±1`, and for `k = q² + c t² + 2εt`
asks that no owned count `r₀` of type `t + ε` plus `c − 1` counts of type `t` sum to `q + 1`. This matches C64's statement
(`k_c = Δ_c² + (q − 1)(a_c + b_c)`, `Σ(a_c + b_c) = q + 1`, `Δ_c = t + ε[c = c₀]`). `not_hasSDS_data` (line 617) only adds the
data form of the classes, checked by `decide +kernel` in each row.

**Rows (`c64_check.py`).** My own `TypeOk`/`rset`/`reach`/`excluded` (written from the definitions, set-based reach instead
of the Lean recursion) and the hypotheses from the key alone (n = q², q odd prime, Sylow-q part exactly two factors each
divisible by q once, `c = v/q² ≥ 2` prime to q, `q^i ≡ −1` modulo the exponent of `V`): all 75 rows of `rows-C64.tsv` are
in the shape and `excluded`. 75/75 reproduced.

**Controls.** Table-wide, 123 rows have the S8 shape: 20 `exists` rows, none excluded; 103 `none` rows, all excluded (75
here, 28 settled otherwise); no `open` row has the shape. Stronger, on real sets (`c64_objects.py`): the 20 stored sets of
the shape (O21, O22, O62, O100, O115, O138, O141, O143, O268–O271, O292, O308, O499, O504, O520–O523; all 524 stored sets
re-verified as SDS by FFT first) were split into fibres over `V = G/(q-torsion)`: every fibre sum is `q Δ_c`, every
`(k_c − Δ_c²)/(q − 1)` is a non-negative integer, they sum to `q + 1`, the `Δ_c` are rigid (all `t` but one `t ± 1`), each
fibre admits an `(a_c, b_c)` with `TypeOk`, and `excluded` is false for each. The derived necessary conditions hold on every
real set I could test.

**Verdict, group 3: SURVIVES.** 75/75 rows reproduced; no control killed.

## Group 4: C80, channel joins over a rigid 2-group (B29, all 48 rows; R83 named 24)

**Statement against Lean.** `lean/SignedDifferenceSets/TwoAdicJoin.lean:835` `false_of_join`: an integer `Y` on `U × ZMod r`
with autocorrelation `q²[g = 0] + μ`, `q` prime, `gcd(|U| r, q) = 1`, `gcd(r, |U|) = 1`, `q x = −x` and `q^e x = −x` on `U`,
`q^e ≡ 1 (mod r)`, a kernel-checked `joinCheck` and empty `dfs`, and the sum hypothesis "`Σ Y = |U| b + ε q` ⇒ `r ∤ b`" gives
`False`. `not_hasSDS_of_row` (line 960) contracts the SDS onto `U × ZMod r` (surjectivity by `SurjCert2`) with `μ = λ c`, and
`JoinRow` (line 931) supplies the arithmetic: `q² = k − λ`, `(q + 1) % m = 0` and `(q^e + 1) % m = 0` for each factor `m` of
`U`, `q^e % r = 1`, `|U| r ∣ v`, `s₀² = k + λ(v − 1)`, and for all four signs `¬(|U| ∣ σs₀ − εq ∧ r ∣ (σs₀ − εq)/|U|)`, which is
exactly the sum hypothesis. This matches C80. The classes `{0}`, QR, NQR used below are the classes of `⟨q⟩` because
`ord_r q = (r − 1)/2` for all three (q, r) pairs used, (7, 3), (11, 7), (5, 11).
Rows (`c80_rows.py`): each of the 48 theorem statements is `¬ HasSDS (ZMod m₁ × …) k λ` with the key's factors, `k`, `λ`
(0 mismatches); shapes used: U = Z₂³, Z₂×Z₄, Z₂² (q = 5, r = 11), Z₂⁴, Z₂²×Z₄, Z₄² (q = 19, r = 3).

**Independent recomputation (`c80_join.py`, `c80_fast.py`).** From C9 (Lean) a translate of `Y` is fixed by `x ↦ q x`, so
`Y(−u, j) = Y(u, j)` and `Y(u, ·)` is constant on `{0}`, QR, NQR. Per character `ψ` of `U` the channel triple
`(A, B, C)` (sums of `ψ(u) Y(u, ·)` on the three classes; real because `Y` is symmetric) must satisfy, with `x = A − C`,
`y = B − C`: `x² − xy + y²(1 + r)/4 = q²` (the norm of `Ŷ(ψ, θ)` for nontrivial `θ`, `r ≡ 3 mod 4`) and
`A + m(B + C) = ±q` (`ψ ≠ 1`) or `σ s₀` (`ψ = 1`), `m = (r − 1)/2`. These conditions are equivalent to the autocorrelation for such
`Y`. I enumerate the finite triple lists and search for an assignment whose inverse transform is integral, testing every
quotient of `U` as soon as its characters are assigned (DFS). `c80_fast.py` first splits by the sign pattern of the
`U`-contraction (it must be integral), then runs the same DFS. I did not use C54's rigid form, the paper's residue lists or
the fibre bound `|Y| ≤ c`; the search is weaker than the Lean one, so an empty result is the stronger statement.
Validation: with sums `s = |U| b ± q` and `r ∣ b` (b = 0, ±r), where C80 says joins exist, both versions find joins for all
seven shapes, and every join I sampled (first 5 per case, 42 cases) is a genuine integer `Y` on `U × Z_r` whose FFT
autocorrelation is `q²[g = 0] + μ` (`c80_control.py`, output `c80_control.out`).

**Results.** All 48 rows: no join for either sign of the sum (`c80_fast_all.out`: 48/48 "joins found: 0"; the plain DFS
without the sign split and without the residue reduction, `c80_run.out`, independently gives 0 for the 38 rows on U = Z₂³,
Z₂×Z₄, Z₂²; it was too slow on the q = 19 shapes and was stopped). The residue reduction (keep one triple per class mod |U|)
is exact because every test depends on the triples mod |U| only; on the controls it changes the number of joins found but
never whether one exists.
**Controls.** Table-wide (`c80_table.py`, U the largest 2-quotient with exponent dividing the 2-part of q + 1, capped at 16,
r ≡ 3 mod 4, `ord_r q = (r−1)/2` odd, the sum condition): 574 `none` and 40 `open` rows meet the hypotheses, no `exists` row,
so the table offers no existing set to kill. The 40 open rows (e.g. N951, N4703, N11276, N52660, N52661, N52664) are
siblings of killed rows on groups whose U is smaller or of exponent 8; C80 claims a join-free result only above a threshold
on |U|, so their being open is consistent (not tested further). Positive controls as above (joins found whenever `r ∣ b`).
Note on independence: C9's fixed translate and the Lean structure lemmas are used, not re-proved.

**Verdict, group 4: SURVIVES.** 48/48 rows reproduced by an independent search; no control broken.

## Literature (2026-11-26)

- Web search "Leung Schmidt field descent Theorem B difference sets n = p prime cyclic Sylow p-subgroup nonexistence":
  returned Leung–Schmidt, *The field descent method* (personal.ntu.edu.sg/bernhard/Publications/pub/field.pdf) and
  Leung–Ma–Schmidt, *Nonexistence of abelian difference sets: Lander's conjecture for prime power orders*, Trans. AMS 356
  (2004). Not opened; the snippets are consistent with C56's corrected credit (Leung–Schmidt 2005 Thm B; LMS 2004), which
  R96 established. Nothing found contradicts C56.
- Web search "Gordon signed difference sets arXiv 2212.10630 multiplier theorem nonexistence": opened the abstract of
  He–Wu, *Nonexistence results and constructions for signed difference sets*, arXiv:2608.22936 (v1 2026-08-24, v2
  2026-09-20): four obstructions (self-conjugate prime, C₂-quotient, near-full-support, small-defect) rule out 45,361 of
  67,823 open cases. Whether any of the 212 rows here is among them I could not tell from the abstract; R97 S3 found none of
  the draft's rows in the 0363d5b diff of Gordon's table, which is where such results would show (not re-checked by me).
- I did not re-run the credit checks of R95/R96.

## What was not checked

- No Lean build and no `#print axioms`: this worktree's `lean/` has no build output, and the C62 rows need up to 9.55 GB
  (claim C62) against my ~3 GB cap. I read the four rule theorems and their row predicates as text and grepped the rule and
  row modules for `sorry`, `admit`, `native_decide`, `axiom` (no hits other than the word "admits" in doc-strings). The
  modules are imported by the root `lean/SignedDifferenceSets.lean` (lines 712–717, 922–927, 936–961, 1059–1060).
- C9 (fixed translate under a multiplier, also for integer vectors) and C54 are used as Lean-proved facts, not re-derived;
  my C62 and C80 searches stand on C9.
- Groups 2 and 3 recompute each row's hypotheses and the rule's arithmetic test, not the rule's proof (Lean's job); the
  Z21 and stored-set checks are what I could do against the proofs themselves.
- Compute: everything ran at low priority; two profiling attempts of a breadth-first variant (`c80_bfs.py`) blew past the
  memory cap within seconds and were stopped by me (my own processes, identified by command line); they produced nothing
  used here.

## Summary

| Group | Rows | Reproduced by my code | Controls | Verdict |
|---|---|---|---|---|
| 1, C62 (B9 part) | 45 | 44 (N70039 still running) | 8 `exists` rows found by the same search | SURVIVES (44), N70039 pending |
| 2, C56 (B10) | 44 | 44 (hypotheses) + lemma test on Z21 | rule hits no `exists`/`open` row | SURVIVES |
| 3, C64 (B16) | 75 | 75 | 20 `exists` rows not excluded; 20 stored sets meet every derived fibre condition | SURVIVES |
| 4, C80 (B29) | 48 | 48 | joins found whenever `r ∣ b`, verified as genuine Y; no `exists` row in scope | SURVIVES |

Minor findings: `claims/C62.md` Status and Lean paragraph are stale (24 rows / "Part04–07 building" vs 45 rows imported);
the draft's B9 file has been split into `rows-C55.tsv` and `rows-C62.tsv`, so R97's "C55-C62" file name is now obsolete.

## Verdict: SURVIVES

211 of the 212 rows were reproduced independently and no control was killed; N70039's independent search was unfinished
at hand-back (pending, not failed). Nothing here was built in Lean.
