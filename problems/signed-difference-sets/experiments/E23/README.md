# E23 DS(4606,1536,512) on Z₂ × Z₇² × Z₄₇: enumeration on the quotient Z₇ × Z₄₇

**Tests.** Whether a difference set (4606, 3070, 2046) (the complement of (4606, 1536, 512)) exists on G = Z₂ × Z₇² × Z₄₇ (Gordon's key `[7,658]`) · **Uses.** Lemma M(a) of the Lander notes (McFarland's multiplier theorem with n₁ = n, on H = G/Z₂; [R114](../../reviews/R114.md) Finding 1, SURVIVES; proved on paper, not in Lean), contraction (C3) · **Scope.** one group, one parameter set (Leung–Ma–Schmidt 2010 Thm 1.3 (ii), t = 5, m = 1023, complemented) · **Decides.** No 2-invariant integer X̄ on Γ = Z₇ × Z₄₇ with the contracted equations ⇒ no DS (4606, 3070, 2046) on G ⇒ no DS (4606, 1536, 512) on G. Computed, not in Lean.
**Command.** From this folder: `python validate.py`, `python z329.py`; the notes' engine: `cd notes-engine; python chain.py 3e9 5 33 31 47,7` (and `… 1,7 47,7`), `python full.py 5 33 31 47,1 47,7` · **Commit.** code copied unchanged from `reviews/R114/` (committed in `00d91ae4`) and from this worktree's git-ignored `scratch/lander/` (the notes' engine, 2026-11-30), first committed here · **Date.** 2026-11-30 (runs); recorded and re-run 2026-12-01.
**Inputs.** None (parameters from the family formulas in `rlib.family`, `notes-engine/survey.params`).
**Validated.** `validate.out`: the engine finds every 2-fixed DS and CW it should, with counts equal to brute force, and rejects broken instances; `notes-engine/validate_quot.out`, `validate_Q.out` likewise for the notes' engine.
**Machine, Runtime.** Ryzen 7 3700X, Python 3.11.9 with NumPy · `z329.py` 25 s, `validate.py` 3 s, each chain under 15 s (re-run 2026-12-01).
**Checked.** R114 (Finding 5: SURVIVES; `z329.py` is its third route).

**Outcome.** No solution. On Γ = Z₇ × Z₄₇, X̄ has 0 candidates with entries in [0, 14] and 0 solutions with no entry bound (4,240 candidates); W̄ with |entries| ≤ 7: 784 candidates, 0 solutions. Three engines agree (below). So no DS (4606, 1536, 512) on Z₂ × Z₇² × Z₄₇, given Lemma M(a).
**Data.** `z329.out`, `validate.out`, `kills.out` (R114's run; the 4606 lines are its second route), `notes-engine/*.out`; `*.rerun.out` are the 2026-12-01 re-runs (`validate`, `z329` byte-identical to the originals; the chains equal apart from timings).

Recorded after the run: the enumeration was exploration in `scratch/lander/` (the Lander side quest of 2026-11-30) and was re-checked by the refuter R114 with its own code; P2 §9.5 prints the result labelled as computed (frame D7).

## Question

Gordon's La Jolla DS table lists (4606, 1536, 512) as Open on the group `[7,658]` ≅ Z₂ × Z₇ × Z₇ × Z₄₇ (and No on the cyclic group, Lander Thm 4.27). It is a member of the open Lander / Leung–Ma–Schmidt family with n = 4⁵ = 1024 (R114, "What may be new"). Does a difference set with these parameters (equivalently its complement (4606, 3070, 2046)) exist on that group?

## Method

Write the complement D on G = Z₂ × H, H = Z₇² × Z₄₇ (w = 2,303), as D = D₀ + u·D₁ and put X = D₀ + D₁ (values 0, 1, 2) and W = D₀ − D₁ (values 0, ±1) on H. Then XX* = n + 2λH and WW* = n with n = 1024, Σ X = k = 3070, Σ W = |D₀| − |D₁|. Lemma M(a): a translate of X (and of W) is fixed by x ↦ 2x (McFarland with n₁ = n; R114 Finding 1). Contract along the subgroup K ≅ Z₇ of Z₇² (fixed by 2): X̄ on Γ = H/K ≅ Z₇ × Z₄₇ (order 329) is 2-invariant, X̄X̄* = n + 2λ·7·Γ, Σ X̄ = k, entries in [0, 14]; W̄ likewise with entries in [−7, 7].

Γ has 9 orbits under x ↦ 2x (sizes 1, 3, 3, 23, 23, 69, 69, 69, 69). Each engine lists the orbit vectors with the right sum and square sum, then tests the autocorrelation:
- `z329.py` (R114's third route): plain enumeration over the 9 orbit values (no Cauchy–Schwarz pruning), a floating-point character filter, then exact brute-force autocorrelation of whatever passes; also without the entry bounds (`rlib.all_invariant`, exact).
- `kills.py` (R114's second route, `rlib`, exact integers, orbit-level structure constants): the pair (W̄, X̄) on Z₃₂₉ and on Z₇ × Z₄₇.
- `notes-engine/` (the notes' own engine, `full.py`, `chain.py`): the same equations, directly on Z₄₇ × Z₇ or through the chain Z₇ → Z₇ × Z₄₇ or Z₄₇ → Z₇ × Z₄₇.

## Validation

- `validate.out` (`rlib`): finds the 2-fixed difference sets (7,3,1), (15,7,3), (21,5,1), (31,15,7), (73,9,1), (63,31,15), (85,21,5), (273,17,1), (127,63,31) and CW(7,4), CW(21,16), CW(31,16), CW(63,16); counts equal a brute force over all 2-invariant 0/1 functions where feasible; rejects weight-7 functions on Z₁₅ with autocorrelation 2 and the impossible CW(15,16); orbit structure constants equal brute force on Z₃ × Z₃ × Z₇.
- `notes-engine/validate_quot.out`: the notes' enumerators find the known 2-fixed sets on Z₇, Z₁₅, Z₂₁, Z₃₁, Z₆₃, Z₈₅, Z₂₇₃ and none for (21, 5, 1) at n = 16; `validate_Q.out`: the solver's pair counts equal Lemma Q's predictions on 8 (set, quotient) cases.
- `kills.out`: the control (70, 46, 30) on Z₃₅ and the other family members agree with the notes.

## Result

| Engine | Quotient | W̄ cand / ok | X̄ cand / ok | Pairs |
|---|---|---|---|---|
| `z329.py` (bounded) | Z₇ × Z₄₇ | 784 / 0 | 0 / 0 | 0 |
| `z329.py` (no bound) | Z₇ × Z₄₇ | 3,803 / 13 (each with an entry ≥ 9 in modulus) | 4,240 / 0 | 0 |
| `kills.py` | Z₃₂₉, and Z₇ × Z₄₇ in other coordinates | 784 / 0 | 0 / 0 | 0 |
| notes, direct | Z₄₇ × Z₇ | 784 / 0 | 0 / 0 | 0 |
| notes, via Z₇ | Z₇ → Z₄₇ × Z₇ | 32 / 0 (83 jobs) | 0 / 0 | 0 |
| notes, via Z₄₇ | Z₄₇ → Z₄₇ × Z₇ | 204 / 0 (3 jobs) | 0 / 0 | 0 |

X̄ alone already has no solution, even without entry bounds: the kill needs only Lemma M(a) for X and the contracted equation on Z₇ × Z₄₇.

## Limits

- Not in Lean: Lemma M(a) (McFarland with n₁ = n for this H) is proved on paper and reviewed (R114), and the enumeration is Python (exact integers in `rlib` and in the brute-force check; `z329.py`'s character test is a floating-point filter only).
- One group: of the two abelian groups of order 4606 = 2·7²·47, the cyclic one is already No in Gordon's table (Lander Thm 4.27); this is the other.
- "Open" was read from the La Jolla data as fetched for R114 (2026-11-30); P2 should re-check the live table before printing (completeness-b item 32; a download, the user's call).
