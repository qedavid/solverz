# Report s07: Section 7, Multipliers

Output: `sections/new/multipliers.tex` (2026-12-02). Frozen text: `sections/descent.tex`, the multiplier part of the
opening (l. 8–19) and l. 127–460 (3,480 words by `wc -w`), and `drafts/fix/moved-from-descent.tex`. Numbers such as
"Corollary 7.2" are those of the new section; "Old no." is `build/main-pre-fix.pdf`.

Check tool, last run: `built: build/fix-multipliers/section.pdf, 10 pages, 4358 words, 0 overfull lines` (no finding of
the mechanical rules, no duplicate label). Pages read as PNG (70 dpi, all 10): displays fit, no overfull line, the
table fits. Undefined in the single-section build, all present in other files: `res:mcfarland`, `thm:mcfarland`,
`thm:contracted`, `eq:w`, `eq:complement`, `eq:complementquot`, `lem:contraction`, `res:turyn`, `rem:wilbrinkquot`,
`thm:ruleR`, `sec:setsfound`, `app:searches`, `app:technical`; the 14 citation keys are all in `refs.bib`.

Words (`scratch/s07w/count.py`): 4,358 in all. Of these the printed sets and their checks on the page: Table 1 163,
the statements of Propositions 7.4–7.7 403, their proofs 439, together 1,005. Rest 3,353, against a budget of about
2,800 (+20 per cent). By subsection: opening 112, 7.1 864, 7.2 1,126, 7.3 597, 7.4 861, 7.5 775.

Scripts (problem folder, `scratch/s07w/`): `verify.py` → `verify.out` (repository sets: Lean masks = `objects/`, the
group-ring equation, all multipliers up to sign); `printed.py` → `printed.out` (the sets as printed, and every fact the
text states about them: 53 checks, all ok); `explore.py` → `explore.out` (how the printed forms were found);
`count.py`. Each runs in under one second.

## 1. Items of `items-s07.md`

| Item | Mark | What was done |
|---|---|---|
| `review-decisions.md:7` St3 | applied | Definition of a multiplier, McFarland's theorem, M(n, e), W are referred to (Section 2.4), not repeated. The section opens with what does not hold and why. |
| `review-decisions.md:13` En3 | applied for 6.10/6.11 and 6.12/6.13 | One Result as published (Gordon–Schmidt Thm 3.1, read in `gs-survey.pdf` p. 10) with both new labels, then Corollaries `thm:exempt` and `thm:partial`. 6.7/6.8 is Section 2.4; the other pairs are other sections. |
| `review-decisions.md:14` En5 | applied | Propositions 7.4–7.7, each set printed; no Lean name. |
| `review-decisions.md:20` St5 | applied | This file is Section 7. |
| `structure-review.md:31` St3 | applied | As above. |
| `structure-review.md:32` St4 | not applicable | Introduction / Section 2. No reference to `sec:carryover` is left in this section. |
| `structure-review.md:33` St5 | applied | 7.1 Results that carry over · 7.2 Counterexamples to the First and Second Multiplier Theorems · 7.3 The multiplier −1 · 7.4 Multiplier theorems via G − D · 7.5 Orbit counting. |
| `structure-review.md:52` Hd4 | applied | No "What survives / What fails / The repair". |
| `structure-review.md:71` Mt8 | applied | Two sentences before Table `tab:nonmult`, two after Proposition 7.7; the numbers dropped are in part 3. |
| `structure-review.md:89` Ap4 | applied | No Lean name in the text; the names are in part 3. |
| `structure-review.md:105` En3 | applied | As `review-decisions.md:13`. Remarks 6.11, 6.13 are gone; their content is in the text after the Result and after Corollary 7.2. |
| `structure-review.md:106` En4 | applied for 6.20 | Theorem 7.10: s is the coefficient sum of D, the condition is n₁ > v − 2\|s\| + λ (part 5, point 5). 4.14, 8.8, 4.2, B.1, 7.3: other sections. |
| `structure-review.md:107` En5 | applied | |
| `structure-review.md:109` En7 | applied for 6.20, 6.21 | Headings "(a second multiplier theorem)", "(multipliers at a prime dividing v and n)"; the credit once, after the statement. |
| `structure-review.md:110` En8 | applied | "(forced cosets)"; no "rule Q". |
| `structure-review.md:129` Cv4 | not applicable | Front matter. |
| `structure-review.md:168` Cv23 | applied for this section | The failure is said once (opening); identity `eq:complement` is cited, not restated; "numerical multiplier" is not defined. The second definition (p. 39) is in `constructions.tex` (part 4). |
| `structure-review.md:176` Cv26 | applied | The two steps of a multiplier proof are told once, after Result 7.1, where the two alternatives of the published theorem need them; "The repair" no longer retells them. |
| `structure-review.md:183` Cv28 | applied in the text; caption open | "Multiplier up to sign" throughout. The caption of Table `tab:nonmult` is generated (part 4). |
| `structure-review.md:188` Cv33 | applied | No row number, object number, file or experiment name. |
| `structure-review.md:190` Cv35 | applied | "The analogue of … does not hold for signed difference sets"; "The analogue of the multiplier conjecture for signed difference sets is false". |
| `structure-review.md:197` Cv37 | open | Length: part 5, point 1. |
| `structure-review.md:225`, `:257` | applied | St5. |
| `structure-review.md:243` | Section 6 | |
| `source-check.md:198` G1 | applied (descent.tex 410–411) | "(cf. [gordon20, Lemma 1])" kept as cf.; the bare citation of Lander beside it is dropped (part 3). `technical.tex:541` is the appendix. |
| `source-check.md:203` G2 | applied | "Counts over pairs of orbits are Arasu's [arasu89], in general form [gordon20, Thm. 2]." |
| `completeness-decisions.md:8` WP1.6 | not applicable | `prop:ruleT` is in the appendix; no pointer to it from here (one closing pointer to `app:technical` only). |
| `completeness-decisions.md:59` WP2.8, `:73` R122 | applied | The paragraph after Corollary 7.3 (R122's sentence, in the guide's language: no "survives", no "not checked in Lean", no counts). Credit: McFarland's thesis via Leung–Ma–Schmidt Result 1.3 and §5, and Miller Thm 6; not Johnson. The bib key is `miller` (it exists; no `miller25` is needed). The thesis theorem number is not printed here. Not formalized: part 5, point 9. |
| `support-audit.md:11` | not applicable | Lean names left the text. |
| `support-audit.md:74`, `:75` | Sections 1/2 | For this section see `:204`. |
| `support-audit.md:182` | applied / moved | WP1.16: the M′ paragraph. WP1.13: Section 6. WP4.4 (Hall wording, Johnson's sharper form): the opening and 7.4 say that theorems with a size condition hold through G − D; Johnson's sentence is not in the section (part 5, point 10). |
| `support-audit.md:185` | not applicable | Table header. |
| `support-audit.md:187` | applied | The overview with "Ours are …" is replaced by the opening (part 3). |
| `support-audit.md:190`, `:193` | Section 6 | |
| `support-audit.md:198` | Section 2.4 | Counts of `thm:mcfarland`. |
| `support-audit.md:200`, `:531` | applied | Corollary 7.2. Arasu–Xiang is no longer cited (secondary only, never opened): part 3. |
| `support-audit.md:202`, `:523` | applied | Corollary 7.3. `mcfarland-thesis` is cited only for the rigidity theorem, with "see [Miller, Thm. 6]". |
| `support-audit.md:204` | applied | First and Second Multiplier Theorem and the conjecture are quoted from Gordon–Schmidt Results 1.1, 1.3 and Conjecture 1.2 (read). Hall–Ryser is cited without a theorem number; Lander Thm 5.3 is not cited (not on disk). |
| `support-audit.md:205`–`:207` | applied | Propositions 7.4–7.6. |
| `support-audit.md:208` | applied | "we did not find in print" removed (part 3); "We know no signed difference set with λ ≠ 0 and gcd(v, n) = 1 …" kept; the sentence on Corollary `thm:mcfarland` kept and checked (2, 7 ∉ M(196, 285); 2, 5 ∉ M(100, 217)). |
| `support-audit.md:209` | applied (Mt8); one part open | Two sentences. "No recorded Experiment for the counts" stays open (not a writer's job). |
| `support-audit.md:211` | applied, published form not checked | Johnsen's paper is not on disk; the frozen wording is kept (read by R110). |
| `support-audit.md:212` | applied | Proposition 7.7; Masselot's credit is in part 3. |
| `support-audit.md:213` | applied | Two sentences. |
| `support-audit.md:214` | applied | Proposition 7.8. |
| `support-audit.md:215`, `:525` | applied | McFarland–Ma 1990 is no longer cited (unverified entry, no record of reading); "is ours" removed; the arithmetic check kept. Ang–Ma Thm 2.5 read on disk (`scratch/r-credits3/pdf/am.pdf`). |
| `support-audit.md:216`, `:217` | applied | Lemma 7.9, Theorem 7.10. |
| `support-audit.md:218` | removed | Count and "this last step is ours": part 3. |
| `support-audit.md:219` | applied | "For the set of Proposition 7.5, v − 2s + λ = 160 exceeds n₁ = 49." |
| `support-audit.md:220` | applied | Miller Thm 7 (read); Arasu–Xiang dropped. |
| `support-audit.md:221`–`:223` | applied | Theorem 7.11, Remark 7.12, the sentence on Miller's condition. |
| `support-audit.md:224` | removed | Johnson's sentence: part 3 and part 5, point 10. |
| `support-audit.md:225` | removed | Count: part 3. |
| `support-audit.md:226` | applied | Proposition 7.14. |
| `support-audit.md:227`, `:519` | applied | BJL Lemma VI.5.4 (never opened) and the bare Lander citation are dropped; Gordon's (8) in Lemma 5.2 read on disk; the count is removed. |
| `support-audit.md:228` | applied | Proposition 7.15. |
| `support-audit.md:229` | applied | Example 7.16. The claim "the free elements are the 95 multiples of 5" is now checked by `printed.py`. |
| `support-audit.md:230` | applied | The paragraph on Arasu–Ma is kept, shorter, with "see" for Arasu–Ma 2001 (JSPI) Thm 2; "are ours" removed. |
| `support-audit.md:231` | applied | "The reach of …" is gone; one closing sentence points to `app:technical`. The Baumert sentence (WP1.2) is Section 6's. |
| `support-audit.md:388` | not applicable (Lean index) | Rows to add or change: part 4. |
| `support-audit.md:415` | not applicable | `eq:pcount` is the appendix's label; my identity has the label `eq:cosetcount`. |
| `support-audit.md:503` | applied | `prop:johnsensigned` and `rem:ramified` are printed without a dagger (formalized). |
| `b1-log.md:36` | applied | The comment `% C86` is not on `thm:exempt` (it has `% C25`). |
| `b1-log.md:68` | applied | Searches point to `Appendix~\ref{app:searches}` (once, after Corollary 7.3). The pointer from `thm:exempt` to `prop:ruleT` is not added. |

## 2. Statements

| Frozen | Old no. | Now | New no. | Change |
|---|---|---|---|---|
| `thm:exempt` (Result) | 6.10 | Result `res:exempt` = `res:partial` (one statement, two labels) + Corollary (self-conjugate primes), label kept | 7.1, 7.2 | Result: Gordon–Schmidt Thm 3.1 as published. Corollary: the frozen statement; "divides n to an even power" is "divides n exactly to an even power". A proof (7 lines) is new. |
| `rem:exempt` | 6.11 | running text after Corollary 7.2; label gone | - | Referenced only from `overview.py` l. 174 (and the frozen file). |
| `thm:partial` (Result) | 6.12 | Corollary (a partial multiplier theorem), label kept | 7.3 | Hypothesis `aa^(-1) = n + μH`; "t ≡ p^(f_p) (mod exp H) for every prime p ∣ n₁" is `t ∈ M(n₁, exp H)`; conditions (a), (b); "there is g with a(x) = a(tx − g)" is "t is a multiplier of a". A proof is new. |
| `rem:partial` | 6.13 | the proof of Corollary 7.3 and the paragraph after Result 7.1; label gone | - | Referenced only from `overview.py` l. 179. |
| McFarland's M-function form (R122) | - | running text after Corollary 7.3 | - | Part 5, point 9. |
| `ex:fmt` (Example) | 6.14 | Proposition, label kept, parts (a), (b); Table `tab:fmt` (new); proof | 7.4 | Sets printed. |
| `ex:smt` (Example) | 6.15 | Proposition, label kept; proof | 7.5 | Set printed by orbits; also states that 2 is not a multiplier up to sign (frozen: in `ex:multconj`). |
| `ex:multconj` (Example) | 6.16 | Proposition, label kept; proof | 7.6 | Set printed by orbits. |
| Table `tab:nonmult` | Table 2 | kept (`\input{build/existence-nonmult}`) | | Two sentences before it. |
| `ex:johnsen` (Example) | 6.17 | Proposition, label kept, parts (a), (b); proof | 7.7 | Sets printed as group-ring expressions. |
| `prop:johnsensigned` | 6.18 | Proposition (the multiplier −1), label kept | 7.8 | "D(x) = D(−x−g) for all x or D(x) = −D(−x−g) for all x" is "−1 is a multiplier up to sign of D" (D^(−1) = ±[g]D); "m divides v and s, that is, m ∣ gcd(v, s)" is "m ∣ gcd(v, s)". |
| `lem:pointmass` | 6.19 | Lemma, label kept, no name | 7.9 | Same statement; W is written out; "fixed by x ↦ tx" is "fixed by t". In the proof the step "μ′ ≥ 0" has its reason. |
| `thm:defectmult` | 6.20 | Theorem (a second multiplier theorem), label kept | 7.10 | Part 5, point 5. |
| `thm:ramified` | 6.21 | Theorem (multipliers at a prime dividing v and n), label kept | 7.11 | `aa^(-1) = n + μG`; "q a prime dividing n" (part 5, point 4). |
| `rem:ramified` | 6.22 | Remark, label kept | 7.12 | Lean names out; "v + λ − 2\|s\|" kept. |
| forced, free (run-in) | in 6.23, 6.24 | Definition `def:forced` (new) | 7.13 | Part 5, point 8. |
| `prop:ruleq` | 6.23 | Proposition (forced cosets), label kept | 7.14 | Part 5, point 7. |
| `prop:forced` | 6.24 | Proposition (forced zeros), label kept | 7.15 | Same statement; the Iverson brackets of the proof are a function ν. |
| the case (475,238,117) (running text) | after 6.24 | Example `ex:forced` (new) | 7.16 | Part 5, point 13. |
| "The reach of the descent and multiplier criteria" | unnumbered | one closing sentence | | Part 3. |
| `sec:multipliers` | 6.2 | label of the section | 7 | |
| `sec:orbits` | 6.3 | kept | 7.5 | |

New labels: `res:exempt`, `res:partial` (the same Result), `sec:carry`, `sec:fmtsmt`, `sec:minusone`,
`sec:viacomplement`, `tab:fmt`, `def:forced`, `ex:forced`, `eq:cosetcount`. Labels gone: `rem:exempt`, `rem:partial`.

No statement carries a dagger. Lean statements read for this: `IsSDS.exists_translate_fixed_contract_selfConj` and
`SelfConjEven` (`MultiplierSelfConj.lean`), `MF.exists_multiplier_of_partial` and `MF.PointMass`
(`MultiplierPartial.lean`), `General.pointmass`, `General.exists_multiplier_of_dvd_W` (`General/PointMass.lean`),
`IsSDS.exists_fixed_of_defect` (`MultiplierDefect.lean`), `RM.pow_dvd_cross_ram` (`MultiplierRam.lean`),
`General.pow_mul_pow_dvd_cross_ram`, `General.exists_fixed_of_ramified` (`General/RamifiedTwo.lean`),
`RuleQ.Forced`, `RuleQ.mul_le_unforced` (`RuleQ.lean`), `IndexQ.two_mul_le_forced` (`IndexQ.lean`),
`IndexQ.two_mul_le_forced_minus` (`IndexQSign.lean`), `IsSDS.dvd_card_mul_sub_sum`, `IsSDS.dvd_card_and_dvd_sum`
(`Multipliers/JohnsenSigned.lean`), `Multipliers/Basic.lean`, `N31752.lean`, `N21455.lean`, `N11602.lean`,
`CW91.lean`, `Johnsen.lean`. The second sentence of Theorem 7.11 (one prime, a signed difference set) has no theorem of
its own: it is `RM.pow_dvd_cross_ram` with `General.pointmass`, as in the frozen text.

## 2a. The printed sets, their source and the verification

| Printed | Source in the repository | Printed form |
|---|---|---|
| Prop. 7.4 (a), Table 1: (343,99,1) in Z₇ × Z₄₉ | Lean `SetRows.N31752` (`SetRows/Big/Part76.lean`) = `objects/O500.txt` | all 99 elements: per i ∈ Z₇ the j with +1 and with −1; the repository's set itself |
| Prop. 7.4 (b): (91,36,0) in Z₇ × Z₁₃ | Lean `Multipliers.CW91` (`cw7`, `cw13`, `sds`, `sds_eq_mul`) | the two factors A, B; D(i, j) = A(i)B(j) |
| Prop. 7.5: (285,213,17) in Z₂₈₅ | Lean `SetRows.N21455` (`SetRows/Big/Part58.lean`) = `objects/O448.txt` | 13 orbit representatives under x ↦ 17x; the printed D is the translate [190]D₀ of the repository's set D₀ (the translate with Σ D(x)x = 0) |
| Prop. 7.6: (217,112,12) in Z₂₁₇ | Lean `Answer.N11602` = `objects/O63.txt` | 6 orbit representatives under x ↦ 38x; the repository's set itself |
| Prop. 7.7 (a): (36,11,2) in Z₆ × Z₆ | Lean `Answer.N170` = `objects/O22.txt` | A + B − 3[(5,1)], A = ⟨(1,5)⟩, B = {5} × Z₆; the repository's set itself |
| Prop. 7.7 (b): (64,22,6) in Z₂² × Z₄² | Lean `Answer.N672` = `objects/O26.txt` | (1+[u₂])L₁ + (1+[u₁])L₂ + (1+[u₁+u₂])L₃ − 4; the repository's set itself |

`python scratch/s07w/printed.py` (problem folder), output `scratch/s07w/printed.out`:

```
ok   (a) the table is the repository's set O500 (Lean SetRows.N31752)
ok   (a) parameters (343, 99, 1)
ok   (a) s = 21
ok   (a) n = 98, 2 | n, 2 does not divide v, 2 > lambda, gcd(v, n) = 49
ok   (a) 2 is not a multiplier up to sign
ok   (a) the contraction b to Z_49 as stated in the proof
ok   (a) b and b^(2) are supported on the classes 3, 5, 6 modulo 7
ok   (a) only h = 0 (mod 7) maps the classes {3, 5, 6} to themselves
ok   (a) coefficients other than 0, 1: class 6 in b, class 5 in b^(2)
ok   (a) 2 is not a multiplier of b
ok   (b) A, B have parameters (7, 4, 0), (13, 9, 0)
ok   (b) parameters (91, 36, 0), s = 6, gcd(v, n) = 1
ok   (b) neither 2 nor 3 is a multiplier up to sign
ok   (b) A^(2) = A
ok   (b) B^(3) = [12] B
ok   (b) contractions of D: 3A on Z_7 and 2B on Z_13
ok   (b) zeros of A: {3, 5, 6}; of A^(3): {1, 2, 4}
ok   (b) {1, 2, 4} is not a translate of {3, 5, 6}
ok   (b) zeros of B: {6, 8, 11, 12}; of B^(2): {3, 9, 11, 12}
ok   (b) {3, 9, 11, 12} is not a translate of {6, 8, 11, 12}
ok   (b) each of the two zero sets of B, B^(2) has exactly one pair {x, x + 1}: {11, 12}
ok   (b) {3, 5, 6} + g contains {1, 2} only for g = 3, and {3, 5, 6} + 3 = {1, 2, 6}
ok   SMT: the printed set is the translate [190] D0 of the repository's set O448 (Lean SetRows.N21455)
ok   SMT: parameters (285, 213, 17), s = 71
ok   SMT: n = 196 = 2^2 7^2 prime to v, n1 = 49 > lambda = 17
ok   SMT: 7 in M(49, 285)
ok   SMT: 17 has order 36 modulo 285, and 16 is prime to 285
ok   SMT: D^(17) = D
ok   SMT: D(1) = 1, D(7) = -1, D(2) = 0
ok   SMT: neither 7 nor 2 is a multiplier up to sign
ok   SMT: 2, 7 not in M(196, 285)
ok   SMT: v - 2s + lambda = 160 > 49
     orbit sizes: plus [1, 36, 36, 18, 36, 9, 2, 4] minus [18, 36, 4, 9, 4]
ok   MC: the printed set is the repository's set O63 (Lean Answer.N11602)
ok   MC: parameters (217, 112, 12), s = 52
ok   MC: n = 100 prime to v
ok   MC: 38 has order 30 modulo 217
ok   MC: 5 = 38^5 (mod 217), and 4 is prime to 217
ok   MC: D^(5) = D
ok   MC: 5 is a multiplier, 2 is not a multiplier up to sign
ok   MC: D(3) = -1, D(6) = 1
ok   MC: 2, 5 not in M(100, 217)
     orbit sizes: plus [1, 30, 30, 15, 6] minus [30]
ok   J(a): A + B - 3[(5,1)] is the repository's set O22 (Lean Answer.N170)
ok   J(a): parameters (36, 11, 2), s = 9
ok   J(a): D^(-1) = [(2,4)] D
ok   J(a): n = 9, gcd(v, k, lambda) = 1, 2^s1 = 4 < 11/2 + 1, gcd(v, s) = 9
ok   J(b): the printed element is the repository's set O26 (Lean Answer.N672)
ok   J(b): parameters (64, 22, 6), s = 20
ok   J(b): D^(-1) = D
ok   J(b): n = 16, gcd(v, k, lambda) = 2, 2^s1 = 16 >= 22/6 + 1, gcd(v, s) = 4
ok   Ex: n = 121, s^2 = k + lambda (v - 1), gcd(v, n) = 1
ok   Ex: M(121, 475) modulo 475 has 15 elements, all = 1 (mod 5)
ok   Ex: the free elements at p0 = 95 are the 95 multiples of 5
ok   Ex: F + 3 (k - |s|) = 101 < 242 = 2n, 4F = 380 >= 242
all checks passed
```

"Parameters" is the full group-ring equation (every shift), "not a multiplier up to sign" is the test of both signs
and every g. `python scratch/s07w/verify.py`, output `scratch/s07w/verify.out` (the lists of elements left out here):

```
A: Lean SetRows.N31752 = objects/O500.txt (C7xC49 (343,99,1)): True
A: group (7, 49), (v, k, lambda) = (343, 99, 1), n = 98, s = 21, s^2 = k + lambda (v - 1): True, gcd(v, n) = 49, plus 60, minus 39
  t = 2: D^(t) = sign [g] D for (sign, g) in []
  multipliers modulo 49: [1]
  multipliers up to sign only: []
CW(7,4): group (7,), (v, k, lambda) = (7, 4, 0), n = 4, s = 2, … t = 2: … [(1, (0,))]; multipliers modulo 7: [1, 2, 4]
CW(13,9): group (13,), (v, k, lambda) = (13, 9, 0), n = 9, s = 3, … t = 3: … [(1, (12,))]; multipliers modulo 13: [1, 3, 9]
CW(91,36): Lean masks = product of the two factors: True
CW(91,36): group (7, 13), (v, k, lambda) = (91, 36, 0), n = 36, s = 6, s^2 = k + lambda (v - 1): True, gcd(v, n) = 1, plus 21, minus 15
  t = 2: D^(t) = sign [g] D for (sign, g) in []
  t = 3: D^(t) = sign [g] D for (sign, g) in []
  multipliers modulo 91: [1, 9, 16, 22, 29, 53, 74, 79, 81]
  multipliers up to sign only: []
B: Lean SetRows.N21455 = objects/O448.txt (C285 (285,213,17)): True
B: group (285,), (v, k, lambda) = (285, 213, 17), n = 196, s = 71, s^2 = k + lambda (v - 1): True, gcd(v, n) = 1, plus 142, minus 71
  t = 2: D^(t) = sign [g] D for (sign, g) in []
  t = 7: D^(t) = sign [g] D for (sign, g) in []
  multipliers modulo 285: [1, 4, 16, 17, 23, 47, 49, 61, 62, 64, 68, 77, 83, 92, 106, 121, 137, 139, 158, 169, 182, 188, 196, 197, 199, 214, 218, 226, 229, 233, 244, 248, 256, 263, 271, 272]
  multipliers up to sign only: []
C: Lean Answer.N11602 = objects/O63.txt (C217 (217,112,12)): True
C: group (217,), (v, k, lambda) = (217, 112, 12), n = 100, s = 52, s^2 = k + lambda (v - 1): True, gcd(v, n) = 1, plus 82, minus 30
  t = 2: D^(t) = sign [g] D for (sign, g) in []
  t = 5: D^(t) = sign [g] D for (sign, g) in [(1, (0,))]
  multipliers modulo 217: [1, 5, 8, 9, 25, 38, 40, 45, 51, 59, 64, 72, 78, 81, 82, 87, 97, 103, 125, 132, 142, 143, 173, 188, 190, 191, 193, 200, 202, 214]
  multipliers up to sign only: []
J1: Lean Answer.N170 = objects/O22.txt (C6xC6 (36,11,2)): True
J1: group (6, 6), (v, k, lambda) = (36, 11, 2), n = 9, s = 9, s^2 = k + lambda (v - 1): True, gcd(v, n) = 9, plus 10, minus 1
  t = -1: D^(t) = sign [g] D for (sign, g) in [(1, (2, 4))]
  n = 9 = 3^2: True; gcd(v, k, lambda) = 1; elements with 2x = 0: 4; k / lambda + 1 = 11/2 + 1; 2^s1 * lambda >= k + lambda: False; gcd(v, s) = 9
J2: Lean Answer.N672 = objects/O26.txt (C2xC2xC4xC4 (64,22,6)): True
J2: group (2, 2, 4, 4), (v, k, lambda) = (64, 22, 6), n = 16, s = 20, s^2 = k + lambda (v - 1): True, gcd(v, n) = 16, plus 21, minus 1
  t = -1: D^(t) = sign [g] D for (sign, g) in [(1, (0, 0, 0, 0))]
  n = 16 = 4^2: True; gcd(v, k, lambda) = 2; elements with 2x = 0: 16; k / lambda + 1 = 22/6 + 1; 2^s1 * lambda >= k + lambda: True; gcd(v, s) = 4
```

The objects of the three rows of Table `tab:nonmult` are these same sets (`data/existence/prime_detail.tsv`: O500, O448,
O63).

## 2b. Published statements quoted, and where they were read

| In the section | Source and place read | Form |
|---|---|---|
| Result 7.1 | Gordon–Schmidt, `scratch/r-theoremA/lit/gs-survey.pdf`, p. 10 (Theorem 3.1), read as page image (the `.txt` has lost its Greek letters); M(m, b): pp. 9–10 (§2.3) | as published; notation changed (exp G for v*, p for u, gcd for (·,·), additive group); "abelian group G of exponent v*" is "abelian group G", with exp G in the congruence |
| the two steps of its proof, the bound −λ/N | same file, pp. 11–14: (9)–(14); "all coefficients of D^(t)D^(−1) are nonnegative"; (18) a₀ ≥ −λ, and ord_q(p) > ⌊k/N⌋ = n/N + λ/N | described, not quoted |
| Leung–Ma–Schmidt Thm 1.4 = second alternative for gcd(v, n₁) = 1 | `scratch/r-mcfarland/lit/schmidt-multipliers.pdf`, p. 3 (page image) | cited |
| McFarland's theorem in general form; M′ | same file, p. 3 (Result 1.3, "McFarland [9, Thm. 6, p. 68]") and §5 (`schmidt.txt` l. 685–697) | cited; M′ is not written out |
| McFarland's rigidity theorem | Miller, `scratch/r-mcfarland/lit/miller.txt` l. 431–433 (Theorem 6): "Let G be a finite abelian group and n ≥ 1 an integer such that gcd(M(n), \|G\|) = 1. Then the only solutions to XX^(−1) = n² for X ∈ Z[G] are the trivial ones." | paraphrased with "see" |
| Second Multiplier Theorem | Gordon–Schmidt Result 1.3 (`gs-survey.pdf` p. 3); also Leung–Ma–Schmidt Result 1.2 (p. 2) | in the text, in our notation (t ∈ M(n₁, exp G)); "prime to v" added |
| First Multiplier Theorem | Gordon–Schmidt Result 1.1 (p. 2) | in the text |
| multiplier conjecture | Gordon–Schmidt Conjecture 1.2 (p. 2) | in the text |
| self-conjugate primes: unramified, fixed by complex conjugation | Gordon–Schmidt Results 2.2, 2.3 (`gs-survey.txt` l. 215–290) | "see" |
| Miller Thm 7 | `miller.txt` l. 510–524 | described (primes dividing v and n; the condition n₁/gcd(n₁, v) > λ) |
| Ang–Ma Thm 2.5 | `scratch/r-credits3/pdf/am.pdf` (Theorem 2.5: "If there exists an SW(G, m²), then n must be divisible by 2m") | frozen wording kept ("for m ≥ 2") |
| Gordon, (8) in Lemma 5.2; §5 | `reviews/R66/lit/gordon2212.txt` l. 371–385 | cited |
| \|D ∩ K\| ≥ n | Miller, proof of Theorem 1 (`miller.txt` l. 185–215) | "see" |

Published form not checked (source not on disk; frozen wording kept): Johnsen 1964 (Thms 3.1, 3.4, 3.5, Cor. 3.6; read
by R110); Hall–Ryser 1951 (cited beside Gordon–Schmidt Result 1.1, no theorem number); Arasu–Seberry Cor. 1 (R102);
Arasu–Ma 2001 Prop. 2.3 (R111) and Arasu–Ma 2001 (JSPI) Thm 2 (secondary, "see"); Gordon 2020 Lemma 1 and Thm 2 (R114);
Arasu 1989; Arasu–Gordon–Zhang §2; McFarland's thesis (through Leung–Ma–Schmidt and Miller).

## 3. Removed from the text, not to be lost

### Credits to non-archival sources (for the Introduction's related work and the sources table)

- `ex:johnsen`, on the set with parameters (36,11,2) in Z₆ × Z₆: "(a set for this case was first posted in Masselot's
  census~\cite{masselot})".
- After `rem:ramified` (l. 376–378): "Johnson~\cite{johnson-sds} sharpens the size condition of Lemma~\ref{lem:pointmass}
  to $n_1>\lambda+\min(k,v-s)-s$, which is at most $\mu'$, by counting the negative products in $D$ itself, and states
  the resulting signed form of~\cite[Thm.~3.1]{gordon-schmidt}; this is not checked in Lean." See part 5, point 10.
- Bib keys `masselot`, `johnson-sds` are no longer cited from this section.

### Novelty and "ours" sentences

- Opening (l. 9–19): "The multiplier theorems are where the line of Section~\ref{sec:carryover} is drawn: McFarland's
  theorem is a character argument and survives (Corollary thm:mcfarland); Hall's First and Second Multiplier Theorems,
  the multiplier conjecture and two of Johnsen's restrictions on −1 as a multiplier use nonnegative coefficients and
  fail, each on an explicit set (Examples ex:fmt–ex:johnsen); and what returns does so through G − D, at the cost μ′
  of (2.3). The published results are stated as Results. Ours are … the signed Johnsen condition (Proposition
  prop:johnsensigned), the point-mass lemma with the second multiplier theorem on G − D and the divisibility at a
  ramified prime (Lemma lem:pointmass, Theorems thm:defectmult and thm:ramified), rule Q (Proposition prop:ruleq) and
  the forced zeros (Proposition prop:forced). Table tab:reach, in Appendix app:reach, gives the cases each criterion
  settles and its reach."
- After the examples (l. 226–227): "The matrix CW(91,36) is Arasu and Seberry's; that 2 and 3 are not multipliers of
  it, and the examples with λ ≠ 0, we did not find in print."
- After `prop:johnsensigned` (l. 290): "The condition for every λ, with −1 a multiplier up to translation and sign, is
  ours."
- After `thm:defectmult` (l. 337–339): "On a fibre of a subgroup fixed by t, the Walsh transform over the 2-part and
  Parseval then leave no admissible fibre data in \zrows{Z54} cases (Section sec:method); this last step is ours."
- End of 6.3 (l. 447–448): "The two bounds of Proposition prop:forced, for a signed difference set fixed by any set of
  multipliers and at any shift, are ours."

### Counts (for the family table and the criteria table)

- `thm:exempt`: "settles \zrows{Z31} cases" (26).
- `thm:partial`: "With a search over the candidates for the fixed translate (Section sec:method), … settles
  \zrows{Z52} cases" (31).
- `thm:defectmult` with the Walsh/Parseval step: \zrows{Z54} (11).
- `thm:ramified` and `rem:ramified` "with an exhaustion over the orbits of t (Section sec:method), settle \zrows{Z53}
  cases" (10).
- `prop:ruleq`: "Refined by exact coset counts and a dynamic programme (Section sec:method), it settles \zrows{Z57}
  cases" (148).
- `prop:forced`: "The two tests settle \zrows{Z102} and \zrows{Z103} cases" (62, 23).
- The paragraph before Table `tab:nonmult`, numbers no longer printed: \exMultTests (43 primes tested);
  \exMultFailCoprime (2; the list macro is printed); \exFMTPop (4 sets with such a prime p > |λ|); "The failures are at
  p = 2 in \exMultTwoFail{} of \exMultTwoTests{} tests (12 of 17) (in \exMultTwoSupport{} (3) of them 2 still maps the
  support to a translate, and only the signs disagree), and at odd p in \exMultOddFail{} of \exMultOddTests{} (1 of
  26). All \exCoprime{} (19) of our sets with gcd(v, n) = 1 agree with Corollary thm:mcfarland, a check of the
  computation." Kept: \exStored (479), \exMultPop (40), \exMultFail (12), \exMultFailCoprimeList, \exFMTFailList.
- The paragraph after `ex:johnsen`: \exJohnsenParity (60) is no longer printed as a number ("All of them"). Kept:
  \exStored, \exMinusOne (60), \exMinusOneIdentity (16), \exJohnsenGcd (49), \exJohnsenRank (10). Dropped words: "where
  −1 is the identity", "(computed; not checked in Lean)".

### Lean facts (for the index)

- "For each t that they show not to be a multiplier, Lean also proves that no g ∈ G has D(x) = −D(tx − g) for all x"
  (`not_exists_neg_two`, `not_exists_neg_three`, `not_exists_neg_seven`). In the text this is now the remark that
  D^(t) = −[g]D forces s = 0.
- `ex:fmt`: `SetRows.N31752.isSDS`, `Multipliers.N31752.not_isMultiplier_two`, `.not_exists_neg_two`; namespace
  `Multipliers.CW91`: `isSDS`, `sds_eq_mul`, `isSDS_cw7`, `isSDS_cw13`, `not_isMultiplier_two`,
  `not_isMultiplier_three`, `not_exists_neg_two`, `not_exists_neg_three`, `isMultiplier_two_cw7`,
  `isMultiplier_three_cw13`.
- `ex:smt`: `SetRows.N21455.isSDS`, `Multipliers.N21455.not_isMultiplier_seven`, `.not_exists_neg_seven`,
  `.not_isMultiplier_two`, `.not_exists_neg_two`. The Lean set is D₀ = [95]D for the printed D.
- `ex:multconj`: `Answer.N11602.isSDS`, `Multipliers.N11602.isMultiplier_five`, `.not_isMultiplier_two`,
  `.not_exists_neg_two`.
- `ex:johnsen`: `Answer.N170.isSDS`, `Multipliers.Johnsen.N170.counterexample`, `.hypotheses`, `.exists_neg`;
  `Answer.N672.isSDS`, `Multipliers.Johnsen.N672.counterexample`, `.hypotheses`.
- `prop:johnsensigned`: `IsSDS.dvd_card_mul_sub_sum`, `IsSDS.dvd_card_and_dvd_sum`.
- `lem:pointmass`: `General.pointmass`, `General.exists_multiplier_of_dvd_W`. `rem:ramified`:
  `General.pow_mul_pow_dvd_cross_ram`, `General.exists_fixed_of_ramified`.
- `prop:forced`: `IndexQ.two_mul_le_forced`, `IndexQ.two_mul_le_forced_minus`; the tests
  `IndexQ.not_hasSDS_of_forcedRow`, `IndexQ.not_hasSDS_of_forcedSignRow`. `ex:forced`:
  `IndexQSignRows.n63314_not_hasSDS`.
- "In the following examples the sets are those of the Lean theorems named, and they are in the repository."

### Citations dropped (source never opened, or no locator)

- Arasu–Xiang (`arasu-xiang`): heading of `thm:exempt` and of `rem:exempt`; "for λ = 0 a version is due to Arasu and
  Xiang" before `thm:ramified`.
- McFarland–Ma (`mcfarland-ma90`): "see also McFarland and Ma" after `prop:johnsensigned`.
- BJL (`bjl`, Lemma VI.5.4): beside Gordon's (8). Gordon's text itself points to it.
- Lander (`lander`): "cf. Lander" in the opening of orbit counting (no locator); "in its abelian form [Lander,
  Thm. 5.3]" for the First Multiplier Theorem.
- `mcfarland-thesis` in the heading of `thm:partial`; "[Hall–Ryser, Thm. 3.1]": the key stays, the theorem number goes.

### Text for other places

- "The reach of the descent and multiplier criteria" (l. 451–459), the multiplier part: "On the orbits of a multiplier,
  as certificate templates: fibre residues (Proposition prop:fibreres), the cross-link to the fixed subgroup
  (Proposition prop:crosslink), orbit fibres (Proposition prop:orbitfibres), the quadratic period pair (Theorem
  thm:periodpair), and the split search at an involution (Proposition prop:splitsearch)." (The field-descent part:
  confinement, integer channels, is Section 6's.)
- `thm:exempt` could point to the exemption sentence of `prop:ruleT` (b1-log); not added.

## 4. Bibliography, labels, edits in files I may not touch

- `refs.bib`: no new entry. No longer cited from this section: `arasu-xiang`, `mcfarland-ma90`, `bjl`, `lander`,
  `johnson-sds`, `masselot` (check whether another section still cites them).
- `main.tex`: `\input{sections/descent}` becomes the two files `fielddescent` and `multipliers`.
- `existence.py` l. 400 (the generated caption of Table `tab:nonmult`): "Our sets with a prime p ∣ n, p ∤ v, that is not
  a numerical multiplier (computed)." must lose "numerical multiplier" (Cv28) and "(computed)" (Cv13), e.g. "The signed
  difference sets of Section 8.5 with a prime p ∣ n, p ∤ v, that is not a multiplier up to sign; p lists these primes."
  Its comment "Lean checks the sets of Examples fmt, smt, multconj" says Examples. The text now relies on
  `\exMultFailCoprimeList` and `\exFMTFailList` naming exactly the sets of Propositions 7.5, 7.6 and 7.4 (a) (true at
  the current data: O448, O63, O500).
- `sections/constructions.tex` l. 366–370: defines "numerical multiplier" again and says "The counts for the multiplier
  theorems and for the multiplier −1 are in Section sec:multipliers" (still true).
- `sections/problems.tex` l. 31: "The ``Theorem A'' of [johnson-sds] (Section sec:multipliers)": this section no
  longer mentions it (part 5, point 10).
- `sections/primeonce.tex` l. 247–251 ("Compare also Theorem thm:ramified"): still right.
- `sections/data.tex` l. 30–32: "Result~\ref{thm:partial}" is a Corollary; "Rule Q" as a row name.
- `sections/technical.tex`: l. 454 (Proposition `prop:ruleq`), l. 540 ("the fixed set of Theorem thm:defectmult"),
  l. 639, 663 (`prop:forced`), l. 773 ("as at the end of the proof of Lemma lem:pointmass") stay valid. Its `eq:pcount`
  is the same identity as my `eq:cosetcount`; the appendix can refer to (7.1) instead.
- `appendix.py` / `sections/appendix.tex` (Lean index): kind words "Corollary" for `thm:exempt`, `thm:partial`,
  "Proposition" for `ex:fmt`, `ex:smt`, `ex:multconj`, `ex:johnsen`; new rows `ex:forced`
  (`IndexQSignRows.n63314_not_hasSDS`), `rem:ramified` (its two names now stand under `thm:ramified`); `ex:smt` also
  rests on `Multipliers.N21455.not_isMultiplier_two` and `.not_exists_neg_two`; `ex:fmt` on the `CW91` names of part 3;
  a note that the set of Proposition 7.5 is printed as a translate of the Lean set.
- `overview.py`: l. 174, 179 use the labels `rem:exempt`, `rem:partial` (gone; the published form is `res:exempt` /
  `res:partial`); names "Rule Q", "point-mass lemma", "Hall's … Theorem" items on `ex:…` (now Propositions).
- `drafts/fix-map.tsv`: `rem:exempt`, `rem:partial` → text; `rem:ramified` stays a Remark; new labels as in part 2.

## 5. Points of judgment and doubts

1. **Length.** 4,358 words, 3,353 without the printed sets and their proofs, budget about 2,800. The excess is the
   Result as published (87), the proofs of Corollaries 7.2 and 7.3, which the frozen Results did not have (182), the
   M′ paragraph (125), Definition 7.13 (43) and the two-step paragraph after Result 7.1 (115). What could go, in the
   order I would take it: (i) the hand proofs of Propositions 7.4 (b) and 7.7 ("a direct computation" instead; −200);
   (ii) the paragraph on Arasu–Ma at the end of 7.5 (−130, to the Introduction or out); (iii) Example 7.16 (−66);
   (iv) Remark 7.12 (−81, to the appendix); (v) the M′ paragraph (−125).
2. **One Result for two pairs.** Gordon–Schmidt's Theorem 3.1 is quoted once and carries both new labels
   (`\label{res:partial}\label{res:exempt}`). It contains the exemption at self-conjugate primes (its clause (ii), with
   n₁ = n: M(1, b) = 1) and the partial theorem, and its first alternative is the First and Second Multiplier Theorem,
   which 7.2 then needs no Result for. If two Results are wanted, the second is Leung–Ma–Schmidt Thm 1.4 (read, p. 3).
3. **Proofs of the counterexamples are new.** The frozen examples pointed to Lean. Each Proposition now has a proof
   that a reader can follow from the page, apart from the equation DD^(−1) = n + λG of the three large sets ("a direct
   computation"): 7.4 (a) by the contraction to Z₄₉; 7.4 (b) by the zero sets of the two factors; 7.5, 7.6 by the
   multiplier that fixes the set (g = 0 is forced, then one coefficient decides); 7.7 by a group-ring computation.
   All steps are checked by `printed.py`. This goes beyond the frozen text.
4. **Theorem 7.11: "q a prime dividing n".** The frozen statement has "n = q^E n′ with q ∤ n′" and concludes with
   q^(E−1), which for E = 0 is not an integer (Lean: natural subtraction, q^0). I wrote "Let q be a prime dividing n",
   so E ≥ 1. This is a special case of the formalized statement, not a generalization.
5. **Theorem 7.10 (En4).** Frozen: "let s be an integer with s² = k + λ(v − 1) … If n₁ > v − 2s + λ". Printed: D with
   coefficient sum s, "If n₁ > v − 2|s| + λ". The two are equivalent (the Lean s is ±s_D, and the condition for |s_D| is
   the weaker one). The conclusion is the frozen one (G has a signed difference set with these parameters fixed by t),
   not "a translate of D", which Lean's statement does not say (the proof gives a translate of D or of −D).
6. **Corollary 7.2 keeps the parity hypothesis, although the proof I give does not use it.** With Turyn's result
   (Result `res:turyn`) on |χ(W)|² = n², p^i divides χ(W) for any exponent i, as in Gordon–Schmidt's proof. The text
   says so ("which this proof does not use") and that it holds automatically for H ≠ 0. Dropping the hypothesis from
   the statement would make it more general than the Lean statement.
7. **Proposition 7.14: hypothesis.** Frozen: "Let D be fixed by a set M of multipliers". Printed: "T a finite set of
   integers with D(tx) = D(x) for all t ∈ T and x ∈ G", the hypothesis of Proposition 7.15 and of the Lean statement
   (`RuleQ.lean` l. 122–127: a list `us` with `D (u • x) = D x`, no coprimality). M is renamed T (M is taken by M(n, e)).
8. **Definition 7.13.** "Free at g" (frozen: free, for the shift p₀) and "forced along ⟨g⟩" = free at no element of
   ⟨g⟩ (frozen: every x + ig equals tx for some t ∈ M; Lean `RuleQ.Forced`, i from 0). One definition for both terms.
9. **The M′ paragraph is not formalized and is running text.** It combines Corollary 7.3 (formalized) with McFarland's
   rigidity theorem (cited). There is no dagger environment for running text; if it should carry one, it becomes a
   `corollaryd`.
10. **Johnson's "Theorem A" is not in the section.** The frozen sentence cites a Zenodo dataset; the guide keeps such
    sources out of the theory sections, and my work order does not name it. But `completeness-decisions.md:92` decides
    "a full §6 remark" (R120 §7's draft, the four conditional cases N31416, N9542, N33766, N33768 of E35, not counted),
    the order of s06 passes it to "the multiplier section", s06's report says it is not written there, and
    `problems.tex` l. 31 points to this section for it. Needs a decision. If it is to stand, its place is after
    Remark 7.12; R120 §7's text in the new notation:
    "\begin{remark} The lower bound $-\mu'$ for the coefficients of $W$ in Lemma~\ref{lem:pointmass} can be sharpened by
    counting in $D$ itself: at most $k-s$ of the products in $\sum_yD^{(t)}(y+x)D(y)$ are $-1$, so
    $W\ge-\beta G$ with $\beta = \lambda+\min(k,v-s)-s$. With the first step of Result~\ref{res:partial} this gives
    that result for signed difference sets with $\beta$ in place of $\lambda$ in its first alternative
    (Johnson~\cite{johnson-sds}). \end{remark}" It would be a statement that is not formalized (R120: informal proof
    in the dataset; SURVIVES).
11. **The set of Proposition 7.5 is a translate of the Lean set.** D = [190]D₀, where D₀ is `SetRows.N21455` /
    `objects/O448.txt`; D is the translate fixed by its multipliers, which makes 13 orbit representatives instead of
    213 elements. Translates have the same parameters and multipliers (Result `lem:translate`), and `printed.py`
    checks the printed D directly. If the printed set must be the Lean set itself, the statement can read
    "D = [95](P − N)".
12. **"All sets of this section have s ≠ 0, so for them a multiplier up to sign is a multiplier."** This replaces the
    frozen sentence on the Lean theorems `not_exists_neg_*`. The Propositions still say "not a multiplier up to sign".
13. **Example 7.16 is new as an Example** (frozen: running text). It states the nonexistence for (475,238,117) in
    Z₄₇₅, which the frozen sentence implies and `IndexQSignRows.n63314_not_hasSDS` proves. T is "the integers
    0 < t < exp G in M(n, exp G) prime to v" so that it is finite, as Proposition 7.15 asks.
14. **Second Multiplier Theorem in 7.2.** Printed with "every t ∈ M(n₁, exp G) prime to v"; the published statement
    has "an integer f_u" and no coprimality of t (it follows for n₁ > 1).
15. **Proof of Lemma 7.9.** The frozen proof writes "X^(t)X^(−1) = … by (2.3)"; (2.3) is the equation for
    XX^(−1). The printed proof gets the identity from GD^(t) = sG = GD^(−1) and uses (2.3) only for μ′ ≥ 0 (a coefficient
    of XX^(−1)). Same mathematics.
16. **Lemma 7.9 has no name** ("the point-mass lemma" is a coined name used by `overview.py` and nowhere in the new
    text). Theorem 7.10 is "(a second multiplier theorem)", without "on G − D".
17. **Johnsen's theorems.** The paragraph keeps the frozen wording; the sentence "For signed difference sets the last
    two fail" is now the Proposition; "Johnsen's proofs of these two conditions count with nonnegative coefficients"
    moved before it.
18. **Pointer to Remark `rem:wilbrinkquot`** (allowed by the order): one sentence after Corollary 7.2.
