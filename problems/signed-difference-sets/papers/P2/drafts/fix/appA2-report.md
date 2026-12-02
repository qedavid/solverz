# Report appA2: Appendix A, part 2 (A.4 Field descent, A.5 Multipliers, A.6 Combining several quotients)

Output: `sections/new/technical-2.tex` (frozen: `sections/technical.tex` lines 418–996 at the start of the work; the
main session has since put part 1 into that file, so the frozen part 2 now stands at its lines 448–1026). Check tool,
last run: `built: build/fix-technical-2/section.pdf, 13 pages, 6286 words, 0 overfull lines` (no rule hits, no
duplicate labels). The frozen part by the same count: 6,341 words (not 6,100). Budget 4,400: **not met, 1,886 over**;
part 5, point 1 says why and what would go next, in order. Pages looked at (`pdftoppm -r 50`, pages 7, 9 and 11 of
13, the densest; the others not): displays fit, the dagger prints. Scripts: `scratch/appA2w/check_formulas.py` (converted formulas: `eq:pcount`, the split
search, the group-ring form of `prop:ruleT`, the identity of `prop:join8`(b), the constant of `prop:ruleD`, the term
inequality of `prop:amnoncyclic`(a), the term of `thm:intchannel`; all pass), `wc_blocks.py`, `edit1.py` with
`pairs1.txt` (my edit helper).

## 1. Items

### `drafts/fix/items-appA.md` (by source line; items of part 1 are marked "part 1")

| Item | Mark |
|---|---|
| review-decisions:12, structure-review:104 (En2) | applied: no "proved on paper", no "not in Lean"; part 2 had no "Remark (proved on paper)"; `rem:leungschmidtAB` lost "Neither theorem … is in Lean" (part 3) |
| structure-review:13, :86, :87 | not applicable (sizes, order of appendices) |
| structure-review:50 (Hd2) | applied: `\subsubsection*` heads are `\paragraph`; "Field descent and multipliers" is split into A.4 and A.5 |
| structure-review:73 (Mt10), :74 (Mt11) | part 1 |
| structure-review:106 (En4) | applied: `prop:splitsearch` no longer "Let D … then D does not exist"; statements about a given D are in the form "then there are …" (part 5, point 3); "s' with s'² = k + λ(v−1)" only where no set is given |
| structure-review:110 (En8) | applied: "line signs" (was "line signs; rule D"), "no channel on Z_p × Z_r" (was "…; rule T") |
| structure-review:114 (En12) | applied: settings (L), (C), (J) named once; "in the setting (M)" |
| structure-review:167 (Cv22) | applied: two pointers to `app:searches` (split search, centre dichotomy) |
| structure-review:177 (Cv27) | applied: "a case dies", "the box", "complete list", "case file", "rule" gone; defined: coordinate quotient, line sums, admissible, feasible; "channel" as in Definition `def:channel`; "spike" survives only in the name of `prop:spike` |
| source-check:64, :224, :256, :277 | part 1 |
| source-check:124 (A3) | the ALMNR sentence left the text: the Type II construction is credited at Theorem `thm:doubling` (`constructions.tex` l. 260); part 3 |
| source-check:198 (G1) | kept as "cf. [gordon20, Lemma 1]" at `eq:orbitsum` (the optional "and (1)" not added) |
| completeness-decisions:7 | part 1 |
| completeness-decisions:8, support-audit:596 (WP1.6) | applied: the exemption sentence follows `prop:ruleT`, with both credits; the move of the index row is `appendix.py` (part 4) |
| support-audit:50 | not applicable (Introduction); per-case statements of part 2: `ex:twist`, Z_140 with n = 121 |
| support-audit:388 | other file (index rows) |
| support-audit:398, :401, :403–:413, :419–:424, :436 | information or part 1 |
| support-audit:414, :498 (`rem:leungschmidtAB`) | applied: Remark, label kept, shortened; the unlisted derivation "p² ∤ F(p²w, n) follows from such a t" removed (part 3) |
| support-audit:416 (`thm:confinement`), :418 (`thm:dichotomy`) | kept |
| support-audit:417 (`prop:splitsearch`) | kept; the Z_140 example kept in the new form (S = 4 Z_140 for ψ(b,a) = 20b + 28a) |
| support-audit:426 (fixed-subgroup congruences) | kept as the opening of A.5 (`eq:orbitsum` and one sentence); still unnumbered |
| support-audit:427 (`prop:fibreres`, `prop:crosslink`, `prop:orbitfibres`) | kept; the credits to Tan, AGZ and Gordon stand at Theorem `thm:rigid` and in Section 7.5 and are not repeated |
| support-audit:428, :538 (`thm:periodpair`) | kept; "goes back to Mann; see [baumert]" |
| support-audit:429 (`prop:levels`, `thm:intchannel`) | kept |
| support-audit:430 (`thm:z3z3`) | kept; the He–Wu credit is at Result `lem:contraction` |
| support-audit:431 (`prop:ownership`, `prop:ruleD`) | kept |
| support-audit:432 (`prop:ruleT`) | kept, with the WP1.6 sentence |
| support-audit:433, :534 (joins) | kept; Tan 2026 Thm 4.3 cited; Schmidt–Smith and ALMNR no longer cited here |
| support-audit:434 (`prop:twoadic`) | kept; "which we observe but do not prove" removed (part 3) |
| support-audit:435 (`prop:spike`) | the citation slip is gone with the sentence; the proof cites Corollary `thm:contracted` and Result `res:mcfarland` |
| support-audit:455, :494–:496, :503, :529, :530, :541, :572, :595 | not applicable or part 1 |
| b1-log:19 | `prop:klein`, `ex:twist`, the exemption sentence kept |
| b1-log:31, :34 | the "McFarland" slip moot; pointers to `app:searches` reduced to two |
| b1-log:81 | `prop:klein`(b) keeps R as the exact set of residues |
| other b1-log lines | history |

### `drafts/fix/appA-carry.md`

| Item | Mark |
|---|---|
| B.10, B.12, block arguments, `prop:marked` | part 1 |
| line 883, "the proof of Result thm:turyn, which uses only the autocorrelation" | applied in `ex:twist`: Result `res:turyn` for the twisted contraction d, Corollary `thm:turyn` for z |
| `thm:rigid`'s notation bH + εq[h_0] | applied (`prop:crosslink`, `prop:orbitfibres`, `prop:ruleD`, `prop:twoadic`, `prop:spike`) |
| kind words | applied |
| index rows | other file |
| l. 919: Corollary `thm:contracted`, not `thm:mcfarland`, for the contraction to V | applied in the setting (J); the channels X_τ ∈ Z[V] get Result `res:mcfarland` |
| `rem:leungschmidtAB` referred to from Section 6 as a Remark | kept as a Remark with its label |
| the other items of waves 2 and 3 | other files |

## 2. Statements

One statement carries a dagger: the new `prop:amnoncyclic`.

| Frozen | New | Notes |
|---|---|---|
| Rem `rem:leungschmidtAB` | Remark, same label, heading "Leung and Schmidt; see [Thms. A, B]" | Theorems A and B in the frozen wording, as running text; the frozen consequences shortened |
| `eq:pcount` | equation, same label | for a subgroup P of odd prime order of any G: Σ_C (p M_C − S_C²) = (p−1)n (was a double sum on Z_u) |
| Thm `thm:confinement` | Theorem (confinement) | hypothesis as χ(f^(t)) = χ(y)χ(f) for χ nontrivial on P, y ∈ P; conclusion unchanged |
| Prop `prop:levels` | Proposition (levels of the descent) | "decomposition group modulo u" for "on each level Z_{u/g}" (equivalent: g = 1 is a level) |
| Thm `thm:intchannel` | Theorem (integer channels) | the form ε_g χ(y_g) is a conclusion (formalized: `IntegerChannel.exists_level_sign`); its proof added |
| (unnumbered) fixed-subgroup congruences | `eq:orbitsum` and one sentence | unnumbered as before |
| Prop `prop:fibreres` | Proposition (fibre residues) | second form as a sentence after the proof |
| Prop `prop:crosslink` | Proposition (cross-link) | M → T ⊆ M(n, exp G); "coordinate quotient"; conditions (a)–(c) |
| Prop `prop:orbitfibres` | Proposition (orbit fibres) | reworded; the variant on a chain of quotients as a paragraph |
| Thm `thm:periodpair` | Theorem (the quadratic period pair) | unchanged |
| Prop `prop:splitsearch` | Proposition (the split search) | a subgroup S for the injective ψ: L × K → G; the hypothesis "ty = y on K" dropped (part 5, point 4) |
| Thm `thm:z3z3` | Theorem (coset counts on Z_3²) | "in the setting (L) with p = 3 there are u_1, u_2, u_3 …" |
| Prop `prop:ownership` | Proposition (ownership) | admissible ℓ as ℓℓ^(−1) = p²n' + μ Z_p; conditions (i), (ii); two conclusions |
| Prop `prop:ruleD` | Proposition (line signs) | C printed as p(p−1)m²; "feasible" defined; variants as a paragraph |
| Thm `thm:dichotomy` | Theorem (the centre dichotomy) | the hypothesis "t ≡ q^f mod r for every prime q ∣ n" follows from the decomposition groups (r ∤ n) and is not printed |
| Prop `prop:ruleT` | Proposition (no channel on Z_p × Z_r) | conditions 2 and 3 are "yy^(−1) − M is constant on the cosets of P" (part 5, point 4) |
| — (C115) | **new** Proposition† `prop:amnoncyclic` (non-cyclic complements) | see below |
| Prop `prop:klein` | Proposition (tomography modulo 4), (a), (b) | in the notation X_τ of `eq:join` |
| Ex `ex:twist` | Example | "with parameters (90,18,2) in Z_3 × Z_30, and none with parameters (90,72,8)" |
| Prop `prop:join2`, `prop:join4`, `prop:join8` | Propositions, same labels | in the setting (J), with the sets L_0, L_1 and condition `eq:joincond`; `prop:join8` has (a), (b) and a proof of (b) |
| Prop `prop:halvedjoin` | Proposition (the halved join) | in the setting (M) with p = 2, b = 1 |
| Prop `prop:oddfibre` | Proposition (the odd-fibre split) | by reference to `prop:join2` |
| Prop `prop:twoadic` (channels over a 2-group) | Proposition (a normal form over a 2-group) | name changed |
| Prop `prop:spike` | Proposition (the spike rule) | hypothesis simplified (part 5, point 4) |

**`prop:amnoncyclic` (dagger).** Nothing of it is formalized (C115: "Lean. Not yet"; no case counts). Formalized are
its cyclic forms: Theorem `thm:signedam`, `thm:intchannel`, `thm:confinement`. Printed: (a) for G = Z_p × H, a
special case of C115's Theorem A (its condition (K2) in the two sufficient forms that R127 checked: a character of
order 2, or of order 4 with n/p not a sum of two squares), with the conclusions n a square, n ≤ 4|H|,
(p−4)(n−|H|) ≤ 3λ; (b) for G = Z_{p^j} × H, j ≥ 2: C115's Theorem B. Proof of (a): Result `res:tan`(b), then the
proof of Theorem `thm:signedam` with one change (γ² = ±p; the norm argument for characters of order ≤ 4). Proof of
(b): Arasu–Ma's Proposition 2.3 (read: `scratch/c88-full/lit/arasu-ma-2001.txt` l. 138–152) and `eq:pcount`. The
claim file holds no proof itself; the proofs are in `scratch/c88-full/notes.md` §2 (R127 SURVIVES), and I re-derived
them. Not printed: C115's lemma S1 for general n as a statement, the gluing route (G1)–(G3), the count system
b + c + 4d = n, λ ≥ 2n − 2|H| for p ≥ 10, the five cases N25493, N25503, N54221 (a), N43541, N54604 (b).

## 3. Removed from the text, not to be lost

**Counts (macros), by statement.** `thm:confinement` and `thm:intchannel`: `\lrows{ConfinementRows}`,
`\lrows{IntegerChannelRows}` ("the analogue of thm:confinement for p = 2 with t ≡ 5 mod 2^b included"). Fixed-subgroup
congruences: `\lrows{FixedSubgroupRows}`. `prop:fibreres` (both forms): `\zrows{Z59}`. `prop:crosslink`:
`\lrows{CrossLinkRows}`. `prop:orbitfibres`: `\lrows{OrbitFibreRows}` + `\lrows{OrbitImageRows}`. `thm:periodpair`:
`\zrows{Z58}`. `prop:splitsearch`: `\zrows{Z104}`. `thm:z3z3`: `\lrows{LineBudgetRows}`. `prop:ownership`:
`\lrows{CosetOwnershipRows}`. `prop:ruleD`: `\lrows{RuleDRows}` + `\lrows{RuleDVecRows}`. `thm:dichotomy`:
`\zrows{Z93}`. `prop:ruleT`: `\zrows{Z87}`, of which `\lrows{ExemptRows}` need the exemption. `prop:klein`:
`\lrows{KleinTomographyRows}`, all with n = 169. `ex:twist`: `\lrows{TwistSelfConjRows}`. The five joins:
`\zrows{Z99}`, `\zrows{Z88}`, `\zrows{Z95}`, `\zrows{Z70}`, `\zrows{Z71}`. `prop:twoadic`: `\zrows{Z89}`.
`prop:spike`: `\zrows{Z72}`.

**Lean facts for the index.** Names that stood in the text: `FibreResidue.false_of_varCheck` (second form of
`prop:fibreres`), `OrbitImage.not_hasSDS_of_f2Row` (variant of `prop:orbitfibres`), `IndexQSplit.autocorr_split`,
`IndexQSplit.false_of_splitCheck`, `RuleD.not_hasSDS_joint`, `RuleD.not_hasSDS_vec`,
`KroneckerExempt.not_hasSDS_sc_exempt` (the exemption, on Z_p² × Z_r with q = p only), `not_hasSDS_of_kleinKills`,
`KleinCert.not_hasSDS`, `not_hasSDS_90_18_2`, `not_hasSDS_90_72_8`; the comment "RuleT.not_hasSDS_sc, not_hasSDS_nsc
on (Z_p × Z_p) × Z_r (c = p); RuleTQuot.not_hasSDS_quot(_sc) on any quotient". Sentences: "Neither theorem of Leung
and Schmidt is in Lean: Lean proves Theorems thm:inertia and thm:confinement by Kronecker descent"; `thm:periodpair`:
"Lean proves the nonexistence under the two tests, for every r with three classes; the norm identities are steps of
its proof". Notes for the index: `prop:levels` and `thm:intchannel` take the decomposition hypothesis per level;
`prop:splitsearch` is `autocorr_split` (any injective ψ), `abs_shiftDiff_le`, `shiftDiff_nsmul`, and the search
`false_of_splitCheck` needs L × K with t trivial on K; `prop:ruleT`'s certificate has the frozen condition 2 as a
separate check; the joins take any list containing the sets L_0, L_1 ("complete lists"), and the channel lists also
ask Σ|b| ≤ n and n − Σ|b| even, which hold for every integer b with Σb² = n; `prop:join8`(b) takes a list with a
translate of every Δ; `prop:klein`(b): any list R containing the residues.

**Priority statements removed.** "the bound is ours" (`thm:confinement`); "the bound and the sign step are ours"
(`thm:intchannel`); "the test is ours" (`prop:orbitfibres`); "the two tests are ours" (`thm:periodpair`); "the
function W and its search are ours"; "the coset table and the count are ours" (`thm:z3z3`); "The ownership argument
is ours"; "the rule is ours" (`prop:ruleD`); "the dichotomy is ours, built on [tan, Thm. 3.4] and Corollary
thm:mcfarland"; "The multiplier is Tan's [tan, Thm. 3.4]; the test is ours" (`prop:ruleT`); "the form modulo 4 and
its use on these cases are ours" (`prop:klein`); "the two exclusions are ours" (`ex:twist`); "The test … is ours"
(`prop:twoadic`); "the rule is ours" (`prop:spike`). C115: "Ours as far as found: the δ exclusion via characters of
order 2 or 4 for general n, the λ counts incl. (p − 4)(n − |H|) ≤ 3λ, the gluing route, the SDS forms with λ ≠ 0".

**Credits that left the text because they stand elsewhere.** `prop:crosslink`: "For λ = 0 the rigid image and its
consequences are in [tan, Thms. 4.6, 4.10] and [agz, §2–4]" (at Theorem `thm:rigid`). `prop:orbitfibres`: "The
mechanism for λ = 0 is that of [agz, §2] and [gordon, §5], case by case" (Section 7.5). `thm:z3z3`: "The moment and
box conditions are [he-wu, Lemma 4.1]" (Result `lem:contraction`). `prop:ruleD`: "The ingredients are Turyn's, Ma's
and Iiams–Liebler–Smith's". Joins: "For the halved join the halving is [schmidt-smith, Lemma 6.2]" (at Theorem
`thm:halving`); "for the odd-fibre split the even branch is the Type II construction of Arasu, Leung, Ma, Nabavi and
Ray-Chaudhuri [almnr] for λ = 0 and [tan26, Thm. 3.1]" (source-check A3; ALMNR is at Theorem `thm:doubling`;
**[tan26, Thm. 3.1] is then cited nowhere in part 2**). `prop:spike`: "the first step is the λ = 0 remark of [agz]
and Theorem thm:rigid, the second McFarland's theorem". `ex:twist`: "Turyn's congruence for z and for its twist is
classical ([turyn, Lemma 3]; for the twist see [tan26, Lemma 2.5])"; [tan26, Lemma 2.5] is still cited after
`prop:klein`. `prop:splitsearch`: "The cover comes from the multiplier 71, as the forced zeros of Proposition
prop:forced do".

**Removed remarks and sentences.**
- `rem:leungschmidtAB`: "The hypothesis on χ holds for a signed difference set and for each of its contractions"
  (Section 6 says it); "Theorem thm:inertia is the nonexistence we derive from that shape, for every integer
  function" (Section 6); "On Z_{p²w} with gcd(n,w) = 1, if some t ≡ 1 (mod pw), t ≢ 1 (mod p²w), lies in the
  decomposition group of every prime divisor of n, then p² ∤ F(p²w, n)" (a derivation on paper, unlisted in the
  audit, motivation only); "Theorem thm:confinement is the bound we derive from this constancy".
- `thm:intchannel`: "The levels' signs are where the hypothesis gcd(p−1, 2w) = 2 enters: on a class z ≡ z_V (mod w)
  with 4z_V = 0, a sign −1 would give n = p(A² + B²), so for n/p ≡ 3 (mod 4) every sign is +1; the shifts are then
  equal by the integrality of E, checked per case." Replaced by one paragraph that says what the checks rest on and
  points to Theorem `thm:signedam`.
- `prop:twoadic`: "Integer combinations of channels that are contractions of Z up to a factor M must be divisible by
  M; a case dies when a search finds no residues passing every such test. In the cases of the table this happens once
  |U| exceeds a bound depending on q and r, which we observe but do not prove."
- `prop:klein`: "In the cases of the table every triple z with the two moments that is odd at exactly one point is
  ≡ 2 (mod 4) at the other two."
- Joins: "The contraction P and the channel X agree modulo 2 …; if no channel exists there is nothing to lift"
  (one sentence kept).

**Descriptions of searches (for the searches appendix).**
- `prop:levels`: "Whether the y_g agree is decided by the integrality of E(x) = Σ_j f(j) f(tj − x), whose characters
  are n ζ^{z y_g}; a case file checks it by a finite computation."
- Fixed-subgroup congruences: "a search over the values of D on the multiplier classes of Fix(t)".
- `prop:fibreres`: "With the fixed set of Theorem thm:defectmult, Lean decides the hypothesis by a search over the
  coset sums."
- `prop:crosslink`: "A search over the values of D on the classes of M in F decides the hypothesis."
- `prop:orbitfibres`: "Lean computes the admissible values as bit sets and the totals by a knapsack over the classes";
  the variant "searches the t-invariant coset sums … each level consistent with a surviving image of the level below".
- `prop:splitsearch`: "first over the contraction of W to L, which is fixed by t and has autocorrelation n[g=0], then
  over W on the classes of t"; on Z_140: ψ(b,a) = 20b + 28a on Z_7 × Z_5, "11 fixes 70 and ψ(0,a)".
- `prop:ownership`: "Both hypotheses are finite checks, which Lean runs."
- `prop:ruleD`: "The columns have finitely many types, and a knapsack over the fibres decides which signs are
  feasible."
- `thm:dichotomy`: "Each case is closed by a search in the first alternative and by the box in the second."
- `prop:ruleT`: "Lean runs through the assignments of values to the orbits of t with the weight of condition 2 and
  checks that each misses a condition 3."
- Joins: "Lean checks completeness by the search of Appendix app:searches."

## 4. Edits needed in files I could not touch

- `sections/technical.tex`: its lines 448–1026 (the frozen part 2) are replaced by `sections/new/technical-2.tex`.
- **New labels:** `app:tech-multipliers`, `prop:amnoncyclic`, `eq:orbitsum`, `eq:prchannel`, `eq:joincond`. **No
  label is gone.** Statement names changed: `prop:ruleD`, `prop:ruleT`, `prop:twoadic`, `prop:klein`. No new
  bibliography entry. Part 2 uses `eq:marked` and \bar m of part 1, Section 4.2's setting (M), `eq:amtwist`,
  `eq:channel`, `eq:join`, `eq:linesum`.
- Keys no longer cited by part 2: `schmidt-smith`, `almnr`, `he-wu`, `agz`, `gordon` (all cited elsewhere).
  [tan26, Thm. 3.1] is cited nowhere any more.
- `sections/lines.tex` l. 414–417 (closing sentence): add the extension of Theorem `thm:signedam` to
  Z_{p^j} × H (Proposition† `prop:amnoncyclic`) and the tomography modulo 4; "two criteria for channels over a
  2-group" still fits. `sections/multipliers.tex` l. 485 and `fielddescent.tex` l. 206 can point to
  `app:tech-multipliers` and `app:tech-descent`.
- `sections/searches.tex`: the search descriptions of part 3, if they are to stay; its table rows cite the labels,
  which are unchanged.
- `overview.py` l. 567–610 and the criteria table: names "Split search … an involution p … on a complement", rule
  letters for `prop:ruleD` and `prop:ruleT`, "Channels over a 2-group" against the new names; a row for
  `prop:amnoncyclic` is not due (dagger, no case).
- `appendix.py`: the WP1.6 move (`not_hasSDS_sc_exempt` to `prop:ruleT`) is already in the generated index
  (`appendix.tex` l. 129); no row for `prop:amnoncyclic`.
- `claims/C115.md`: its statement in the paper is Proposition† `prop:amnoncyclic`.

## 5. Points of judgment and doubts

1. **Budget.** 6,286 words against 4,400; the frozen part has 6,341 by the tool's count. The counts, Lean names,
   credits and search descriptions that left were about 650 words; the frozen statements and proofs alone are about
   5,700, and they were written as sketches. New: `prop:amnoncyclic` (about 330), the proof of `prop:join8`(b)
   (110; the frozen text had none), the first half of the proof of `thm:intchannel` (50), the steps of
   `prop:ownership`'s proof that the frozen text only asserted (150). Without losing a statement or a step I see no
   more than another 150 words. What I would cut next, in order, with the words saved: (a) `prop:amnoncyclic` to one
   sentence after `prop:ruleT` (350); (b) the statement of Theorems A and B in `rem:leungschmidtAB`, leaving a
   pointer (150); (c) the variants: `prop:orbitfibres` on a chain (95), `prop:ruleD`'s two (75), `prop:fibreres`'s
   second form (60): each is a formalized criterion with cases of its own; (d) the paragraph after `thm:intchannel`
   (65) and after `prop:twoadic` (80); (e) the n = 169 paragraph and the credits after `prop:klein` (95); (f)
   `prop:join8`(b) with its proof (290; a formalized criterion for Z_2 × Z_4w only); (g) `ex:twist` (160; cases rest
   on it); (h) the proofs of `prop:ownership` (330) and `thm:z3z3` (150) to sketches. (a)–(e) give about 970 and
   leave 5,300.
2. **`prop:amnoncyclic` is in A.6**, after the channels on Z_p × Z_r, as a `propositiond` with proof (the proofs
   exist and survived R127; the claim file only points to them). Its part (b) rests on Arasu–Ma's Proposition 2.3,
   which Section 7.5 already quotes. Label and name are mine.
3. **Form of the statements.** Where the frozen statement was "Suppose that no … exists. Then G has no signed
   difference set", and the setting names D, I print the equivalent "there are …" (`thm:z3z3`, `prop:ownership`,
   `prop:ruleD`, `prop:ruleT`, `prop:klein`(b), the joins, `prop:halvedjoin`), followed once per family by "the
   parameters are excluded if no such … exist (a finite check)". The three criteria on fixed sets (`prop:fibreres`,
   `prop:crosslink`, `prop:orbitfibres`) and `thm:periodpair` keep the frozen form.
4. **Statements whose hypotheses I rewrote; each is equivalent to the frozen one, but check them first.**
   - `prop:ruleT`: frozen conditions 2 and 3 on y are now "yy^(−1) − M is constant on the cosets of P". Condition 3
     says exactly this; condition 2 is the sum of condition 3 at g = 0 over h ≠ 0, so it was redundant.
   - `prop:spike`: the frozen signs σ', e' with p ∣ σ'R − e'R force σ' = e' (p is odd and p ∤ R), so β' = 0, and
     the two inequalities are |β| ≤ 2|Q| and |β + 2εm| ≤ 2|Q| for either e'; the sign σ of s is absorbed by
     (σ, e) → (−σ, −e). The conclusion "every fibre has even weight" is D(0,x) ≡ D(1,x) (mod 2).
   - `prop:splitsearch`: stated for a subgroup S (the image of the frozen ψ); the hypothesis "ty = y for all y ∈ K"
     is not used by the conclusion and is dropped (read: `IndexQSplit.lean` l. 91–137, where `autocorr_split` and
     `shiftDiff_nsmul` do not have it; only the search `false_of_splitCheck` l. 478 does).
   - `thm:dichotomy`: "t ≡ q^{f_q} (mod r) for every prime q ∣ n" is implied by the decomposition groups modulo pr.
   - `prop:levels`, `thm:intchannel`: "modulo u" for "on each level".
   - `prop:ruleD`: C = p(p−1)m².
   - Joins: the sets L_0, L_1 for "complete lists"; "an integer s_2 with s_2² = n" is m; the channel conditions
     Σ|b| ≤ n and the parity are not printed (automatic). `prop:join8`(b): Δ_1, Δ_2 ∈ L_Δ (the set is closed under
     translation); "the condition of Proposition prop:join4 for 2c" is written out.
   - `prop:halvedjoin`: "ψ: G → Z_2r × K as in Corollary thm:ma with p = 2" is the setting (M) with p = 2, b = 1 and
     H̄ = H/P; "q ∤ r|K|" is q ∤ |H̄|; the sum of Z is s/2 (frozen: ±s/2, for both signs of s).
   - `prop:twoadic`: "x ↦ qx is x ↦ −x on U" is q ≡ −1 (mod exp U).
5. **Proof steps found wrong or incomplete in the frozen text.**
   - `prop:spike`: "the parity of W is constant on the cosets of Q" must be "of P" (d has a nonzero image in P, so
     |Q| d generates P; then the image of W in Z[Q] is even and p is odd). Corrected.
   - `thm:intchannel`: the frozen proof did not prove the form ε_g χ(y_g). Added: the product of the p − 1
     conjugates of the root of unity ρ = ±ζ_p^i ζ_w^{i'} is ζ_w^{i'(p−1)} = 1, and gcd(p−1, w) ≤ 2.
   - `prop:levels`: "ρ^p = 1 because t^p ≡ 1 (mod u)" also needs that the sign of ρ is + for odd u (the product of
     the p conjugates of −ζ^i is −ζ^{ip}); I kept the frozen clause.
   - `prop:ownership`: added why each non-constant fibre contributes at least p², the shape of e_y, and the
     derivation of Σ_y σ(y)σ(y+g) ≡ 0 (mod p) from the coefficients of a_V a_V^(−1) and a_L a_L^(−1).
   - `prop:join8`: the second form had no proof; the identity is derived and checked by script.
   - `prop:join2`/the joins: the channels are in the lists by Result `res:mcfarland` applied to X_τ ∈ Z[V] (the
     frozen text cited Corollaries `thm:mcfarland` and `thm:tan`); the condition n ≤ Σ \bar m(X_τ(h)) is where
     λ ≥ 0 is used.
   - `ex:twist`: 2^j divides the twisted contraction d itself, not only its differences.
6. **Published statements and credits, with the place read.** Leung–Schmidt Thms. A, B: frozen wording; the paper
   is not on disk: **published form not checked**. Arasu–Ma 2001 Prop. 2.3: read in
   `scratch/c88-full/lit/arasu-ma-2001.txt` l. 138–152; Lemma 3.2 through `scratch/c88-full/notes.md` §1. Tan 2018
   Thm. 4.3 (the Gauss sum argument): R127's credit, not opened by me. Gordon–Schmidt proof of Thm. 3.1 (9)(ii) and
   Tan Thm. 3.4 at the exemption: frozen credit (WP1.6). Iiams §2, Thm. 4.8; Turyn Lemma 8, Thm. 12; Tan 2026
   Lemma 2.5, Thm. 4.3; Gordon 2020 Lemma 1; Mann through Baumert: frozen credits, not opened by me.
7. **The n = 169 paragraph** after `prop:klein` now ends "the parameters are excluded if no z with the two moments
   has this form" (the frozen sentence said that this holds in the cases of the table).
8. **The Z_140 sentence** concludes "Z_140 has no signed difference set with n = 121". This follows from the
   proposition and the search for W (which uses neither k nor λ); the frozen text said only that the search
   "settles" its cases.
9. `prop:orbitfibres` and `prop:crosslink` remain certificate templates in words; "coordinate quotient" is defined
   so that the statements are those of the library and need no dagger.
10. `thm:intchannel`'s closing paragraph says that both hypotheses are finite checks on the integer coefficients of
    D^(t)D^(−1) − λZ_u (the frozen "integrality of E"); I did not read how the certificate does it beyond the module
    doc of `IntegerChannel.lean`.
