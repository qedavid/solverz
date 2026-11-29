# Drafts for §4/§5 (constructions), open cases and §7 (method): printed statement vs Lean (2026-11-29)

The §3 check (`drafts/results-lean.md`, `results-lean-d.md`) applied to `drafts/constructions.tex` (with
`constructions-existence.patch`), `drafts/open.tex` and `drafts/method.tex` (decisions 38, 41). Lean read in
`lean/SignedDifferenceSets/` (signatures and the definitions they use; nothing built). Numbers against
`build/numbers.tex` (baseline `signed-difference-sets/p2-baseline-3`) and, for §5, the macros `existence.py` writes
(the patch's script run in a scratch copy on `data/existence/`, which is committed and unchanged since the tag).
Verdicts: **match**, **Lean stronger**, **printed stronger** (Lean proves less), **no Lean** (with whether it is
marked "proved on paper" / "proved in [source]"), **unverified**, plus **mislabelled** where Lean exists but the
text says it does not.

## 1. `constructions.tex` (§5) and `constructions-existence.patch`

The draft has no `\lean{}` citation; names come from `appendix.py` (CLOSER, claims C11, C18, C30), the claim files
and a grep. All `\ref`s resolve: `tab:methods`, `tab:credits`, `tab:triples`, `tab:nonmult` are written by the
patch's `existence.py` (absent from `build/` until the patch is applied), the rest are in `sections/*.tex` or the
draft itself.

| Label / place | Printed (short) | Lean name(s) | Verdict | Difference | Proposed wording (old → new) |
|---|---|---|---|---|---|
| rem:doubling (l. 80–102) and the text around it (l. 12–14, 104–108; comment `% not formalized`) | u of order 2, ρ: G → G/⟨u⟩, supports of Z, uZ, T, uT pairwise disjoint, ρ(Z) an SDS (v/2,(k+λ)/4,λ/2), (1−u)TT⁽⁻¹⁾ = (k−λ)/4·(1−u) ⇒ D = (1+u)Z+(1−u)T an SDS (v,k,λ); split form on ⟨u⟩⊕K | `isSDS_double`, `isSDS_double_quot`, `isSDS_double_prod`, `hasSDS_prod_iff` (`Doubling/General.lean`, commit 66cc2dbb of 2026-11-28, root-imported) | **mislabelled** (match; Lean stronger in ρ) | The draft says three times that the doubling is "proved on paper only" / "not formalized"; Lean proves it in general. `isSDS_double`: ρ any surjection φ with kernel {0,u}; integers k′, λ′, k″ with 4k′ = k+λ, 2λ′ = λ, 4k″ = k−λ as hypotheses (printed writes (k+λ)/4, λ/2, (k−λ)/4 inside hypotheses, which presupposes them: equivalent); `hT` is the coefficient form Σ T(x)T(x+g) − Σ T(x)T(x+g+u) = k″([g=0]−[g=u]), the printed (1−u)TT⁽⁻¹⁾ = k″(1−u); conclusion ∃ D sign-valued, IsSDS k λ D, D(g) = Z(g)+Z(g+u)+T(g)−T(g+u), verbatim. Split form: `isSDS_double_prod` (K any finite abelian group; Z (k′,λ′), T (k″,0), disjoint ⇒ D on Z₂×K with D(0,y) = Z+T, D(1,y) = Z−T) | Make it `\begin{theorem}[doubling; for weighing matrices …]\label{thm:doubling}` with the comment naming the Lean (add to CLOSER: `"thm:doubling": ["isSDS_double", "isSDS_double_quot", "isSDS_double_prod"]`), hypotheses as Lean has them: "… If $k'\ge0$, $\lambda'$ and $k''$ are integers with $4k' = k+\lambda$, $2\lambda' = \lambda$ and $4k'' = k-\lambda$, $\rho(Z)$ is a signed difference set with parameters $(v/2,k',\lambda')$ on $G/\langle u\rangle$ and $(1-u)TT^{(-1)} = k''(1-u)$, then …". l. 12–14: "Two further general statements, the doubling (Remark~\ref{rem:doubling}) and a skew Hadamard difference set minus a partial difference set (Remark~\ref{rem:skewpds}), are proved here on paper only" → "the doubling (Theorem~\ref{thm:doubling}) is one too; a skew Hadamard difference set minus a partial difference set (Remark~\ref{rem:skewpds}) is proved here on paper only" (and "Theorem~\ref{thm:pds} and Theorems~\ref{thm:rdsminus} and~\ref{thm:rdscomb}" gains thm:doubling). l. 108: "The remark is proved on paper only; Lean checks each of these sets directly." → "Lean proves the theorem in general and checks each of these sets directly." `existence.py`: move the doubling class from `KNOWN` to `LEAN` (it is in "Known constructions and frameworks" now) and its table name to "(Theorem~\ref{thm:doubling})". |
| l. 108–110, the converse | "when $4\mid n$ and $2$ is self-conjugate modulo $\exp K$, every signed difference set on $\mathbb{Z}_2\times K$ has this form" | `halves_of_isSDS`, `hasSDS_prod_iff` | **printed stronger** | Lean's hypothesis is 2^i x = −x on K (i > 0), which forces \|K\| odd; thm:halving (2) got "with \|K\| odd" for this reason (decision 35a). With \|K\| even the sentence is unproved | "when $\|K\|$ is odd, $4\mid n$ and $2$ is self-conjugate modulo $\exp K$, …" |
| thm:rdsminus | affine R (\|R\| = q, \|G\| = n(q+1), n = \|N\|), n ≥ 2, q > 0, R∩N = ∅ ⇒ R−N an SDS iff q = (n+1)², then (n((n+1)²+1),(n+1)²+n,n) | `IsRDS.exists_isSDS_rMinusN_affine_iff_sq`, `IsRDS.isSDS_rMinusN_affine_sq` (`IsRDS`, `rMinusN` read) | match | Lean's "is an SDS" is ∃ μ, IsSDS (q+n) μ: k is fixed to q+n, which is the support size anyway (R∩N = ∅). λ of the RDS a natural number, as printed. appendix.py cites `IsRDS.isSDS_rMinusN_affine_sq` and `exists_isSDS_rMinusN_affine_iff_sq` (the iff has to be cited: the `_sq` theorem alone is only the "then" part) | — |
| thm:rdscomb (1) | semiregular (\|R\| = n², \|G\| = n³, λ = n), R∩N = {0} ⇒ R−N (n³,n²+n−2,n−2), G−R−N (n³,n³−n²−n+2,n³−2n²−n+2) | `IsRDS.isSDS_rMinusN_semiregular`, `IsRDS.isSDS_gMinusRMinusN_semiregular` | match | Lean's k are ℕ subtractions n²+n−2 and n³+2−n²−n; equal to the printed values for n ≥ 1 (N ∋ 0) | — |
| thm:rdscomb (2) | affine, R∩N = ∅, q > 0: G−2R−N (n(q+1),nq,q(n−4)) when 4q = (n−2)²; G−R−2N (n(q+1),n(q+1)−q,n(q+1)−2q) when q = (2n−1)² | `IsRDS.isSDS_gMinusTwoRMinusN_sq`, `IsRDS.isSDS_gMinusRMinusTwoN_sq` | match (second part Lean stronger: no q > 0, which follows) | `gMinusTwoRMinusN` = −1 on R, 0 on N, +1 elsewhere, i.e. G−2R−N for disjoint R, N | — |
| l. 77 "the condition 4q = (n−2)² forces n ≡ 0 (mod 4)" | consequence of q = nλ+1 | inside the proof of `isSDS_gMinusTwoRMinusN_sq` (n = 4(λ+1)), not a theorem | no Lean, unmarked | one-line arithmetic | optional: "… forces $n = 4(\lambda+1)$, as $q = n\lambda+1$." |
| ex:pds | Thm pds turns P = P⁽⁻¹⁾, 0 ∉ P, λ_P−μ_P = 2 into P−[0]; gives \excount{pds} (7) of our sets, from the listed PDS | `IsPDS.isSDS_minusZero`; the 7 sets: `Answer.N672/N678/N735/N738/N744/N16957/N17201.hasSDS` | match (the step); the instances: Lean checks the sets, not that each is P−[0] of a PDS | the sets' files evaluate the SDS definition directly (`decide +kernel`), no `IsPDS` instance (only O33's file goes through `IsPDS.isSDS_minusZero`); the PDS sources are credits (R9) | optional, after "gives \excount{pds}{} of our sets": "(Lean checks each set directly; the partial difference sets are those of the cited sources)" |
| l. 52–54 (300,55,6) | Bose's affine RDS, n = 6, gives our (300,55,6) set in Z₃₀₀, "which Lean also checks directly" | `Answer.N24177.hasSDS`; Bose's existence cited (Pott Thm 2.2.12) | match | — | — |
| l. 55–56 Gordon's sporadic sets | "The cases n = 2, 3, 4 explain three of Gordon's sporadic sets (20,11,2), (51,19,3), (104,29,4)" | none (not our rows; R16 rebuilt them by code) | no Lean (instances); Bose cited | The parameters agree (checked: q = 9, 16, 25); the sets exist by thm:rdsminus + Bose (cited); "explain" reads as "his sets are of this form", which nobody tested | "The cases $n = 2, 3, 4$ give cyclic sets with the parameters of three of Gordon's sporadic sets, …~\cite[Table~1]{gordon}, which were found by computer (we did not compare the sets)." |
| l. 75–77 part 1 at n = 5, part 2 instances | (125,28,3) He–Wu; Gordon's (78,53,28); (80,72,36), (200,151,102) of his repository | (125,28,3) in C₅×C₂₅: `Answer.N3243.hasSDS` (ours); the others: none | no Lean (instances other than ours); parameters checked | (78,53,28): n = 3, q = 25 ✓; (80,72,36): n = 8, q = 9 ✓; (200,151,102): n = 4, q = 49 ✓. He–Wu's set is in C₅³ (N3242, not ours; solutions.md Z23) | optional: "part~2 gives sets with the parameters of Gordon's sporadic …" |
| rem:skewpds | Q skew Hadamard DS, B a PDS, B = B⁽⁻¹⁾, 0 ∉ B, λ_B−μ_B = −1, eigenvalues r, s ⇒ Q−B an SDS with k = (v−1)/2, n = (v+(r−s)²)/4 | none (grep: no skew/Paley theorem) | no Lean, marked in the text ("proved here on paper only", "it is not formalized"), not in the header | Proof checked by hand: support \|Q\|, \|χ(Q−B)\|² = ((2χ(B)+1)²+v)/4 = n since 2s+1 = −(2r+1). Instance: (243,22,1,2), r, s = 4, −5 gives n = 81, λ = 40 ✓; O64 = Q−B per R34 F5 (computed); Lean checks N14597 directly | header: `\begin{remark}[proved on paper]\label{rem:skewpds}` (decision 31's form) |
| §5.3 l. 160–163 (64,22,6) | "a complete computer search finds no (64,21,8,6) partial difference set in these groups (not checked in Lean)" | none | no Lean; label near but not the decided one | the exhaustive label is "an exhaustive computer search finds none; not checked in Lean" | "… an exhaustive computer search finds no $(64,21,8,6)$ partial difference set in these groups; not checked in Lean. So that theorem's argument …" |
| §5.5 example (25,12,1) | D in Z₅×Z₅ as listed; s = 6, s² = 12+24 | `Answer.N49.isSDS` | match | the printed D is the matrix of `N49.sds` entry by entry (checked), and its autocorrelation is 1 at every shift (recomputed) | optional: cite \lean{Answer.N49.isSDS} |
| §5.6 l. 213 "The multiplier conjecture fails … (\leanpending)" and l. 221–222 CW(91,36) "(computed)" | 12 of 40 sets have a prime p ∣ n, p ∤ v, not a multiplier; 2 with gcd(v,n) = 1: (217,112,12), (285,213,17); Hall fails for (343,99,1); CW(7,4)⊗CW(13,9) has neither 2 nor 3 as multiplier | `Multipliers.N11602.not_isMultiplier_two`, `.not_exists_neg_two`; `Multipliers.N21455.not_isMultiplier_two/seven`, `.not_exists_neg_two/seven`; `Multipliers.N31752.not_isMultiplier_two`, `.not_exists_neg_two`; `Multipliers.CW91.not_isMultiplier_two/three`, `.not_exists_neg_two/three`, `isSDS` (commit 24294269, root-imported) | **mislabelled** (stale `\leanpending`, stale "computed") | Lean now proves the four headline facts, both signs (IsMultiplier is D x = D(tx−g); the paper's D⁽ᵗ⁾ = ±D+g is exactly the pair). The other 9 rows of tab:nonmult and the counts 12/40, 12 of 17, 1 of 26 stay computed | "\emph{The multiplier conjecture fails for signed difference sets} (\leanpending)." → "\emph{The multiplier conjecture fails for signed difference sets.}"; after the coprime list add "(Lean: \lean{Multipliers.N11602.not\_isMultiplier\_two}, \lean{Multipliers.N21455.not\_isMultiplier\_two}; with $-D$: \lean{…not\_exists\_neg\_two})"; after \exFMTFailList "(\lean{Multipliers.N31752.not\_isMultiplier\_two})"; "neither $2$ nor $3$ is a multiplier (computed)" → "(\lean{Multipliers.CW91.not\_isMultiplier\_two}, \lean{…three}, and the same with $-D$)"; drop `\providecommand{\leanpending}`; the table caption keeps "(computed)" but names the three Lean-checked rows |
| §5.6 l. 222–225 McFarland's form | if gcd(v,n) = 1, every t that is a power of each prime of n mod exp G is a multiplier [Gordon Thm 5.1] | `IsSDS.exists_translate_fixed'` (thm:mcfarland) | match (via thm:mcfarland) | printed restates a §2 theorem with an outside citation instead of the paper's own (Lean-checked) statement; thm:mcfarland also needs n ≠ 0 and t prime to v (both hold here) | "What survives is McFarland's form (Theorem~\ref{thm:mcfarland}): if $\gcd(v,n)=1$, …" |
| §5.6 other facts (genuinely signed, symmetry counts, Johnsen's conditions) | computed on the 475 stored sets | none | no Lean, labelled at the subsection start ("computed …; Lean checks only that each is a signed difference set") | not searches, so the two search labels do not apply; the "forced by the parameters" argument is right (all + or all − would make D or −D an ordinary DS, so k(k−1) = λ(v−1)) | — |

Numbers and macros (§5):

- Every count is a macro. `existence.py` gives `\exSets` 477, `\exGordonDecided` 18. At the baseline,
  `\ourExists` = 477 and `\gordonDecidedExists` = 18: they agree (`constructions-notes.md` open point 4, "477 vs 478",
  is stale). They come from two sources, though: `existence.py` reads the working tree's `data/existence/`, not the tag,
  unlike `numbers.py`. Proposed: print `\ourExists` and `\gordonDecidedExists` instead, or have `existence.py` assert
  that its counts equal the baseline's.
- Typed numbers are only parameters of named objects, the cases $n = 2,3,4,5,6$, "three", the date 2026-11-12: fine.
- The current `sections/constructions.tex` cites `\zrows{Z14}`, `\zrows{Z21}`, `\zrows{Z23}` (7, 1, 19); the draft's
  `\excount{pds}`, `\excount{rdsMinus}`, `\excount{rdsComb}` give 7, 1, 19 too.
- No `\lean{}` in the draft. The appendix rows exist for ex:pds, thm:rdsminus, thm:rdscomb (appendix.py, via C11,
  C18, C30). The remarks are not collected by appendix.py (ENVS has no `remark`), so a doubling theorem needs its
  `% C…` comment or a CLOSER entry.
- Smaller points: the table group "Known constructions and frameworks, applied or carried over" uses "construction"
  for methods Lean proves only through their sets, which the section's first paragraph rules out. Proposed group title:
  "Known constructions (proved in their sources; Lean checks each set)".

Counts (constructions): 15 items; match 7 (thm:rdsminus, thm:rdscomb (1), thm:rdscomb (2), ex:pds step, (300,55,6),
example (25,12,1), McFarland's form); mislabelled 2 (rem:doubling, §5.6 non-multipliers); printed stronger 1 (converse
of the doubling); no Lean 5 (n ≡ 0 mod 4, Gordon's sporadic instances, part 1/2 instances, rem:skewpds, the (64,21,8,6)
search label), of which rem:skewpds is not marked in its header and the search label is not the decided one; §5.6's
computed facts are labelled.

## 2. `open.tex` (open cases)

The draft has no numbered statements; it makes claims about the paper's theorems (which apply where) and computed
claims. Checked against the theorems they name (statements in `sections/preliminaries.tex`, `results.tex`) and their
Lean. All `\ref`s resolve (`tab:reach` is in `build/overview.tex`). `\lean{O33.hasSDS}` exists
(`SignedDifferenceSets.O33.hasSDS`, root-imported at p2-baseline-3; `open-notes.md` point 9 is stale).

### The numbers are not at p2-baseline-3 (most serious)

`build/numbers_open.tex` (2026-11-28) was made from `data/open/typology.tsv`, which lists **3,437** open cases;
at p2-baseline-3 `\stillOpen` = **3,334** (the 103 cases settled since: 69 "verified-rule-fires", 34
"lean-row-outside-root"). `numbers_open.py` now stops with "typology.tsv does not list exactly the open cases at the
baseline", so the draft does not build from fresh data, and the printed text mixes the two: l. 30 says
`\openCoprime` (1,139) + `\openGcd` (2,296) = 3,435 cases, but `\stillOpen` is 3,334. Restricting the old data to the
3,334 (a filter only; A9 not rerun; script and output in the scratchpad, `runopen.py`, `numbers_open_b3.tex`) moves
these macros (old → baseline-3):

| Macro | old | b3 | Macro | old | b3 |
|---|---|---|---|---|---|
| `\openCoprime` | 1,139 | 1,038 | `\openSearchExh` | 648 | 553 |
| TrivialMult cases / exh / cut | 263 / 16 / 222 | 261 / 15 / 221 | `\openSearchExhCoprime` | 244 | 151 |
| NoSelfConj cases / cyclic / exh / noproof / orbits | 495 / 289 / 131 / 60 / 115 | 437 / 275 / 74 / 59 / 112 | `\openSearchNoProof` (Coprime) | 494 (154) | 487 (147) |
| SelfConjEven cases / cyclic / exh / noproof / orbits | 381 / 191 / 97 / 69 / 95 | 340 / 180 / 62 / 63 / 96 | `\openSearchCut` (Coprime) | 1,077 (741) | 1,076 (740) |
| PSquareRank cases / exh | 765 / 189 | 764 / 188 | `\openSearched` | 2,219 | 2,116 |
| PHighOdd cases / exh | 36 / 19 | 35 / 18 | `\openExhCert{Small,Mid,Large,Unmeasured}` | 353, 162, 71, 62 | 323, 158, 69, 3 |
| `\openTrivialMultFixed` | 202 | 200 | `\openRuleFires` / `\openLeanOutside` | 72 / 86 | 3 / 52 |
| `\openGcdQuotientMult` | 1,371 | 1,369 | | | |

Unchanged: TwoPrimes, PSimple, PSquareCyclic, PHighEven, every "smallest", `\openTrivialMultMeet` (61),
`\openSearchNever` (1,218), the worked case's macros (N280 is still open and still the smallest). Decision 27's "648" E
cases is now 553. Fix: recopy A9's typology for p2-baseline-3 (or filter `typology.tsv` by the baseline's open ids in
`numbers_open.py`, if the per-case search records are still valid), then merge into `numbers.py` as planned.

### Statements and claims

| Place | Printed (short) | Lean / source | Verdict | Difference | Proposed wording (old → new) |
|---|---|---|---|---|---|
| l. 56–57, coprime cases | thm:mcfarland makes every t ∈ M = ∩⟨q⟩ ≤ (ℤ/e)^× a multiplier, one translate fixed by all of M | `IsSDS.exists_translate_fixed'` (thm:mcfarland) | match | t ∈ M is "t prime to v, t ≡ p^{f_p} mod exp G for every p ∣ n"; thm:mcfarland's n ≠ 0 holds | — |
| l. 58, l. 132–133 | thm:turyn, prop:box, thm:rigid need a self-conjugate prime; thm:selfconjvalue needs n square | statements in §2/§3 | match | read: thm:turyn and prop:box need p self-conjugate with p^{2j} ∣ n, thm:rigid n = q² with self-conjugate primes, thm:selfconjvalue n = m² | — |
| l. 65–67, self-conjugate even | "the congruences of thm:turyn can be met and the image on the self-conjugate quotient exists" | typology.md: "C14/C54 pass" (our implementations) | printed stronger (computed) | what was computed is that the box and rigidity tests do not fire, not that an image exists | "… so the congruences of Theorem~\ref{thm:turyn} and the tests of Proposition~\ref{prop:box} and Theorem~\ref{thm:rigid} do not exclude them (computed); what is left is the lift to $G$, a search …" |
| l. 67–68 | "An odd power is excluded by the argument behind Theorem turyn, and no open case has one" | second half: `numbers_open.py` asserts it (computed). First half: no Lean theorem found (`not_hasSDS_of_selfConj` needs 2c < p^j; thm:turyn is stated for p^{2j} ∣ n) | unverified / no Lean, unmarked | "the argument behind" names no statement; which Lean theorem (or source) settles the odd-exponent cases is not said | "No open case has a self-conjugate prime with an odd exponent (computed)." (or cite the theorem that settled those cases) |
| l. 72–74, gcd > 1 | "Theorem~\ref{thm:mcfarland} still applies to the contraction to G/U …, since gcd(\|G/U\|,n) = 1" | `IsSDS.exists_translate_fixed_contract'` (C10; the paragraph after rem:mcfarland, unnumbered), or thm:exempt (`IsSDS.exists_translate_fixed_contract_selfConj`) | printed stronger (wrong statement cited) | thm:mcfarland is about a signed difference set on G; the contraction is not one. The contracted form is the paragraph after Remark~\ref{rem:mcfarland} (Lean C10) and its extension thm:exempt | "The contracted multiplier theorem (Theorem~\ref{thm:exempt}) still applies to the coset sums on $G/U$, …" |
| l. 81, e = 1 | "Ma's lemma needs p² ∣ n" | thm:ma (p^{2b} ∣ n, conclusion mod p^b) | match | — | — |
| l. 87, e ≥ 3 | Ma gives congruences modulo p^{⌊e/2⌋} | thm:ma, b = ⌊e/2⌋ | match | — | — |
| l. 79–88 "do not decide these cases", "on these cases they have solutions, and so do the conditions built on them" | the p-local results fail on every open case | our implementations (typology; `open-notes.md` point 7) | computed, unlabelled; "have solutions" is stronger than computed | they are open because no applied criterion fired; nobody exhibited solutions case by case | "… on these cases our implementations of them, and of the conditions built on them, find no contradiction (computed)." |
| l. 24–25 `\todo` (decision 17) | `\openRuleFires` cases "are ruled out by our implementation of a criterion that Lean proves" | rule mirrors (`rules_open.py`) | numbers stale (72 → 3, 86 → 52); computed claim without a label | a mirror's kill is a computation, not a Lean theorem | if kept: "… for \openRuleFires{} of these cases our implementation of a criterion that Lean proves fires, but no Lean case file exists (computed; not checked in Lean) …" |
| tab:opentypes, columns E, N | per type: E = exhaustive, N = "our search found none, but we have no proof" | `numbers_open.py`: column N = class `noproof` only | inconsistent with §open-search | in the search table the time-limited searches (`cut`, 1,077 / b3 1,076 cases) are labelled N too; the type table's N column leaves them out (e.g. TrivialMult: N 25, cut 222) | add a column for the stopped searches (`\opentype{…}{cut}`), or caption: "N: a complete search found none, in floating point only or with a reduction not checked; searches stopped at a limit are not counted" |
| §open-search labels | E, N exactly as decided | decisions 5d, A12(b), 27 | match | "(certificate too large)" appears only as the > 60 h band, not in the label | — |
| §open-worked arithmetic | n = 31 prime, s² = 121, 22/11 signs, e = 15, 31 ≡ 1 mod 15 so M = {1}, 8 prime ideals | recomputed | match | φ(15) = 8; 31 self-conjugate modulo no w ∈ {3,5,15} | — |
| l. 136–137 | "Wilbrink's theorem needs n ≡ 2 (mod 4), and the quotients of exponent 2 and 4 of thm:smallexp need v even" | thm:smallexp parts 1–3 | incomplete (a tool omitted) | part 3 of thm:smallexp (3H = 0, any n) applies here: G maps onto Z₃ and Z₃². It does not exclude the case (by hand: the values 2A−B with A²−AB+B² = 31 are ±4, ±7, ±11; 11+4−4−4 ≡ −11 mod 9 and 11+4 ≡ 0 mod 3) | "… need $v$ even, and its quotients of exponent $3$, $\mathbb{Z}_3$ and $\mathbb{Z}_3^2$, satisfy part~3." |
| l. 139–141 quotients | 6 / 20 / 144 vectors with Lemma contraction's properties on Z₃ / Z₅ / Z₃²; example (0,5,6) | `worked.py` (computed) | computed, plainly a computation | (0,5,6): Σ = 11 = s, Σa² = 61 = k+λ(c−1), autocorrelation 30 = λc, Σ\|a\| = 11 ≤ 33, 33−11 even: checked | optional "(computed)" after the counts |
| l. 141–142 | "The line identity of thm:ils on Z₃² holds for the line images of any of them" | computed | computed, unlabelled | — | "… holds for the line images of any of them (computed), …" |
| l. 145–146 | the exhaustive contraction + lift "has not finished at this order without a multiplier" | no recorded run on (45,33,2) (`open-notes.md` point 5: understanding.md, v ≤ 36 settled, time-outs at v = 39–49) | unverified | — | record the run, or: "… is not known to finish at this order: it settles $v\le36$ and timed out on the cases with $39\le v\le49$ we tried." |
| l. 146–150 searches | mod-31 tree stopped 3×; spectral metric and Baumert-style decision report none, floating point: N label | `worked-N280.tsv`; thm:modq (q = 31 ∣ n) | match (label N present) | — | — |
| l. 151–152 | "the spectral decision is a Lean theorem only on cyclic groups" | `not_hasSDS_of_cycSearch` (C52, on `ZMod v`) | match | — | cite \lean{not\_hasSDS\_of\_cycSearch} |
| §open-nl | thm:pds gives (n², (n+1)(n/2+1)+1, (n/2+1)(n/2+2)) from NL_n(n/2+1), n = 2^m; m = 3, 4 Lean-checked; m = 6 ours, \lean{O33.hasSDS} | `IsPDS.isSDS_minusZero`; `Answer.N735`, `Answer.N17201`; `O33.isPDS` (1124, 1122), `O33.hasSDS` (Z₂¹², 2146, 1122) | match | NL_n(r) has λ_P = r²+3r−n, μ_P = r²+r, so r = n/2+1 gives λ_P−μ_P = 2 and the printed parameters; m = 6 is `O33.hasSDS` exactly, through a Lean-checked PDS | — |
| Open problems, item 1 | "two primes divide gcd(v,n) … this is the largest type of open case" | tab:opentypes | **false as printed** | TwoPrimes has 666 cases, "e = 2, Sylow not cyclic" 765 (b3: 764) | "… this is one of the two largest types of open case" (or compare the macros in numbers.py) |

Typed numbers: none that should be macros (only v < 500, w > 2, e = 1, 2, 3, 4, m = 3…7, "Table 5").

Counts (open): 21 items; match 10 (McFarland's M, the self-conjugacy needs, e = 1, e ≥ 3, the search labels,
worked-case arithmetic, worked searches, cyclic spectral decision, §open-nl, quotient counts as computed); printed
stronger 3 (self-conjugate even "image exists", McFarland on the contraction, "have solutions"); unverified 2 (odd
exponent, "has not finished"); incomplete 1 (smallexp part 3); computed unlabelled 2 (line identity, decision-17
todo); inconsistent 1 (tab:opentypes N); false 1 (largest type); plus the stale data.

## 3. `method.tex` (§7, Verification)

No numbered statements; claims about what Lean proves, one worked certificate, and numbers. Lean read: `Statement.lean`
(`IsSDS`, `HasSDS`), `Rows.lean` (`Grp`), `SelfConjugacyCheck.lean` (`ScCert`, `Valid`), `BoxCheck.lean` (`BoxKills`,
`ScCert.not_hasSDS_of_boxKills`), `BoxRows/Part01.lean`. Every `\lean{}` name exists. `\ref`s: all resolve today, but
`tab:tests` is defined only in `sections/method.tex`, which this draft replaces (its header says the table moves to the
appendix; `sections/appendix.tex` has no `tab:tests` yet), so after the merge l. 47 dangles unless the table moves with it.

### The numbers are not at p2-baseline-3

- `build/numbers_method.tex` (2026-11-28) was made at **p2-baseline** (first tag): `\baselineCommit` = fc9b1cd, while
  p2-baseline-3 is 291ccac5. `data/method/stats.json` records `"baseline": "signed-difference-sets/p2-baseline"`;
  `numbers_method.py` asserts it equals numbers.py's baseline and now fails. So every library and size macro
  (`\leanRootModules` 2,817, `\leanRootMB` 42, `\leanRowModules` 2,530, `\leanCaseTheorems` 7,987 for 19,017 cases then,
  `\certCases`, `\certMedianBytes`, `\certNinetyBytes`, `\certMaxKB`, `\certMaxCase`, `\build…`, `\search…`,
  `\certExSeconds`) is from the old tag, and l. 83–84 mixes them with numbers.py's baseline-3 `\leanFiles` (3,045),
  `\leanMB` (56) and `\ourRows` (19,082). Fix: rerun `stats.py` (and the build-time extraction) at p2-baseline-3.
- The scope macros come from `data/scope.tsv`, which has changed since: the preview prints 64 / 24 / 35 / 5 and
  19 / 7; the current file gives 81 statements, 64 as stated, 0 special, 17 checker, and 15 / 15 known. See the next
  table: the paragraph itself should go.
- Unchanged at b3: `\certExRows` 500, `\certExBytes` 55 (re-evaluated from the Lean file at the tag, the printed
  values asserted), `\reachCriteria` 34 (`data/reach.tsv` has 34 rows), `\leanVersion`, `\mathlibRev` 4.35.0,
  `\dbCommit` e3bf810.

### Claims

| Place | Printed (short) | Lean / source | Verdict | Difference | Proposed wording (old → new) |
|---|---|---|---|---|---|
| l. 21–27 "Criteria" | of the 64 numbered statements 24 as stated, 35 in a special form, 5 only as checker soundness; "the last column of the table in Appendix app:lean gives the form for each"; of the 19 known results 7 as stated | `data/scope.tsv`; decisions 26, 31 | **contradicts the rule** (and stale) | Decision 31: no scope column, every numbered statement printed as Lean proves it; `sections/appendix.tex` has two columns (Statement, Lean), so "the last column … gives the form" points at nothing. "In a special form" / "only as the soundness of a check" for numbered statements is what decisions 26, 31, 35–39 removed. The paragraph's last sentence is the rule and stands | "\emph{Criteria.} Every numbered statement of this paper is printed in the form Lean proves, with its Lean names in Appendix~\ref{app:lean}; where a more general version holds, it follows as a remark headed \emph{proved on paper} or \emph{proved in} its source, and no case uses it. Of the known results of Section~\ref{sec:prelim}, those not in Lean are such remarks." (drop the five scope macros) |
| l. 12–15 definitions | IsSDS, HasSDS as in §intro; a case read in `Grp ms`, reducible, unfolds to Z_{m₁}×…×Z_{m_r} | `IsSDS`, `HasSDS` (Statement.lean), `Grp` (Rows.lean, `@[reducible]`, `[] ↦ ZMod 1`) | match | — | — |
| l. 17–19 cases and sets | 19,082 cases each a Lean theorem: ¬HasSDS for 18,605, HasSDS for 477; e.g. ¬HasSDS (ZMod 2 × ZMod 188) 304 108 | numbers.tex at b3; N38964 in instances.csv (ChannelRows) | match | 18,605 + 477 = 19,082; (376,304,108): s² = 40804 = 202² | — |
| l. 29–32 "Computed only" | reach by scripts re-implementing the 34 criteria, "validated by reproducing every case each criterion settles in Lean and by never firing on a case with a known set"; open-case searches "labelled … as a complete search or not"; "statistics on the structure of the known sets"; how a set was found | `data/reach-scan/` (not opened); §open-search; §5.6 | incomplete; one claim unverified | (1) the validation claim: not checked here; settled by the validation log in `data/reach-scan/report.md`. (2) The labels are E (exhaustive) / N, not "complete or not". (3) §5.6 computes on our 475 stored sets, not on "the known sets". (4) Missing: the open-case typology (tab:opentypes), the (64,21,8,6) partial difference set search (§5.3), the non-multiplier counts beyond the three Lean-checked sets (§5.6), the coset-vector counts of the worked case | "…; the searches on open cases, labelled in Section~\ref{sec:open} E (exhaustive) or N; the open-case types; the search for $(64,21,8,6)$ partial difference sets of Section~\ref{sec:constructions}; the statistics on the structure of our sets, except the non-multipliers named there with their Lean theorems; and the way a set was found." |
| l. 34–38 axioms | every theorem behind a settled case uses only propext, Classical.choice, Quot.sound; no sorry, added axiom, native_decide; builds with --wfail | `\todo` says the all-constants check is to be rerun at the tag | unverified | a source grep of `lean/` finds no `native_decide`, no `axiom` declaration, `sorry` only in the root's doc comment; the `#print axioms` run at p2-baseline-3 is what settles it | keep, once the rerun is recorded (cite its log in the repository) |
| l. 42–47 certification | each criterion a decidable predicate with a soundness theorem; case files proved by `decide +kernel` | e.g. `BoxKills`, `part01_kills`, `ScCert.not_hasSDS_of_boxKills` | match (in general; a few single cases have their own theorems, e.g. `n464_not_hasSDS`, `TwoTorsion.not_hasSDS`) | "Each nonexistence criterion" is slightly too wide | optional: "Most nonexistence criteria become …" |
| l. 49–64 the example (45,37,21) | row and certificate verbatim; n = 16, s = 31, N = 9, c = 5, q = 4, 121; the kernel's checks; 6 of 8 pairs fail q ∣ s′−Nt₀; (31,3): S₁ = S₂ = 1, ℓ = −2, u = 0, bound −2; (−31,1): S₁ = −10, S₂ = 12, ℓ = −1, u = 1, bound 9 | `BoxRows.part01` entry 2 (`⟨290, [3, 15], 37, 21⟩, ⟨2, 2, 1, [3, 3], 31⟩`), `part01_kills`, `part01_not_hasSDS`, `ScCert.BoxKills`/`Valid` | match | Recomputed: S₁ = (s′−Nt₀)/q, S₂ = (121−2t₀s′+Nt₀²)/q² give the printed values; moments: (1,1) m = 0, 1 ≤ 1 ≠ 0; (−10,12) m = −2, 8 ≤ 8 ≠ 0, both pass, both fail the bound. The kernel's list omits four checks of `Valid`: i > 0, all factors of G positive, \|H\| > 1, k ≠ λ. Notation: prop:box writes ℓ₋, ℓ₊; the draft writes ℓ, u | "… that $2\nmid 9$, $16\mid 37-21\neq0$, $|H|>1$ and $31^2 = 37+21\cdot44$; …"; and "$S_2\le(\ell_-+\ell_+)S_1-N\ell_-\ell_+$", "$\ell_- = -2$, $\ell_+ = 0$", "$\ell_- = -1$, $\ell_+ = 1$" |
| l. 66–69 soundness | `ScCert.not_hasSDS_of_boxKills` gives the hypotheses of `not_hasSDS_of_box`, proved for every finite abelian group; the coset sums would pass both tests for s′ = Σa, t₀ = a(0) mod q | BoxCheck.lean (read) | match | the theorem is stated for `Grp r.ms` with any `Fintype` instance and calls `not_hasSDS_of_box` with the quotient map `quot_surjective` | — |
| l. 73–79 database step | rows written by scripts; reviews compared them with own parsers; Lean cross-check pending (future tense) | `\todo` | no Lean (labelled pending) | — | — |
| l. 101–105 reproduction | `lake build --wfail SignedDifferenceSets` at the repository root checks every settled case "and every statement of this paper" | lakefile.toml at the repository root (worktree root) | match, one word too wide | the remarks proved on paper or in a source are not built | "… every settled case and every numbered statement of this paper …" |
| l. 94–97 what the check caught | reviews found three tool errors; the kernel refused a certificate | R57, R60, R63 (decision 24) | no Lean needed (history) | — | — |

Counts (method): 11 items; match 6 (definitions, cases, certification, example, soundness, reproduction (one word));
contradicts the rule 1 (Criteria paragraph); unverified 1 (axioms, pending rerun); incomplete 1 (Computed only, with
the reach-validation claim unverified); no Lean, labelled 2 (database step, what the check caught); plus the stale
macros (every library and size number from p2-baseline) and the `tab:tests` reference that dangles after the merge.
