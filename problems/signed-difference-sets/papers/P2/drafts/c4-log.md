# C4 log: the new §5 (A prime dividing n once), 2026-11-30

Agent's progress notes; the researcher commits.

## Read
frame.md (all), c1-, c2-, c3-log, preliminaries.tex, counting.tex, characters.tex, results.tex (all), moved-from-s2.tex,
moved-to-appB.tex (opening), technical.tex (opening, `prop:modqsplit`), placement.md (§5 block), build/reach-s5.tex,
appendix.py, overview.py, claims C59, C95, R106 (head), `WilbrinkTwo.lean`, `WilbrinkQuot.lean`, `ModQ.lean`,
`HalvingParams.lean`, `Tests/MaNonCyclic.lean`.

## Done
- `sections/primeonce.tex` (new): `\section{A prime dividing n once}\label{sec:family5}`, input in `main.tex` after §4.
  The moved part was cut by a script from `results.tex` (old lines 40–163), so statements and proofs are verbatim.
  - Opening (new): Turyn and Ma say nothing at p ∥ n; the one section organized by hypothesis; the two classical tools;
    ours (slice lemma, rules P, W, R); pointer to `tab:reach-s5`.
  - 5.1 The classical results (`sec:primeonce-classical`): `thm:modq` (Result) with a paragraph on its use (the two
    alternatives; pointer to `prop:modqsplit`); `thm:wilbrink` (Result), a credit sentence, a proof for signed difference
    sets (new text, the route of `WilbrinkTwo.lean`), its count (`\zrows{Z82}`), one sentence for C95.
  - 5.2 The slice lemma (`sec:slice`): a two-sentence lead-in (from the old opening), then verbatim: the notation,
    `thm:slice` with proof, `cor:ruleP` with proof, `ex:ruleP`, `cor:ruleW` with proof and its search sentence,
    `thm:ruleR` with proof and its credit paragraph, `ex:ruleR`, `rem:sliceh`, the credit paragraph of the family.
  - The close: an unnumbered paragraph naming `prop:modqsplit`, then `\input{build/reach-s5}`.
- `sections/results.tex`: the subsection "A prime dividing n once" removed (label `sec:res-slice` dropped; nothing
  referred to it). It keeps its opening, the old overview table and the §6–§7 subsections; it is now §6.
- `sections/moved-from-s2.tex`: `thm:modq` and `thm:wilbrink` removed. Left: Table known, the multiplier and field
  descent blocks (C5).
- `prop:modqsplit` is in `technical.tex` (B, "Mod-q vanishing") already: left there; `moved-to-appB.tex` untouched.
- Reference words "Theorem" → "Result" for `thm:modq` (preliminaries, technical ×2, one inside the proof of
  `prop:modqsplit`, results, method, tables) and `thm:wilbrink` (preliminaries, tables). `technical.tex` opening names
  `sec:family5`.
- `appendix.py`: SECTIONS has `primeonce`. `overview.py`: LEAN_TEXT, LABEL_TEXT have it; RESULTS has `thm:modq`,
  `thm:wilbrink`. No other script change.
- §4 (`sections/characters.tex`): `rem:halving` rewritten; `rem:ma-noncyclic` cites the Lean decomposition (below).

## Statements: text old → new
No statement body changed.
| Label | Lean | Old | New |
|---|---|---|---|
| `thm:modq` | `IsSDS.charSum_mul_charSum_neg` | Theorem | Result, same heading and text |
| `thm:wilbrink` | `IsSDS.wilbrink_two` | Theorem, no proof | Result, same heading and text; followed by a proof for signed difference sets |

Remarks (not Lean-matched statements before):
| Label | Lean | Old | New |
|---|---|---|---|
| `rem:halving` | `IsSDS.exists_halving_params`, `exists_halves_params` | "[proved on paper] The integers k′, λ′ and k″ always exist: the proof shows 4 ∣ k + λ, 2 ∣ λ and, in the second part, 4 ∣ k − λ. Lean takes them as hypotheses." | no heading; the theorem takes them as hypotheses, they always exist; 2 ∣ λ for every h of order 2, without the parity hypothesis; under it 4 ∣ k + λ and k + λ ≥ 0 (first Lean name); in the second part 4 ∣ k − λ is the hypothesis 4 ∣ n, not a conclusion, and k″ ≥ 0 from λ ≤ k (second Lean name) |
| `rem:ma-noncyclic` | `Tests.MaNonCyclic.sds981_eq_subgroup_sum` | "(a direct computation; proved on paper)" | "(\lean{Tests.MaNonCyclic.sds981\_eq\_subgroup\_sum})"; the rest unchanged ("open" stays; the 441 count stays "computed, not checked in Lean") |

Lean read: `HalvingParams.lean` (both theorems; `exists_halves_params` has `hn : 2² ∣ k − λ` as a hypothesis and uses
`IsSDS.lam_le`), `Tests/MaNonCyclic.lean` (`shiftedSubgroup u x` is the coset x + ⟨u⟩; the four terms and signs match the
display), `WilbrinkTwo.lean` (statement and module doc), `WilbrinkQuot.lean` (`IsSDS.w2q`, `w2q_counts`), `ModQ.lean`.
Both new files are imported in the root.

## New prose and what it rests on
- Opening: "Results turyn and ma give congruences modulo p⁰" (their hypotheses p^{2j} ∣ n, p^{2b} ∣ n); only Turyn and Ma
  are named, not all of §4 (`thm:sylow` says something at p ∥ n when p ∣ v). "Both are published for difference sets and
  are character arguments" (§2.4 lists both).
- After `thm:modq`: ψ(D^(−1)) = ψ^(−1)(D); the alternatives as linear congruences (as `prop:modqsplit` states them).
- Wilbrink credit: "Wilbrink's for planar difference sets, extended by Arasu" (C59's corrected credit: Wilbrink 1985
  λ = 1, Arasu 1987 λ odd; neither paper read here; "λ odd" not printed).
- Wilbrink's proof: the module doc of `WilbrinkTwo.lean` written out (a translate fixed by 2; A² = A, B² = B by
  Frobenius; AB = 0 by Result modq; A = B = 0 would give 4 ∣ n by the Teichmüller lift; A + B = 1; inversion; the count).
  Checked by hand; not a new claim.
- C95 sentence: `IsSDS.w2q`, `IsSDS.w2q_counts` (ω = (|H| ± 1)/2, ω ≤ k, ω ≡ k mod 2, ω ≤ n + λc ≡ ω mod 4; the count
  for odd c is left out); "ours" (C95 credit); "excluded no case that was still open" (C95: no open row). The number 20
  (re-proved rows) is not printed: no macro.
- Close: what `prop:modqsplit` does, in the words of its own text.

## Not as frame.md says, or open
- Length: §5 is pp. 16–19 of build/main.pdf, about 3 pp of text plus the table (frame: ≈ 2.5 pp); Wilbrink's proof is
  ≈ 0.3 p of it.
- `thm:wilbrink` and `ex:ruleR` cite `thm:mcfarland`, `thm:exempt`, `thm:kronecker`, `thm:ramified`, `prop:ruleT`,
  which are still in the holding file / `results.tex` (§6) as Theorems: the reference words change at C5.
- `ex:ruleR` still ends "No criterion of Table~\ref{tab:reach} excludes it" (the old overview table, now in §6), right
  after "rule T also settles it": verbatim; retarget with the other Examples when the old table goes (C6).
- The count sentence "…settles \lrows{G3RRows} cases, and rule P settles \lrows{G3Rows} cases" stays after `thm:ruleR`
  (verbatim), not next to `cor:ruleP`.
- `rem:sliceh` is verbatim (headed "proved on paper"; the Butson consequence "is known … public, though not yet
  reviewed", with the footnote); R106 is not cited by number in the paper.
- frame.md list L still lists `rem:halving`; frame.md not edited.
- Drafts not touched: `drafts/open.tex` (136) says "Theorem~\ref{thm:wilbrink}"; change when merged (C8).
- `build/known.tex` (old Table known, still printed in §6) lists both results as before.

## Build
`python appendix.py`: 83 statements, 12 cite General/ (rows of `thm:modq`, `thm:wilbrink` now "Result", in §5's place).
`python overview.py`: 27 criteria, 23 known results, 68 rows in 5 reach tables. `latexmk`: exit 0, 53 pages (52 before),
no LaTeX warnings, no undefined references, 36 box notices (38 before), none from `primeonce.tex`. §5 is pp. 16–19 (5.1
p. 16, 5.2 p. 17, table p. 19); statements 5.1–5.9. Pages rendered to build/c4/p-16…19.png (and s4-11, s4-12 for the two
§4 remarks) and read. The scripts used are build/c4/assemble.py and edit.py (git-ignored).
