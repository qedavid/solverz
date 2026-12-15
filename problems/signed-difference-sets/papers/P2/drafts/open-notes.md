# Notes on drafts/open.tex (Open cases, decisions 16, 5d, 19, 27)

Draft of 2026-11-28; replaces `sections/open.tex`. Compiled once inside the full paper (scratch copy of main.tex with
`\input{drafts/open}`, LuaLaTeX, no BibTeX run): no errors, no undefined labels, no overfull boxes.

## Outline

1. Intro (kept): count, order bands, cyclic/non-cyclic, square n, smallest cases; `\todo` for decision 17.
2. 7.1 Why they are open: Table `tab:opentypes` (9 types: cases, smallest, E, N); gcd = 1 (trivial M, no self-conjugate
   prime, self-conjugate primes with even exponents); gcd > 1 (two primes; e = 1; e = 2 cyclic / non-cyclic Sylow; e >= 4
   even; e >= 3 odd), each one or two sentences.
3. 7.2 Searches: when a search counts as exhaustive, labels E/N, outcome table, kernel-time bands of the E cases.
4. 7.3 Worked case (45,33,2) on Z3 x Z15: multipliers, self-conjugacy, p-local tools, quotients, searches on G.
5. 7.4 NL family (kept, plus our Lean-checked m = 6 set `O33.hasSDS`, equivalence to Kohnert's unknown).
6. Open problems (marked: for the discussion section).

## Merging

- Move `open_macros()` from `numbers_open.py` into `numbers.py` (with its imports of `data/open/common.py`,
  `data/open/worked.py`), append its output to `out`; then drop the draft's `\input{build/numbers_open}`.
- Move `\providecommand{\opentype}` to `main.tex` as `\newcommand`, beside `\zrows`.
- Data: `data/open/` holds A9's outputs (`typology.tsv/.md`, `searches.tsv/.md`, `worked.md`, `rules_open/`) and scripts
  (copied 2026-11-28 from `scratch/p2-work/a9/`), plus `extract_worked.py` -> `worked-N280.tsv`. The A9 scripts read
  inputs outside the repo (main folder scratch: merge `decided.tsv`, round 2/4; worktree `scratch/kernel-cost`,
  `scratch/unbuilt`), so they only rerun where those exist; `numbers_open.py` reads only the copies.
- `numbers_open.py` fails loudly if the copies stop matching the baseline's open cases, or if a sentence's premise
  stops holding (worked case smallest; n prime with n = 1 mod exp G; both float searches report none; every gcd-1
  case searched; no open case with a self-conjugate prime of odd exponent).
- Runtime about 7 s (the contraction enumeration of the worked case).

## Macros (build/numbers_open.tex)

| Macro | Value now | What |
|---|---|---|
| `\openCoprime` | 1,139 | open cases with gcd(v,n) = 1 |
| `\opentype{<T>}{<f>}` | | T in TrivialMult, NoSelfConj, SelfConjEven, TwoPrimes, PSimple, PSquareCyclic, PSquareRank, PHighEven, PHighOdd; f in cases, cyclic, smallest, exh, noproof, cut, never, orbits (gcd-1 types: median M-orbits) |
| `\openTrivialMultFixed`, `\openTrivialMultMeet` | 202, 61 | trivial M: some q = 1 mod exp G / the <q> meet in 1 |
| `\openGcdQuotientMult` | 1,371 | gcd > 1 cases with a nontrivial multiplier on G/U |
| `\openSearch{Exh,NoProof,Cut,Never}` (+`Coprime`) | 648, 494, 1,077, 1,218 (244, 154, 741, 0) | search outcome per case |
| `\openSearched` | 2,219 | cases with a search record |
| `\openCertSmallHours`, `\openCertLargeHours` | 1, 60 | band limits |
| `\openExhCert{Small,Mid,Large,Unmeasured}` | 353, 162, 71, 62 | estimated kernel time of the E cases |
| `\openRuleFires`, `\openLeanOutside` | 72, 86 | decision-17 cases (in the `\todo`) |
| `\wkV \wkK \wkLam \wkGroup \wkN \wkSsq \wkS \wkPlus \wkMinus \wkExp \wkOrbits \wkSplit \wkDivisors \wkTwinK \wkTwinLam` | | worked case, recomputed from the key |
| `\wkFib/\wkImg/\wkQuot{Three,Five,Nine}`, `\wkExThree` | 15/6, 9/20, 5/144; (0,5,6) | contractions meeting Lemma 2.3 on Z3, Z5, Z3 x Z3 |
| `\wkCutRuns \wkCutSeconds \wkCutNodes \wkMetricNodes \wkSpecSeconds \wkSpecRank \wkSpecLattices \wkCertHours` | 3, 600, 6.0e8, 9.6e7, 3.6, 8, 22, 0.4 | worked case's searches (`worked-N280.tsv`) |

Mathematical constants inside statements (p + 1 lines, m = 3..7, Z_2^{2m}, GF(256), Table 5) are left as text.

## Missing references (not in refs.bib)

- Dissett, L. A., *Combinatorial and computational aspects of finite geometries*, PhD thesis, University of Toronto,
  2000 (the m = 5 member; text names it without `\cite`).
- Optional: Brouwer's table of strongly regular graphs (the m = 5 row, Dissett's code), if the m = 5 credit should
  cite a source that lists it beside Kohnert.

## Statements whose status is unclear

1. **"Certificate too large".** Used only for E cases with estimated kernel time > 60 h (71). A9's typology calls > 1 h
   "too large"; A12(b) drops the phrase entirely. Which threshold, if any, is for the user. The estimates are for the
   route that decided the case in the merge, which need not be the route of its exhaustive record.
2. **353 E cases with an estimated certificate <= 1 h.** Decision 27 keeps them computational; a referee may ask why
   they were not checked in Lean. The draft only says "we have not built these certificates".
3. **Exhaustive = reviewed reduction.** E admits a reduction "examined in a recorded independent review" (A9: refuter
   SURVIVES). That review is an AI agent's; whether the paper should say so (or count only Lean/published reductions)
   is open.
4. **Decision 17 cases (72 + 86).** Counted as open here; if built before the numbers are fixed, all counts move.
5. **"has not finished at this order"** (contraction + lift, worked case) rests on understanding.md (settles v <= 36;
   times out at v = 39-49 in Python), not on a recorded run on (45,33,2).
6. **"Our implementations of the criteria of Table 4 find no contradiction"**: the 41 reach-scan mirrors; three ran
   partially on the open cases (C91S, RuleT, RuleT79) but all covered (45,33,2), the first case in file order.
7. **gcd > 1 types: "do not decide these cases", "on these cases they have solutions"**: true in the sense that the
   cases are open after every applied criterion; not a proof that each condition is satisfiable case by case (the
   72 rule-fire cases are exceptions, see 4).
8. **"need the p-part of n to be large against the Sylow p-subgroup"**: A9's summary, a heuristic.
9. **O33.hasSDS** postdates the baseline tag (completeness review): the tag must move or the clause cite the commit.
   Kohnert's m = 6 row was read in the author's updated PDF, not the printed DAM version (R104 caveat).
10. **Spectral decision "in the manner of Baumert" on non-cyclic groups**: the ant engine's A3; reviewed on gcd > 1
    rows only, Lean only on cyclic groups (C52). The draft says both.
