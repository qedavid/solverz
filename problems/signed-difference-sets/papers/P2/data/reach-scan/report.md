# Reach scan (2026-11-27), saved by the researcher from the agent's final message

**Method.** `run.py` (the coverage `run.py` with parallel parts) runs each rule on all 66,460 `none` and 646 `exists` rows at below-normal
priority with a per-row time limit; `registry.py` imports `scratch/coverage/rules.py` unchanged; `newrules.py` adds the new criteria by importing
their `solver/` generator functions (no generator run as a script); `own.py <rule>` checks a rule on its own Lean rows; `analyze.py` builds
`reach.tsv`. A stopped scan's reach counts only a complete prefix v ≤ V (`instances.csv` is ordered by v). Raw results: `matrix/<rule>.tsv`.

**Validation.** No rule fired on any `exists` row. Every mirror rule reproduces all its own rows (C5 and C13 share a module: together 6,071/6,071).

**Complete scans (reach over all `none` rows).** The 28 mirror criteria (see `reach.tsv`; changes since 2026-11-23: C69 691 → 704, C70 121 → 128,
C72 with its p = 2 form 2,217, no `exists` hit now that N63320 is `none`); new: C96 214 (own 26/26), C89 72 (25/25), C91 plain bound L0 4,279
(37/37; every g of odd prime order, C9's group or C73's group under RamList's conditions on every row), C39 9,613 (52/52; every Ma quotient and
level as `x_ma_iterated`, accepted by `macountrows.kills`), C46 7,238 (77/77; every maximal Ma quotient, level 0, both signs, LP weights made exact
and accepted by `macosetcountrows.kills`), C93 58 (13/13; r ≤ 3 only, 2 time-outs N16775, N16819), C26 via the halved row 1,555 (89/95; the 6
misses need an orbit search for the halved row).

**Partial scans (prefix only).** C91 with signs (L1/L2): 6,890 on v ≤ 242; rule T general form (C83): 368 on v ≤ 110; rule T on Z_p × Z_pr
(C79/C86): 357 on v ≤ 291; C26 via the halved row with the orbit search: 2,552 on v ≤ 485. Not scanned: Rule Q's narrow, relax, bits and Q2
variants. To finish a part: `python run.py <workers> <cap> <rule>.s<i>of<N> …` in this folder, after deleting that part's file.

**Caveat.** The large new reaches (C39, C46, C91 L0) probably overlap heavily with C21 and C7; overlap not computed.
