# P2 rework after the user's read (R1 to R9, 2026-12-13)

Decisions: `review-decisions.md`, last block. Occurrence map: `rework-map.md`. Paths relative to `papers/P2`.
Build: `python -I scratch/paper-build.py rework` from the problem folder, after each decision.

## R1 Figure 1 from version 2.0

- `figures.py`: the bars are now the cases open in version 2.0 (`numbers.split`'s reference), by band, in three
  segments: settled here (`split.ours`), verified here (`split.published` + `split.johnson`), not settled here
  (`split.still_open`). He and Wu's and the v1.2 segments are gone. The number above each bar is the count open in every
  source, from census.py's `unionOpenBand{A..E}`. The y-axis end is computed (`figOpenYmax`); `figOpenOther` (unused) is
  gone.
- Asserts: totals against `openAfterHeWu` = `gordonVtwoOpen`, `ourRows`, `sieveElsewhere` = `correctionsOpen` +
  `johnsonCertified`, `stillOpen`; per band: the three segments sum to the band's cases open in v2.0 (counted apart),
  not settled here = `openBand{A..E}`, open everywhere <= not settled here; the band labels sum to `unionOpen`.
- `figures/open.tex`: the plot and legend (three segments); the caption names only what the bars show. Deleted from the
  caption: v1.2's open count, He and Wu's count, v2.0's decided count, the settled/verified/open-everywhere counts. All
  are in 10.1 (history) or Table 5 (10.4); nothing moved.
- `latexmkrc`: comment only (figures.py now also reads build/census.tex; it already ran after census.py).
- `sections/introduction.tex`: "shows the open cases by group order, before and after" -> "shows these cases by group
  order" (the figure no longer shows a before).
