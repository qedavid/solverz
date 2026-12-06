# Fixer B log, fix agenda of 2026-12-06

Files: `sections/census.tex` (Section 10), `sections/searches.tex` (Appendix B), `sections/tables.tex` (Appendix C),
`figures/*`, the generators and `data/`, `refs.bib` additions. Baseline build before the fixes: exit 0, 125 pages,
errors 0, undefined 0.

| Finding | Change | Commit |
|---|---|---|
| R153 F1, decision 1 | `census.py`: `{stem}Verified`, `{stem}NotSettled` per source (Table 15 split as Table 5), asserted to add up to `{stem}Decides` | see git log |
| Decision 1, R152 F1, F8, R153 F1, R152 F15 | 10.1: "settle" (our answer in Lean, credited to the first public record), "verify" (another source's set or published result in Lean, credited to it), "not settled here" (neither); "we settle 105 of them as well and verify \gordonVerified{} more"; version 2.0 named as the state of 12 November 2026 with our corrections of 9 November (F15); Gordon's table cites both versions; 10.2: the other 3,313 split into 252 verified and 3,061 not settled; Table 5 rows "Settled here", "Verified here, decided elsewhere", sketch row dropped (\openClaimSketch = 0, asserted in `census.py`); Table 15: columns Settled here / Verified here / Not settled here from the new macros, sketch evidence dropped; Figure 1 legend and caption (F8); Figure 5 legend, caption and row "Verified here" (`figures.py`) | docs: P2 settled, verified and not settled here used one way |
