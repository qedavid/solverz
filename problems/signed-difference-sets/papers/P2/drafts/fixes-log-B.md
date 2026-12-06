# Fixer B log, fix agenda of 2026-12-06

Files: `sections/census.tex` (Section 10), `sections/searches.tex` (Appendix B), `sections/tables.tex` (Appendix C),
`figures/*`, the generators and `data/`, `refs.bib` additions. Baseline build before the fixes: exit 0, 125 pages,
errors 0, undefined 0.

| Finding | Change | Commit |
|---|---|---|
| R153 F1, decision 1 | `census.py`: `{stem}Verified`, `{stem}NotSettled` per source (Table 15 split as Table 5), asserted to add up to `{stem}Decides` | see git log |
