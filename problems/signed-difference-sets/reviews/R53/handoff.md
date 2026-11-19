# Handoff: brief 3 (independent check of the join)
2026-11-16, done at ~17:50. Nothing running; all runners and engine processes of this folder stopped.
- report.md: final (verdict SURVIVES; Findings 1-6; refuter questions; files).
- checked.tsv: final (rebuild: python fill_checked.py). Coverage tables: python sample/summarize_all.py.
- If resumed: the undecided rows are listed in report.md Findings 5 and 6; rerun them with
  sample/run2.py <rows.tsv> <out.tsv> <sec1> <sec2> <workers> (binary ind/ind12.exe), then fill_checked.py.
