# Handoff, brief 4 (exact second engine for the ANT round)

Started 2026-11-16 14:19, finished 17:30. Nothing is running; no process of mine is left.

## State: finished
- Verdict SURVIVES; 0 disagreements. The full text was handed back as the final message: the harness refused a report
  file at the end ("subagents return findings as text"), so `report.md` here holds only sections 1-6 as written
  during the run. The orchestrator saves the final message over it.
- `checked.tsv` is final and merged (1,561 lines: 59 set, 1,033 list, 54 spot, 18 latmin, 30 variant, 14 a4list,
  23 a1row, 330 row). `logs/summary.txt` = output of `python summ.py` (all numbers of the final message).

## Files
- `xeng.py` (exact lists), `xrow.py` + `xsearch.rs` / `xsearch2.exe` (row decision; build: `rustc -O -o xsearch2.exe
  xsearch.rs`), `their_eng/` (unchanged copy of the target's eng/*.py and *.exe, needed because it writes temp files
  next to itself), `their_list.py`.
- Drivers (all resumable, they skip what `checked.tsv` has): `cmp_batch.py`, `spot_ideals.py`, `hook_latmin.py`,
  `hook_a1.py`, `variants.py`, `a4_rows.py`, `row_batch.py`, `row_pass2.py`, `check_sets.py`; then `merge_final.py`
  (only when nothing else appends) and `summ.py`.
- Self-tests: `t_basic.py`, `t_ideal.py`, `t_stab.py`, `t_row.py` (outputs in `logs/`).
- `patch_*.py`: one-off edits already applied to `xeng.py`, `xrow.py`, `xsearch.rs` (kept as a record).
- `queue*.sh`: the run order used; `ps_mine.ps1 [-kill]`: list / kill my processes.

## To continue (machine time only)
- more rows: `A1STEP=1 python row_batch.py 0 1 90` (393 `none` rows not tried yet), then `python row_pass2.py 150`
  for the rows cut, then `python merge_final.py`.
- more lists: `MIND=200 python cmp_batch.py 0 1 300 300` (87 lists with phi(M) > 200), `python spot_ideals.py 0 1
  150 2 9 60`.
- deleted as regenerable: `lists/` (cached lists), `tmp/`, `__pycache__`.
