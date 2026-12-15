# Handoff (validation of T1399), 2026-11-15

Done; nothing is running. `validation.md` is the result (verdict VERY LIKELY TRUE; yield 85 dead / 1,394 alive / 557 cut
of 2,036). `notes.md` is the log; `step1.md` is the derivation section on its own.
Open ends, in order of value:
1. The 557 cut rows: better engine for `yield_filter.py` (memoise or meet-in-the-middle over orbits; value sets for p >= 7).
2. A second engine for the 75 dead rows beyond the ten (`dead_rows.tsv`).
3. The join of channels and contraction (the 1,394 alive rows); untested by anyone.
4. Gordon's sets for N1181, N1216, N3408 are not in the repo (direct test not run on them).
Launcher: `run_low.sh <out> <cmd>`; census: `yield_filter.py all <from> <to>` over `open_hypothesis.tsv`.
