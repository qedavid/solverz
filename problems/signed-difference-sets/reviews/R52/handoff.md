# Handoff: refuter on C47 (brief 2)

**Done (2026-11-16).** report.md is complete: findings 1-5, literature, what was attacked, verdict SURVIVES (theorem and
the 3 row certificates; scope: 3 rows, not 11). Nothing running.

Scripts (scripts/): mirror.py + negtest.py (row-module mirror; mirror.out, negtest.out); orbit_exhaust.py + run_all.py
(prime-v exhaust; targets.out, controls.out); general_exhaust.py + run_general.py (any v; gtargets.out, gcontrols.out).
Python needs numpy (run without -I, e.g. `python run_all.py <instances.csv> targets N60164`).
