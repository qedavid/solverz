# E37 N51446 and N53236: our own re-run of R89's RM orbit exhaust

**Tests.** Whether N51446 SDS(429,357,249,[429]) and N53236 SDS(434,416,160,[434]) have a set fixed by RM's fixed-translate group T ([R89](../../reviews/R89.md) T1 finding 4: the refuter's single run found none) · **Uses.** C1, C2; RM (ramified multipliers, R89 SURVIVES; Miller arXiv:2511.10231 Thm 7) with its fixed-translate subgroup T = Hall_{v'}(M*)⟨t⟩ · **Scope.** the two rows, with R89's two positive controls · **Decides.** WP1.20: our own run of R89's engine; if it confirms no set, the two R89 search records become exhaustive (`papers/P2/data/open/late.tsv`). Computed, not in Lean.
**Command.** From this folder: `python rm_groups.py N3408,N1216,N51446,N53236 > in3.txt` (R89's script; only its default path changed, it also takes the problem folder as a second argument), `rustc -O ../../reviews/R89/exh.rs -o exh.exe` (unchanged), `exh.exe 2000000000 1000 < in3.txt > exh3.out`. Second engine: `x_group_orbit_exhaust` (E35) on `ours_in.txt` (the same T) with cap 2·10⁹ · **Commit.** this folder; `reviews/R89/exh.rs`; `solver/src/bin/x_group_orbit_exhaust.rs` · **Date.** 2026-12-01.
**Inputs.** `instances.csv`.
**Validated.** Positive controls in the same run: N3408 SDS(126,96,32,[126]) 24 sets and N1216 SDS(80,72,36,[80]) 16 sets, every one rechecked as D D⁽⁻¹⁾ = n + λG on the full group (R89's counts). T recomputed: |T| = 15 for both rows, 45 and 42 orbits (R89's). The second engine is E35's (validated there on 117 `exists` rows) and finds a set on both controls.
**Machine, Runtime.** Ryzen 7 3700X, one process, below-normal priority, a few MB · `exh.exe` 29 s and 14 s; second engine 49 s (N53236) and 1,353 s (N51446).
**Checked.** R89 (the same engine and pipeline, run by the refuter; this is our run of it).

**Outcome.** (`exh3.out`) **N51446: 0 sets, 13,359,118 nodes, done; N53236: 0 sets, 9,253,080 nodes, done** — node counts equal to R89's forward run (1.3e7, 9.3e6), so this repeats the search, not just the verdict. Second engine (`ours3.out`): N53236 none (51,129,823 nodes), N51446 none (1,382,844,834 nodes), both complete. Both rows: no SDS, given RM and the fixed-translate step (R89).
**Data.** `in3.txt`, `exh3.out`, `ours_in.txt`, `ours3.out`.

## Limits

- Not in Lean (RM and the orbit search are computed; RM is reviewed, R89 SURVIVES).
- N51446 is also `E` by other exact records (E32 Lat5, R53's join); N53236's only exhaustive record is this one.
