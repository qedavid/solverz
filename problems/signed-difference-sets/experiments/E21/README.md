# E21 Cross-tables: independent Rust re-check of E20

**Tests.** E20's hits, by a second implementation of 16 of its rules · **Uses.** C5, C8, C9, C13, C14, C21, C23, C27, C29, C32, C35, C59, C64, C72, C91, C96 · **Scope.** E20's tables t1, t2, t4, t5 (not t3); t4 at every v, not only v ≤ 100,000 · **Decides.** An E20 hit that E21 also finds rests on two implementations written apart; an E20 hit E21 misses with a rule it implements would be a defect in one of them; an E21 hit E20 lacks is checked by a third route before it is used. Computed, not in Lean.
**Command.** From the worktree root: `cargo build --release -p signed-difference-sets --bin xcheck_tables`, then `xcheck_tables <ds.json> <cwm.json> <ah_table.tsv> <out> <threads> [targets]` (Runs) · **Commit.** `b803ac7f` (`solver/src/bin/xcheck_tables.rs`) · **Date.** 2026-11-29 – 2026-11-30 (recorded 2026-11-30)
**Inputs.** As E20: `ds.json` @ `e936aab`, `cwm.json` @ `a0b0e52` (`../E20/data/cwm.json`), `../E20/t1/ah_table.tsv`.
**Validated.** Self-test; no fire on 33,668 existing entries; fires on known-none entries, including 8 of Tan's 11 published nonexistences (Validation).
**Machine, Runtime.** Ryzen 7 3700X · re-run at recording, 6 threads: see Runs.
**Checked.** `verify_c29.py`, `verify_c91s.py` on the hits E20 lacks; R112 reviewed E20, whose hits this reproduces.

**Outcome.** No fire on an existing entry. Reproduces 8,551 of E20's 9,120 open hits (93.8 %): t1 14/14, t2 664/1,176, t4 3,746/3,790, t5 4,127/4,140. Per implemented rule it finds every E20 hit of that rule; all 569 misses are hits only by rules E21 does not implement. Beyond E20 it finds 8 + 4 + 45 + 134 hits (t1, t2, t4, t5), from rules or rows E20 did not finish, each re-checked.
**Data.** `out/<t>.tsv` (every fire: key, status, rule, witness), `out/<t>_summary.txt`, `out/<t>_compare.tsv` (per key: in E20, in E21, rules), `out/t4_c91l0.tsv`.

Recorded after the run: the re-check was exploration in `scratch/xcheck-rs/` (log: `run-log.md`, verbatim).

## Question

Do E20's hits survive an implementation that shares no code with it? E20's rules wrap the Python generators in `solver/` and the reach-scan mirror; E21 was written from the Lean statements and P2's printed statements without reading E20's scan code, the rule generators, the registry or any `rows.tsv` (its header and `run-log.md`). Only the Arasu–Hollon transcription is shared (no other machine-readable source).

## Method

`xcheck_tables.rs` (one file, standard library only) parses the tables itself (Gordon's JSON line by line; the fold Z₂ × H → H; the improper-CW rule; AH's marks), enumerates every quotient of each group by isomorphism type, and runs per entry:

| Rule | Lean | E21's form |
|---|---|---|
| C5, C13, C14, C23 | `not_hasSDS_of_selfConj`, `not_hasSDS_of_moments`, `not_hasSDS_of_box`, `not_hasSDS_of_compositeModulus` | self-conjugate modulus on every quotient; coefficient multisets by enumeration |
| C8 | `not_hasSDS_of_supportParity` | odd v: (n−k)² − (n−k) + 1 < v |
| C21, C29 | `maRule`, `maCombRule` | Ma quotient Z_{p^j} × K, with an extra self-conjugate Q for C29 |
| C27, C32, C35 | `IsSDS.totient_mul_le`, `…_of_descent`, `…_of_chain` | field descent on cyclic quotients |
| C59 | `IsSDS.wilbrink_two` | |
| C64 | `LineBlocks.not_hasSDS_data` | |
| C72 | `not_hasSDS_of_confineRow` | cyclic Z_m only, t = 1 + pw |
| C91L0, C91S | `not_hasSDS_of_qRow`, `not_hasSDS_of_signRow` | Rule Q with C9's multiplier group (`IsSDS.exists_translate_fixed'`) on any abelian group, v ≤ 5,000 (`none` rows v ≤ 400; `XCHECK_QVMAX` overrides) |
| C96 | `IsSDS.cube_rule` | |

Not implemented: C7, C26half/C26halfOrb, C46, C72two, C76, C89, RuleT/RuleT79 (and the rules that never hit). `solver/README.md` lists the binary.

## Runs

The original runs used intermediate builds (`run-log.md`: run 1–4). At recording the committed source (`b803ac7f`) was rebuilt and re-run on the same inputs; its outputs are the ones committed here:

| Output | Command (targets, env) | Re-run time (6 threads) | Original |
|---|---|---|---|
| `out/t1.tsv`, `out/t2.tsv`, `out/t5.tsv` | `selftest,t1,t2,t5` | t1 0.1 s, t2 389 s, t5 102 s | t1 0.1 s, t2 264 s, t5 95 s (12 threads) |
| `out/t4.tsv` | `t4`, `XCHECK_QVMAX=2000` (Rule Q at v ≤ 5,000 on all of t4 took > 45 min) | 198 s | 212 s (12 threads) |
| `out/t4_c91l0.tsv` | `t4`, `XCHECK_ONLY=c91l0_keys.txt` (E20's 12 C91L0 hits with 2,000 < v ≤ 5,000) | 81 s | 87 s |

Re-run 2026-11-30 18:46–18:59 (binary built from `b803ac7f`, below-normal priority): `t2.tsv`, `t4.tsv`, `t5.tsv`, `t4_c91l0.tsv` and the fold map are byte-identical to the original runs (`scratch/xcheck-rs/out3`, `out5`); `t1.tsv` equals the original (run 2, before C72 existed) plus 26 C72 fires, all on `none` rows. `t5_fold_map.tsv` (2.6 MB) is not committed: it is E20's fold again, in E21's format, and the run rewrites it. To repeat: `xcheck_tables <ds.json> ../E20/data/cwm.json ../E20/t1/ah_table.tsv out 6 selftest,t1,t2,t5`, then `XCHECK_QVMAX=2000 xcheck_tables … out 6 t4` and `XCHECK_ONLY=c91l0_keys.txt xcheck_tables … out5 6 t4`, whose `out5/t4.tsv` is `out/t4_c91l0.tsv`.

The comparison: `python compare.py t1`; `python compare.py t2`; `python compare.py t5`; `VMAX=100000 python compare.py t4 t4 t4h` (E20's t4 scope); `cover.py` prints E20's hits greedily by rule. They reproduce the original `*_compare.tsv` files exactly.

## Validation

- **Self-test** (every run): number theory unit cases; DS(416,166,66,[2,2,104]) hit by C13 and C14 (quotient Z₂×Z₂×Z₂₆, q = 5); no rule fires on the Paley-type DS (11,5,2), (16,6,2) on Z₂⁴ and Z₄², (64,28,12) on Z₈².
- **No fire on existing entries:** t1 281, t2 1,108, t4 31,551 (all v), t5 728; 33,668 in all.
- **Fires on known-none entries:** t1 619 of 662 (`none` here excludes Tan's 11, which E21 keeps as open: it fires on 8 of them, `out/t1_compare.tsv`); t2 9,216 of 11,808 `No` CWs; t4 1,476 of the 3,472 `No` DS with v ≤ 3,000.
- **Hits E20 lacks, re-checked by a third route:**
  - C29 (19 t4 and 350 t5 keys E20's C29 missed; 5 and 128 of them hit by no E20 rule): `python verify_c29.py t4`, `… t5` re-derive MaCombRule's hypotheses from the witness by brute force: all hold. Hand check SDS(19530,8649,0,[3,6510]) in `run-log.md`. E20's C29 missed them (cause not found; its code was not read).
  - Rule Q (t2 4 entries, t4 40, t5 6): `verify_c91s.py` (a plain-Python set DP) finds all 4 CW (CW(516,11) m = 172, CW(684,13) m = 57, CW(828,13) m = 12, CW(912,13) m = 76) and 4 of the DS (DS(1189,297,74) m = 41, DS(1012,337,112) m = 253, DS(1221,245,49) m = 111, DS(1313,288,63) m = 101) unreachable, and reaches its controls CW(7,2), CW(13,3), CW(31,5), CW(21,4), (1023,511,255), (781,156,31), (400,57,8) (m = v). The other 36 t4 and 6 t5 Rule Q extras are not re-checked: E20's C91S on t4 stopped at row 200 and never ran on t5.
  - t1's 8 extra are Tan's Table 4 entries, published nonexistence (E20 files them as `none`).

## Results

| Target | E20 open hits | E21 on E20's rows | both | E20 only | E21 only |
|---|---|---|---|---|---|
| t1 (AH minus Tan) | 14 | 14 | 14 | 0 | 0 (+8 on Tan's rows) |
| t2 (CW) | 1,176 | 668 | 664 | 512 | 4 |
| t4 (DS, v ≤ 10⁵) | 3,790 | 3,779 + 12 | 3,746 | 44 | 45 |
| t5 (fold) | 4,140 | 4,261 | 4,127 | 13 | 134 |

- E20-only, by rule (none of them implemented in E21): t2 RuleT 303, C26halfOrb (+RuleT) 168, C26half 31, C72two 5, C46 3, C7 2; t4 C7 28, C89 10, C76 6; t5 C76 11, C89 2.
- On t4 at every v E21 hits 21,536 of 102,719 open DS entries (`out/t4_summary.txt`); E20 scanned only v ≤ 100,000 directly.

## Limits

- 16 rules; E20's RuleT-only, halving, C7, C46, C72two, C76 and C89 hits have no second implementation.
- Rule Q only for v ≤ 2,000 on t4 (12 keys up to 5,000), v ≤ 5,000 elsewhere; C72 only on cyclic groups.
- Shares E20's AH transcription, and the bridges (DS, CW, fold → `HasSDS`) are E20's arguments re-implemented, not proved in Lean.
- Not reviewed on its own; R112 reviewed E20.

## Review

[R112](../../reviews/R112.md) (E20's pipeline, SURVIVES). E21 itself has no Review; its extra hits are re-checked by `verify_c29.py` and `verify_c91s.py` only.
