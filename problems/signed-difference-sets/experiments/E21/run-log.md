# xcheck-rs: independent Rust re-check of the cross-table hits (exploration, nothing counts)

Started 2026-11-29. Code: `solver/src/bin/xcheck_tables.rs` (new binary). Not read: stage2 scan.py/common.py,
data/reach-scan/registry, solver/*.py (rule row generators), any rows.tsv.

## Sources
- ds.json @e936aab, cwm.json @a0b0e52: main repo `problems/signed-difference-sets/scratch/crosstables/data/`.
- Arasu–Hollon: only `stage2/t1/ah_table.tsv` exists outside the PDF (no PDF text tool here) -> used, flagged.

## Old hit coverage (cover.py, greedy over stage2/t*/out KILL/open)
- t4 (3,790): C13 2712, +C23 537, +C21 231, +C96 140, +C64 48, +C59 34, +C7 30, +C29 22, +C91L0 19, ...
- t5 (4,140): C21 2415, +C23 777, +C14 571, +C35 187, +C29 134, +C72 43, +C76 11, +C89 2
- t2 (1,176): C91S 574, +RuleT 427, +C26halfOrb 91, +C23 36, +C35 25, ...
- t1 (14): C91S 12, +C14 2

## Rules chosen and their statements
(see report; filled as implemented)
- Implemented (run 1, 2026-11-30): C5, C8, C13, C14, C21, C23, C27, C29, C32, C35, C59, C64, C96, C91L0 (cyclic only).
  Quotients: every iso type (per prime a sub-partition). Binary copy used: scratch/xcheck-rs/xcheck_run1.exe.
- Run 1 results (out/, compare.py): no fire on any exists row (t1 281, t2 1,108, t4 31,551, t5 728). Fold reproduces
  728 exists + 35,310 open keys. Per rule identical to the old hit lists for every implemented rule except C29:
  t5 +350 rule-level (128 case-level new), t4 (v<=1e5) +19, t2/t1 equal. Hand check SDS(19530,8649,0,[3,6510]):
  H = Z434 (Z31 x Z14), 31 = 3 mod 14 s.c. (3^3 = -1 mod 14), b = 1; q = 3, 3^15 = -1 mod 7 and mod 31, so s.c. mod 434;
  p^b Q = 93 > 2c = 90: kill valid under MaCombRule's hypotheses. Old scan missed it (cause unknown, its code unread).
- DS(416,166,66,[2,2,104]) reproduced: C13/C14 on H = [2,2,26], q = 5, c = 4.
- Next: Rule Q on any abelian group (L0 + signed DP, not_hasSDS_of_qRow / false_of_cert), then C72/C76/C89/C7 if room.
- Run 2 (xcheck_run2.exe: + Rule Q L0/signed on any abelian group, v <= 5000, none rows v <= 400): t1 done: 0 exists
  fired; all 14 old hits found; 8 new-only (C91S 6, C21/C35 AH-[2,32]-64, C27/C35/C91 AH-[3,27]-49), none of them in
  the old hit lists; my t1 open = 79 (Tan Table 4's 11 not removed: I cannot read Tan's table), so they are likely Tan rows.
- verify_c29.py (independent brute force of MaCombRule's hypotheses from the witness): all 350 (t5) + 19 (t4) extra C29
  hits hold.
- C72 added (cyclic Z_m, ConfineCert with t = 1 + pw); solver/README.md line added.
- Run 2 t2: 0 exists fired; C91S reproduces all 574 old hits + 4 new (CW(516,11) m=172, CW(684,13) m=57, CW(828,13)
  m=12, CW(912,13) m=76: even or composite orders); verify_c91s.py (plain Python set DP) confirms all 4 unreachable and
  reaches (A,B,T) on CW(7,2), CW(13,3), CW(31,5), CW(21,4). C91L0 41 = 41.
- Run 3 (xcheck_run3.exe, out3/): all targets with C72 + Rule Q; started 2026-11-30.
- Run 3 t5 (95 s): 0 exists fired; C72 68 = 68 old; C91L0 2, C91S 6 new (old never ran heavy rules on t5h);
  old-only 13 cases: C76 11, C89 2 (not implemented).
- Run 3 t4 killed after ~45 min (Rule Q on DS v <= 5000 too slow); run 4: t4 with XCHECK_QVMAX=2000.
- Run 4 t4 (XCHECK_QVMAX=2000, 212 s): 0 exists fired (31,551); v <= 1e5: both 3,734, old-only 56, new-only 45
  (C29 5, C91S 40: old C91S on t4h stopped at row 200, exists rows only). The 12 old-only C91L0 (all v > 2000) rerun
  with XCHECK_ONLY=c91l0_keys.txt at v <= 5000 (out5/): all 12 hit by C91L0 (and C91S).
- verify_c91s.py also confirms DS(1189,297,74) m=41, DS(1012,337,112) m=253, DS(1221,245,49) m=111, DS(1313,288,63)
  m=101 unreachable; controls Singer (1023,511,255), (781,156,31), (400,57,8) reachable.
- FINAL old hits reproduced: t1 14/14, t2 664/1,176, t4 3,746/3,790, t5 4,127/4,140: 8,551/9,120 = 93.8%.
  Not covered (old-only): t2 RuleT 303, C26halfOrb(+RuleT) 168+31 (C26half), C72two 5, C46 3, C7 2; t4 C7 28, C89 10,
  C76 6; t5 C76 11, C89 2.
