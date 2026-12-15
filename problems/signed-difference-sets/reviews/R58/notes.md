# H88 refuter notes (S1-S3 piece/sieve joins), started 2026-11-19

## Plan
1 math of S1/S2/S3; 2 engines pj.py/pj3.py/pj4.py/lists.py; 3 controls; 4 rows independent recheck
(candidate: round-1 independent engine scratch/parallel/3-join/ind/ind12.exe, shares no code with structure eng/);
5 open points (caps, 16 ANT-empty rows); 6 literature.

## Log
- read structure report (S1-S3 is a 5-line paragraph; Validation table; "no independent second engine").
- read 3-join/report.md: ind12.exe = independent Rust engine (C10 + Tan Thm 3.4 lists, join by columns/levels).
- engine audit (pj.py, pj2.py pieces_q/pieces_q_numpy, pieces.rs, mitm.rs, mitm2.rs, pj3.py, pj4.py, gac.rs, gac6.rs, gac7.rs,
  spec4 hnf_mod/dual_basis, join.py channel_list/contraction_list, lists.py): no unsound step found so far.
  * piece cond: sum of column values in nU*{0,+-1}^U (S1), quotient: = 0 mod |W| and <= nU (S3) — exact consequences of
    |W| * coset sums of D over W-perp. box, lattice (T Z = N I so dual columns annihilate L), subgroup tests: necessary.
  * caps: every cap -> Cut -> 'undecided' (pieces, mitm, gac 'cut'/'sat-cut', list cuts). gac6 prints <=100000, pj3 requires
    len<100000 -> ok. gac7 maxprint -> cut -> sat-cut -> undecided. u16 code wrap in gac*.rs = relaxation (sound).
  * symmetry: s>0 (D->-D), U-translation lex-min along kernel chain (needs lists closed under mu_u; they are complete).
- copied ind12.exe (round-1 independent engine) + source to this folder; first test run N1899 exceeded 120 s (bg).
- keycheck.py (own code): all 236 keys = instances.csv (main and worktree), all `open`; U/V recomputed = engine's; n+lam v square.
- WARNING: ind12.exe on N1899 grew to 8.3 GB in 3 min (killed). Any rerun needs a memory cap (job object): memrun.py.
- RUNNING (restarted ~13:30, 1 worker): `nice -n 10 python ind_run.py 1 2000 150 60 7` -> ind_out.tsv (id key rule |U| sample/rest
  status reason secs info note). 2 GB job cap, 150 s/row, lists 60 s/order, stops starting rows after 7 h. Resumable (same cmd).
  Stop: kill python with `ind_run.py` in its command line, then ind12.exe.
- sibs.py: 28 H88 rows have a same-group same-n row with a set (positive controls sharing the channel lists).
- literature: Tan 2018 (DCC 86, doi:10.1007/s10623-018-0466-5, arXiv:1610.01914) Thm 3.4; Tan 2026 arXiv:2608.18468 (CW,
  contraction + characters on kernel fibres: same family of method; settles CW rows only, none in H88: H88 has no lam=0 row).
- inject.py (own driver, engine copy in eng_copy/): known set -> its contraction/channels/columns must be in the engine's lists,
  S1 piece table, S3 tables; gac2/gac7 sat on it; a U-translate canonical. N2020 passes (S1 403,506 pieces, 6 S3 tables).
- RUNNING: `python inject_run.py <20 sibling ids>` -> inject_out.jsonl (resumable).
- bf_join.py (own code): brute-force piece table over all {0,+-1}^U fibres + own join solver (no symmetry), lists from the
  engine copy. N61688: piece sets equal (51), own join unsat. bf_run.py: 5 exists controls + all 52 H88 rows with |U| <= 16
  -> bf_out.jsonl. chain.sh starts bf_run.py after inject_run.py ends (keeps me at 2 threads with ind_run.py).
- ind12 first row N16472 (S3, |U|=36): undecided at caps (170 s). Expect ind12 to decide few large-U rows.
- inject N1887 (sibling of N1899, |U|=49): passes (in lists; S1 table 181,160 pieces has its columns; 8 S3 tables; 1 canonical).
- broken input: one flipped sign in N2020's set -> check_set False (35 bad differences); inject: all 7 entries missing. Refused.
- inject N8745 (sibling of S2 row N9053, |U|=64): passes lists and 25 S3 tables; full piece list cut at 120 s (no S1 check).
- Lean cost: S1 search up to 203,681 nodes, piece tables up to 1.2M; S3 up to 59,943 nodes, tables up to 380,781; gac7 prints
  no deletion trace (a Lean certificate needs a search tree; nothing in the files to replay).
- S3: 13 of 110 rows on partial lists (tables use only classes with lists: sound).
- FINDING (provenance): 84 H88 rows (a_/b_ files) were decided 16:5x-17:31 on 2026-11-15 by processes started before the last
  edits of pj.py (_edit1 16:47 trie->gac, _edit2 17:06 memory, _edit4 17:12 refactor) and while gac.exe (16:47, source lost)
  was superseded by gac2.exe (16:53). Edits read: none changes soundness; the binary actually used is not recorded.
  Mitigation: rerun_ab.py reruns the current engine copy (pj.decide 12 s / 25 s) on the 55 a_/b_ rows with |U| > 16
  -> rerun_ab.jsonl (bf_join covers the 29 with |U| <= 16). ind_run.py STOPPED after 2 rows (N16472, N48361: both undecided
  at caps); restart with the same command if a thread is free (resumable).
- c_ batch (152 H88 rows, pj4.decide) started ~17:35 after the last edits of pj2 (17:29), pj3 (17:18), gac7.exe (17:24),
  pieces.exe (17:27); pj4.py's later _edit8 (20:14) only adds the opt-in 'cover' selection: default path unchanged. OK.
- rerun_ab.jsonl DONE: 55 a_/b_ rows with |U| > 16 rerun with the current engine copy: 52 `none`, same reason, same piece
  counts; 3 undecided at my caps then `none` again with the matching engine (rerun3.py): N23897, N23909 (pj2 quotient join,
  order 9), N33277 (pj, list 40 s). So 55/55 reproduce on audited code.
- inject: 17/20 done, all pass so far (lists contain the set, S1 tables where complete, S3 tables, gac sat, 1 canonical translate).
- inject DONE: 20/20 sibling sets pass (lists contain contraction + every channel; S1 table contains every column where the
  table completed (13 rows, up to 379,192 pieces); every S3 table built contains the set's tuples (4-25 tables per row);
  gac2/gac7 sat with the set's entries; exactly 1 canonical U-translate). Rows: N1887 N8745 N28148 N28149 N2432 N2433 N12517
  N15370 N9262 N9263 N7242 N11303 N11304 N11306 N19303 N8442 N23628 N2024 N8789 N28168.
- e2e (pj4.decide 12 s/30 s on rows with sets) RUNNING -> e2e_out.jsonl; first 4: undecided (N28148/9: piece list ate the
  budget, 'sieve: no table'; N8745/N8789: sieve has non-set solutions). None says none.
- chain.sh never fired (its powershell check matched itself); killed; bf_run.py started by hand.
- bf control N26369 (exists): piece sets equal (2,876), own join sat in 65,543 nodes, own exact check: SDS. Good.
- e2e DONE: 16 rows with sets through pj4.decide: 6 exists, 10 undecided, 0 none.
- RUNNING sieve_ctl.py (sieve only, 20 s/90 s) on set rows with large U: N40200, N40201 (|U|=128), N14334 (121), N6168 (81),
  N28148, N28168 (81), N8745 (64) -> sieve_ctl.jsonl. bf_run.py RUNNING -> bf_out.jsonl.
- RUNNING bf_run_rev.py (same rows, reverse order, skips rows in bf_out.jsonl) -> bf_out_rev.jsonl.
- sieve_ctl DONE: 7/7 set rows (N40200, N40201 |U|=128; N14334 121; N6168, N28148, N28168 81; N8745 64): sieve satisfiable
  ("solutions that are not sets; listing cut"), 0 none. (Label "lists cut" there is pj4's default text under skip_full.)
- bf DONE (bf_out.jsonl + bf_out_rev.jsonl; `python summ.py`): 52 H88 rows with |U| <= 16 + 5 exists controls.
  Piece table by brute force over {0,+-1}^U = engine's piece set on every row with full lists (51 rows, up to 761,465
  pieces); Galois classes equal. Own join (no symmetry): unsat on 37 rows (N10665 N24870 N24895 N24896 N24955 N24956 N25000
  N25001 N30801 N35235 N43586 N43587 N43598 N43599 N49366 N49464 N52050 N54532 N58764 N58878 N60735 N60736 N60751 N60845
  N61688 N69017 N69161 N69219 N69339 N69365 N69383 N69553 N69554 N69578 N69579 N69688 N69689); cut at 600 s on 14 (N10666
  N14058 N14132 N20646 N24871 N24954 N25930 N26337 N30800 N30802 N58877 N60734 N60749 N60844); N54298 not run (partial lists).
  Controls: N26369, N3009, N10557, N1190 sets found by own join and exact-checked; N16295 cut. 0 disagreements.
- All runners stopped (bf, ind). Nothing running. To extend: `python bf_run.py` (cut rows: raise '600' in bf_run.py),
  `python ind_run.py 1 2000 150 60 7` (resumable).
- rerun_ab_small.jsonl: the 10 a_/b_ rows with |U| <= 16 that bf did not decide, rerun on the current engine copy: 10/10
  `none`, same reason, same piece counts. So all 84 a_/b_ rows reproduce on audited code (65 reruns + 19 by bf unsat).
- DONE. Report = final reply (SubagentHandback).
