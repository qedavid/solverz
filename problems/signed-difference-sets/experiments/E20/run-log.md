# Cross-tables stage 2: rules on other tables' open cases (exploration, nothing counts)

Started 2026-11-28 (second agent; the first was cut off after downloading the BH file, nothing else in stage2/).
Python processes found running at start (not ours, left alone): exists_ctl.py, tsearch.py 20 400.

## Duc/Schmidt BH open cases (data/duc/BH_open_cases.txt, untrusted, not run)
- 21,618 bytes, 127 lines, sha256 e225ca59474e7b0e21c393cfe850916e89cbf57ca08bd1be00ec7c1f70368f67.
- Format: one bracketed list `[a, b; a, b; …]`, grouped by a (blank line between groups). 2,687 pairs, all distinct;
  a: 64 distinct values 6…100 (all non-prime-powers: so a = h, the root-of-unity order), b in 2…100 (= n).
  Matches broad-search G1's 2,687 open BH(Z_n, h).

## Rule preconditions (λ = 0, s = k)
Lean signatures checked: every rule theorem is stated for general k, λ (hypotheses such as k ≠ λ, p^2j | k − λ,
s² = k + λ(v − 1)); none assumes λ ≠ 0 or s < k. So λ = 0 rows and DS rows (s = k) are plain instances.

## Driver
`scan.py <target> <workers> <cap>`: every rule of reach-scan `registry.FN` (41: 30 mirror + 11 new), imported
unchanged, on `<target>/rows.tsv`; `exists` rows run first; a KILL on an `exists` row writes STOP and ends the rule.
Output row by row in `<target>/out/<rule>.tsv` (`#at i` resume marks). `summarize.py <target>` → counts and hits.
Below-normal priority, 2 workers.

## Target 1: Arasu–Hollon Table 14 minus Tan Table 4 (t1/, done 2026-11-28)
- Re-read: `t1/ah_table.py` parses the PDF text spans (sub/superscripts for Z_2^5 etc.) → `t1/ah_table.tsv`:
  182 groups, 1,022 cells k ≤ n (k = n cells included: AH's 1,022 counts them), 98 blank (paper: 98), 19 cyclic,
  79 non-cyclic; Tan Table 4 (11 rows, read from the rendered page) all among the blanks → 68 open.
  **Same 68 (G, k) as inventory.md**; the 3 uncertain cyclic columns there are confirmed: (70,36), (90,49), (90,64).
- Rows (`t1/make_rows.py`): 281 exists (Y/+/K), 68 open, 673 none (./N, Tan 4, cyclic blanks); SDS(n, k, 0, inv. factors).
- Validation: no rule fired on any of the 281 existing cells (no STOP). Rules fired on 'none' cells widely (agreement).
- Time: 46 s wall, 2 workers, cap 120 s, no time-outs, no errors.
- **Hits: 14 of 68** (details `t1/summary.txt`):
  - AH-[2,2,17]-36: C5 (p = 3, j = 1 on all of G = Z2×Z34; 3 self-conjugate mod 34, 2c = 2 < 3), also C14, C7, C23, C29, RuleT.
  - AH-[3,5,5]-16: C14 (p = 2, j = 2, quotient Z5×Z5, c = 3), C7, C91S.
  - AH-[2,3,16]-49: C14 (p = 7, quotient Z2×Z8, c = 6), C7.
  - C91L0 (Rule Q, plain, C9 multipliers): [2,2,2,9]-49, [2,3,9]-49, [2,4,9]-49, [3,3,9]-49 (each also C91S).
  - C91S only (Rule Q with signs, C9): [2,16]-25, [2,32]-25, [2,2,2,11]-81, [2,4,11]-81, [2,3,3,5]-49, [3,3,11]-49, [3,3,5]-16.

## Target 2: Gordon CW table (t2/, done 2026-11-28)
- Rows (`t2/make_rows.py`, cwm.json @a0b0e52): CW(n, s) = SDS(n, s², 0, [n]). exists 1,108 = Yes/All 792 + 316 'No'
  entries where CW(d, s) is Yes/All for a proper divisor d (an improper CW exists: the table lists proper CWs only, so
  a rule must not fire there either); open 2,622; none 11,808 (other No).
- The 32 cheap rules ran on all 15,538 rows; at 2026-11-28 ~16:25 the scan was stopped and resumed on exists + open
  only (`rows_all.tsv` keeps the full list; `rows.tsv` = its first 3,730 rows, so resume indices stay valid) to save
  time on the heavy rules (C91L0, C91S, C39, C46, C93, C26half*, RuleT*).
- Interim: no STOP on any rule (exists rows run first). ~220 open CW hit by C23, C27, C35, C29, C32, C72, C72two,
  C8, C7, C91L0. Example sanity check: CW(155,12) by C8 (n odd, n − k = 11, 11·10 < 154: the zero set must meet
  each of its translates; elementary, Lean-verified rule) — Gordon lists it Open.
- G9 (target 3) needed Gordon 2021's Table 4: fetched arxiv.org/pdf/2007.07292 with WebFetch (the tool kept the PDF in
  the session's tool-results folder; nothing saved in the repo). Rows: (4761,120), (64681,441), (1840051,2350),
  (182733434811,740406), (4797048929975,3793567), (28002937687059795,289842739), λ = 3.

### Target 2 result
- All 41 rules done (`t2/summary.txt`). Validation: **no rule fired on any of the 1,108 existing CWs** (incl. the 316
  improper ones). RuleT: 7 ERR (node cap) + 8 TIMEOUT on exists rows (no firing).
- **Hits: 1,176 of 2,622 open CW** (cheap rules 220, heavy rules the rest): C91S 574, RuleT 427, C26halfOrb 200, C23 113,
  C35 61, C27 43, C91L0 41, C26half 31, C72 25, C29 17, C72two 12, C32 10, C7 9, C8 8, C46 4. Hit by one rule family
  only: C91S 445, RuleT 303, C26halfOrb(+RuleT) 168, cheap rules only 80. By s: 6:181/375, 8:39/163, 9:46/150,
  10:165/324, 12:139/305, 14:145/317, 15:156/274, 18:139/253 (others smaller). Smallest: CW(155,12) (C8), CW(160,11),
  CW(161,12), CW(165,12), …
- Sanity: of the 14 open CW with n ≤ 200, s ≤ 10 (the region Tan 2016 Table 3 worked through), only CW(195,10) is
  hit (our known C31 result; here C29 also kills it). So the bulk of hits sits where the table's methods thin out
  (large s relative to n), not where Tan's methods were applied — consistent, but the heavy rules (C91S, RuleT,
  C26halfOrb) were only partially scanned in P2's reach and carry most hits: they need the refuter before any use.
- Unfinished: 51 open TIMEOUT (RuleT, cap 60 s) + 51 open ERR (RuleT node cap) + 1 open TIMEOUT (C91S).
- Time: cheap rules ~1.5 min; heavy: C91S 31 min, RuleT 97 min wall (2 workers).

## Target 3: small lists (t3/)
- G21 Golay transversals: **no reduction to one SDS.** With H = Z2 × K and g the Z2 generator, the odd characters
  (χ(g) = −1) turn A, B into ±1 vectors A′, B′ on K with |ψ(A′)|² + |ψ(B′)|² = |H| for all ψ: a periodic Golay pair on
  K (two sequences, condition on the sum). When g is not a direct factor it is the negacyclic analogue. Neither is a
  single ternary element with constant autocorrelation (A′ ± B′ has entries 0, ±2 and is again a pair). Skipped.
- G9 (v, k, 3), Gordon 2021 Table 4 (6 parameters, every abelian group, minus groups ds.json decides): 14 open rows
  + 2 exists. Validation: no fire on (15,7,3), (45,12,3). **No hits.** (4761,120,3) on [3,1587], [69,69] and
  (1840051,2350,3) evaluated by every rule; the 11 rows with v ≥ 1.8·10¹¹ time out (cap 15 s; pure-Python factoring
  and divisor loops) in most rules, C91S hits MemoryError: effectively out of reach. (64681,441,3) is No in ds.json.
- G23 DDGs (32,15,6,7,4,8), (32,17,8,9,4,8) (4 classes of size 8: k² = k + λ1·7 + λ2·24 holds only for class size 8).
  Fold (`t3/ddg.py`): a Cayley DDS on abelian G of order 32 relative to N (|N| = 8) with an involution u ∈ N of height 0
  (u ∉ 2G, so G = ⟨u⟩ × H) folds to a ternary X on H with XX* = k − λ1 = 9: an SDS(H, 9, 0), |H| = 16. Every
  SDS(16, 9, 0) is killed by our rules (t1: Z16 by C91S; [4,4], [2,2,4], [2,2,2,2] by C5/C14/C7; [2,8] by C14/C7; AH
  also marks all 5 none). Coverage: (G, N) pairs with such a u: Z32 0/1, Z2×Z16 1/3, Z4×Z8 0/7, Z2²×Z8 7/11,
  Z2×Z4² 13/19, Z2³×Z4 43/43, Z2⁵ 155/155. So: no abelian Cayley DDG with these parameters whose class subgroup
  contains a split involution. Partial (the general graphs, non-abelian Cayley graphs and 20 of the 239 abelian (G, N) pairs remain).

## Target 4: Gordon DS table (t4/, running)
- Rows (`t4/make_rows.py`, streamed): ds.json has 1,085,783 entries (All 163, Yes 31,388, Open 102,719, No 951,513),
  v up to 749,997 (not < 100,000). DS(v,k,λ,G) = SDS(v,k,λ,G) (Statement.lean: all signs +1; same k, λ).
  `rows_all.tsv` all 134,270 exists+open; first pass `rows.tsv` = v ≤ 100,000: 5,563 exists + 18,868 open.
- Pass A (32 cheap rules, cap 10 s) started ~17:35. First rule done: C13 (moments) 347 s, **2,712 open rows killed,
  no exists row**. Hand check of the first, DS(416,166,66,[2,2,104]) (Gordon: Open; [416] No by Turyn,
  [2,4,52] No by Lander 4.18): n = 100, 5 is self-conjugate mod 26 (5² ≡ −1), so on the quotient Z2×Z2×Z26
  (c = 4) every coset count a_h ≡ 166·104⁻¹ ≡ 4 (mod 5); with 0 ≤ a_h ≤ 4 all a_h = 4, sum 416 ≠ 166. Elementary
  and sound; 5 is not self-conjugate mod exp(G) = 104, so a test on exp(G) alone misses it (likely why it is Open).

## PAUSED 2026-11-28 (coordinator: user needs the PC) — exact state and how to resume
No scan process of ours is running (killed between rows by taskkill /T; finished rows are on disk).
- t1 (AH/Tan): done. t2 (CW): done. t3 (G9 + DDG + G21): done.
- t4 (DS, v ≤ 100,000, pass A = 32 cheap rules): 31 of 32 rules `#done` (no STOP: no fire on any exists row);
  **C7 stopped at row ~7,200 of 24,431** (last `#at 7200`). Kills so far (all on open rows): C13 2,712, C14 2,712,
  C23 1,243, C21 555, C7 231 (partial), C96 143, C29 74, C5 71, C64 48, C59 34, C89 27, C76 6, C27/C32/C35 1 each.
  Resume: `python scan.py t4 2 10 C7` (from stage2/, cwd outside the data folder) — `resume_point` restarts C7 after
  its last `#at` / recorded row; done rules are skipped.
- Not started yet: t4 pass B (heavy rules C91L0 C91S C39 C46 C93 C26half C26halfOrb RuleT RuleT79 on `t4h/rows.tsv`:
  v ≤ 5,000, 604 exists + 1,041 open): `python scan.py t4h 2 30 <heavy rules>`; t4 rows with v > 100,000
  (`t4/rows_all.tsv`, optional, cheap rules); t5 DS fold (`t5/rows.tsv`: 728 exists + 35,310 open folded SDS keys;
  fold verified on 5,553 listed DS sets by `t5/verify_fold.py`): pass A `python scan.py t5 2 10 <cheap rules>`,
  pass B heavy rules on `t5h/rows.tsv` (|H| ≤ 5,000: 134 exists + 910 open).

## RESUMED 2026-11-28 (third agent)
Python found at start: exists_ctl.py (not ours). Free RAM ~15.7 GB. Two drivers, 1 worker each (2 total):
`scan.py t4 1 10 C7` (log t4/run_C7_resume.log) and `scan.py t4h 1 30 <heavy>` (log t4h/run_B.log).
When C7 finishes, its worker slot goes to t5 pass A (32 cheap rules).
- 22:27: C7 at row 7,400 ran ~3 s/row (28% of rows hit the 10 s cap; rows sorted by v, larger to come: ~14 h left).
  Restarted the remainder with cap 3 s (`scan.py t4 1 3 C7`, marker `#cap 3 from here` in out/C7.tsv). C7 had
  already passed every exists row (no STOP), so validation is unaffected; only kills needing 3–10 s are lost.
- 22:37: C7 stopped for good at `#at 7600` (with cap 3 s, 161 of ~230 rows still timed out: markedcounts LP over all
  quotients is out of reach at v ≳ 8,000; 4 kills in those rows). t4 pass A = 31 rules complete + C7 on rows 0–7,599.
- 22:38: t5 pass A started: `scan.py t5 1 10 <31 cheap rules, fast first>` (log t5/run_A.log); C7 deferred to the
  end on t5 (cap 3 s, if time allows). t5 sizes: |H| 8…374,978, median 154,048.
- 23:23: t4h C91L0 done (4,121 s, 1 worker): no STOP; 24 exists rows TIMEOUT (Paley-type v 4,111–5,000, cap 30 s,
  not validated there); 19 open KILL. t4h continues with C91S … RuleT79.
- t5 pass A so far (done): C21 2,415 open kills, C29 325, C35 242(+), C32 82, C89 6; others 0; no STOP.

## PAUSED 2026-11-28 23:31 (coordinator: user needs the PC) — exact state and how to resume
No scan process of ours is running (both driver trees killed by taskkill /T; finished rows are on disk; the row in
flight is redone on resume). exists_ctl.py (not ours) left alone.
- t1, t2, t3: done.
- t4 pass A (v ≤ 100,000): 31 rules `#done`, no STOP. C7 deliberately ended at `#at 7600` (out of reach at large v,
  see 22:37 note); nothing to resume.
- t4 pass B (t4h): C91L0 `#done` (no STOP, 19 open kills, 24 exists TIMEOUT). **C91S stopped at `#at 200`**
  (exists rows; no STOP). Not started: C39 C46 C93 C26half C26halfOrb RuleT RuleT79.
  Resume: `python scan.py t4h 1 30 C91L0 C91S C39 C46 C93 C26half C26halfOrb RuleT RuleT79` (done rules skipped).
- t5 pass A: done C17 C22 C22two C33 C44 C48 C49 C56 C60 C64 C69 C72two C8 C89 C21 C59 C26 C32 C96 C29 C35 C27
  (no STOP); **C20 stopped at `#at 34100`** of 36,038; not started: C23 C70 C14 C13 C5 C19 C72 C76; C7 deferred (cap 3).
  Resume: `python scan.py t5 1 10 C20 C23 C70 C14 C13 C5 C19 C72 C76` (log t5/run_A.log).
- Then: t5 pass B `python scan.py t5h 1 30 C91L0 C91S C39 C46 C93 C26half C26halfOrb RuleT RuleT79` in the slot
  t5 pass A frees (2 workers total: t4h and t5 each with 1).
- All from stage2/ (cwd outside the data folder), below-normal priority is set by the workers.

## RESUMED 2026-11-29 (agent A3: t5 pass A cheap rules only; no t4h/t5h, no C7)
Free RAM 15.7 GB at start; exists_ctl.py (not ours) left alone. `ramguard.py t5/run_A.log 2 10 C20 C23 C70 C14 C13 C5
C19 C72 C76` wraps `scan.py t5 2 10 …` (2 workers): kills the scan tree when free RAM < 6 GB, restarts above 8 GB.
- 06:26 started (2 workers). Rules done, no STOP on any (no fire on an exists row): C20 (rows 34,100+, 247 s, 0),
  C70 (7 s, 0), C23 (1,545 s, 828 open kills), C14 (2,836 s, 759), C13 (2,851 s, 0), C5 (2,827 s, 303),
  C72 (2,322 s, 68; 21 open TIMEOUT), C76 (~73 min wall incl. pauses, 11; 30 open TIMEOUT).
- 09:06–10:05: the Lean build swung free RAM between ~4 and ~14 GB; the guard paused/resumed ~10 times (log).
- 10:05: paused by the guard, then the guard itself was killed by Claude Code (system low on memory); not restarted
  (harness instruction). **C19 unfinished at `#at 33000`** (rows 0–32,999 done, 0 kills; 61 exists TIMEOUT, so
  C19 is unvalidated on those 61 2-groups of order 131,072; 117 open TIMEOUT); remaining 3,038 rows are all open
  (no validation left). Resume: `python ramguard.py t5/run_A.log t5 2 10 C19` (from stage2/).
- t5 pass A total: **4,140 open fold keys killed** (t5/summary.txt). Each is behind exactly one open DS entry.
  `t5/compare_t4.py` → `t5/new_vs_t4.tsv`: 800 also killed directly by t4/t4h; **3,340 new**: 3,307 with v > 100,000
  (never scanned by t4) and 33 with v ≤ 100,000 that t4 scanned with no kill and no time-out (fold-only kills; smallest
  DS(2484,573,132,[2,1242]) and DS(3600,1770,870,[2,1800]) by C35, DS(18392,3817,792,[2,9196]) by C32/C35/C72).
  New by rule (overlaps): C21 1,975, C23 655, C14 560, C29 260, C5 234, C35 227, C32 76, C72 59, C27 20, C76 11.
  The fold step (DS on Z2×H → SDS(H, n, 0)) is checked on listed sets only (verify_fold.py), not in Lean.

## FINAL STATE 2026-11-29 10:05 (A3)
No process of ours running (exists_ctl.py, not ours, left alone).
- Done: t1, t2, t3; t4 pass A (31 rules; C7 to row 7,599 only); t4h C91L0; t5 pass A except C19 (and C7).
- Remaining:
  - t5 C19 rows 33,000+ (3,038 open rows): `python ramguard.py t5/run_A.log t5 2 10 C19`.
  - t4 C7 rows 7,600+ (out of reach at cap 3 s for v ≳ 8,000; see 22:37 note); t5 C7 (deferred, cap 3 s).
  - t4h heavy rules: C91S (stopped at `#at 200`), C39 C46 C93 C26half C26halfOrb RuleT RuleT79:
    `python scan.py t4h 1 30 C91L0 C91S C39 C46 C93 C26half C26halfOrb RuleT RuleT79`.
  - t5h heavy rules (not started): `python scan.py t5h 1 30 C91L0 C91S C39 C46 C93 C26half C26halfOrb RuleT RuleT79`.
  - Optional: t4 rows with v > 100,000 (`t4/rows_all.tsv`, cheap rules).
  - Every hit needs the refuter before any use (rules Lean-verified; scan code, row data and fold are not).
