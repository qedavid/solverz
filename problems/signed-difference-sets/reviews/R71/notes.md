# H101 notes (refuter, round 2): T-A7q with the self-conjugacy congruence

## Read so far
- transfer-a report: T-A7q 0 new, 6 confirmations (N10153, N25247, N25248, N33149, N33150, N39732).
- comp_quot2_kills.json: all 6 killed with without_pairs = true (moments + residues + box alone).
- comp_quot2.py: allowed J iff (h(c-J) - s) % m == 0; e from milp_quot.rigid_divisors (maximal e | exp G, every prime of m
  self-conjugate mod e, via rigid.selfconj); h = prod gcd(a_i, e); skip h < 2 or c > 128; milp 10 s; feasible = status != 2.
- instances.csv (worktree): 6 keys match H101.tsv; N39732 is already `none` (ChannelRows Lean), other 5 `open`.

## Next
- check 1 derivation; exact DP for the 6 rows; controls; literature.

## Check 4 (rows), done: exact6.py -> exact6.out (own code rlib.py; DP validated: dp_selftest.py, 3000 random cases vs brute force, 0 mismatches)
- All 6 keys parsed from the worktree instances.csv; all e >= 2 dividing exp G with every prime of m self-conjugate tried,
  sigma = +s and -s. Infeasible exactly at the maximal e (34, 34, 34, 10, 50, 38); feasible at every smaller e; feasible
  without the congruence. So the kill is the congruence + 3 moments alone; pair bounds not needed.
- Hand certificates (W = contraction, sum W = s, sum W^2 = n + lam c, h points):
  N10153 e=34 h=68 c=3: 68W = 128 mod 8 -> W even -> W in {-2,0,2}; sum W^2 <= 4*68 = 272 < 304.
  N25247/N25248 e=34 h=34 c=9: 34W = 52 mod 16 -> W = 2 mod 8 -> {-6,2}; counts (2,32) forced; sum W^2 = 200 != 328.
  N33149 e=10 / N33150 e=50, h=50 c=7: 50W = 138 mod 12 -> W = 3 mod 6 -> {-3,3}; sum W^2 = 450 != 522.
  N39732 e=38 h=76 c=5: 76W = 136 mod 16 -> W = 2 mod 4 -> {-2,2}; sum W^2 = 304 != 496.
- N39732 is already `none` in the worktree table (ChannelRows Lean, Tan Thm 3.4); other 5 `open`.

## Check 2 (engine) partial: engine6.py -> engine6.out
- Reran comp_quot2.feasible / feasible_nopairs (their code, imported read-only, no bytecode): the 6 kills are HiGHS status 8
  kInfeasible (not kModelError, which scipy 1.17.1 also maps to status 2: _linprog_highs.py line 41). Same e as mine.

## Running
- ctl_objects.py (check 3a, known sets, congruence on every self-conjugate e) started ~session start, foreground moved to
  background, timeout 1800 s; output -> ctl_objects.out (tee). If lost: rerun `nice -n 10 python -B ctl_objects.py`.
- ctl_rows.py (checks 2/3b: their engine over every exists/open row with square n, each engine kill re-decided by own DP;
  own DP over all self-conjugate e) RUNNING in background since ~22:08, timeout 5400 s -> ctl_rows.jsonl (one line per
  row, flushed) and summary ctl_rows.out. If killed: rows done are in ctl_rows.jsonl; rerun skips nothing (restart full).

## Check 1 (math) notes
- Derivation re-done: chi(W) = chi(D) for chi trivial on eG; |chi(D)|^2 = n for chi != 1; Turyn per character (p may
  divide ord chi: primes above p are totally ramified in the p-power part, conjugation fixes each one iff p self-conj
  mod the p-free part) -> chi(W) in m Z[zeta]; Fourier inversion h W(x) = s + sum_{chi != 1} chi(W) conj chi(x), so
  h W(x) - s in m Z[zeta] cap Z = m Z. No division by h. Moments: sum W = s, sum W^2 = n + lam c (contraction of
  DD^-1 = n + lam G). Y = c - W: sum Y = v - s, sum Y^2 = n + c mu. Pair bounds: Y >= 0, YY^-1(x) = c mu (x != 0).
- The group-ring (Lander) form, as AGZ arXiv:1908.08447 Thm 2.1 states it ("p self-conjugate mod |G|", A A^-1 = 0 mod
  p^2a => A = 0 mod p^a), is FALSE when p | |G|: G = Z4, p = 2, A = G gives A A^-1 = 4G but A != 0 mod 2. So T-A7q
  (p | h in all 6 rows) must be credited to Turyn per character + Fourier inversion, NOT to that theorem; and the
  tempting "stronger" congruence from (hW - sH)(hW - sH)^-1 = h n (h - H) is not available.

## Check 6 (literature) notes
- Opened: AGZ arXiv:1908.08447v3 (html): Thm 2.1 Lander group-ring form (via Jungnickel 1992), self-conj mod |G|; false as
  stated for p | |G| (see above); Lemma 1 intersection numbers (lam = 0). He-Wu arXiv:2608.22936v2 (html): Thm 3.2 Turyn
  -> v_p(n) even; Lemma 4.1 moments sum A = s, sum A^2 = n + lam h, parity only; no congruence mod p^a. Gordon
  arXiv:2212.10630 (html): Lemma 5.2 moments (sum b = s, sum b^2 = k + lam(d-1)); no Turyn. Tan 1610.01914 pdf,
  1408.6883 pdf: password-protected, not read. Turyn 1965 PJM pdf: scanned, unreadable.
- ctl_rows.py stopped at 838 rows (own all-e DP too slow); partial kept as ctl_rows_partial.jsonl (only engine kill so
  far: N10153 e=34, own DP agrees). Replaced by ctl_engine.py (engine only, kills re-decided by own DP, plus
  non-self-conjugate-e broken-hypothesis control on exists rows) RUNNING in background (bash run_in_background,
  timeout 7200 s) -> ctl_engine.jsonl (flushed per row) + summary ctl_engine.out. To collect: read both files.

## Check 2/3b result: ctl_engine.py -> ctl_engine.jsonl, ctl_engine.out (35 s)
- 3710 exists/open rows with square n >= 4. Engine applicable on 316 exists + 3254 open rows. Kills: 0 exists; 5 open
  (N10153, N25247, N25248, N33149, N33150; N39732 is `none` in the worktree table so out of scope). Every kill HiGHS
  status 8 kInfeasible; own exact DP agrees (infeasible) on all 5. No time-limit (status 1) or other statuses seen.
- Broken hypothesis: the same engine on NON-self-conjugate e kills 48 exists rows (e.g. N31 (20,11,2) e=20, N157 e=35),
  so the self-conjugacy filter is load-bearing; their filter (rigid.selfconj) agrees with my brute-force test (assert).
- rlib.counts_feasible rewritten (layers by count; same results: dp_selftest 0 mismatches, exact6 output identical).
- own_all.py (own exact rule, all sc e, no c cap, DP size cap 3e7) RUNNING in background (timeout 3600 s) ->
  own_all.jsonl (per row) + own_all.out (summary). ctl_objects.py still running (old DP; output only at end).

## Check 5 notes: c14form.py -> c14form.out
- The 6 kills are exactly C14's box bound with modulus q' = m/gcd(h, m) and t0 pinned by h t0 = s' mod m (both signs):
  all 12 (row, sign) cases fail C14. So the rule's content = C13/C14/C23 with p | |H| allowed (Turyn per character +
  Fourier inversion gives h a_h = s' mod m, i.e. all a_h = t0 mod m/gcd(h,m) and gcd(h,m) | s'). The T-A7 (C48) part
  (pair bounds) plays no role in any of the 6. C5/C13/C14/C23 require p !| |H|; C22 is the p-group case; C21 cyclic
  Sylow. Exact DP (exact6.out) shows every self-conjugate quotient with p !| h (or smaller e) is feasible for these rows.
- Wording: "every character value of W is 0 mod m" must read "every NONtrivial character" (trivial gives s).
- ar5iv 1908.08447 (opened): Thm 2.1 verbatim has no p !| n clause; every application in AGZ is to a folded group of
  order prime to p. So the theorem is only safe for p !| |G|; T-A7q's 6 rows all have p | h (68, 34, 34, 50, 50, 76:
  p = 2 divides each). Cite Turyn's lemma per character (Tan 2018 Result 2.6 per H100) + Fourier inversion instead.
- ctl_objects.py: first run (old slow DP) stopped by me at ~12 min with no output (buffered); restarted with the new DP
  and per-set progress lines (background, timeout 3000 s) -> ctl_objects.out (last lines = summary + fails).

## Check 3 results
- ctl_objects.out: 524 distinct known sets (main + worktree objects/), all verified SDSs; 478 with n = m^2, m >= 2;
  1,586 (set, self-conjugate e) pairs: congruence h W = sum D mod m, sum W^2 = n + lam c, |W| <= c hold on all;
  exact DP feasible on 1,574 run (0 false kills); 376 pairs non-vacuous. Non-self-conjugate e: congruence fails on
  162 of 252 pairs (hypothesis load-bearing).
- ctl_objects_ph.out: the regime T-A7q adds (gcd(h, m) > 1, outside C5): 1,335 pairs, 125 non-vacuous, 0 failures
  (e.g. O101 (54,38,2) on Z3xZ18, e = 9, h = 27, m = 6: W in {-2, 0, 2}).
- ctl_broken.out: one sign flipped: 224/224 refused; one nonzero moved to a zero: 346 refused, 102 pass (a W-level rule
  cannot see moves that keep the coset sums; expected).
- ctl_engine: exists rows 316 tried, 0 kills; non-sc e kills 48 exists rows.

## For the user (ideas, not pursued)
- Restate T-A7q as "C23/C14 with p | |H| allowed": on a self-conjugate quotient H (any e), h a_h = s' mod m, i.e.
  gcd(h, m) | s' and all a_h = t0 mod m/gcd(h, m) with t0 pinned; then C13/C14 verbatim. Needs Turyn for ramified p
  (C5's Lean proof uses the F_p Frobenius trick, p !| |H|); a Lean route would need Turyn per character in Z[zeta_e].
- The tempting stronger congruence from (hW - sH)(hW - sH)^-1 = h n (h - H) via the Lander group-ring form is NOT
  valid (that form is false for p | |G|); do not pursue.
- Searches (2026-11-19) that found no statement of the rule (congruence h a_h = s' mod m on a quotient with p | |H|, plus
  moments): "He Wu signed difference sets self-conjugate quotient intersection numbers"; "Arasu Ma circulant weighing
  matrices self-conjugate intersection numbers congruent modulo p quotient group lemma"; "self-conjugate prime Turyn
  Fourier inversion image in quotient group |H| congruence mod p^a ...". Opened arXiv 2511.10231 (html): Lemma 2 is an
  inequality, no Turyn congruence. EMIS Arasu-Ma JACO 14 (2001): HTTP 503.

## own_all result (own_all.out, own_all.jsonl; 387 s)
- Own exact rule, all self-conjugate e, no fibre cap, no DP skips: 3,710 exists/open rows with n = m^2 >= 4.
  exists: 316 pass, 7 not applicable, 0 kills. open: 5 kills (N10153, N25247, N25248, N33149, N33150), 3,323 pass,
  59 not applicable. Identical to the engine. So the rule adds no row beyond the 6 (N39732 already `none`).

## Status: all checks done; no background runs of mine left. Final report = SubagentHandback message.
