# H99 refuter notes (I24 Ma tower / coset-type counts beyond C46), started 2026-11-19

WT = .worktrees/signed-difference-sets/problems/signed-difference-sets (read-only)
## Read so far
- WT ideas/I24.md, claims C46, C21, C3, C7, scratch/p16/notes.md; handover rows H99.tsv (24 rows).
## Findings (appended as final)
- Read engines x_ma_tower.rs, x_ma_tower2.rs, count_types.py, certify.py (all WT). No unsound pruning found on reading
  (details in report draft below). count_types' `ilp` verdicts are scipy-HiGHS float MILP (status 2), NOT exact.
- Row bases (kills_final.tsv): tower n'=1: N11879, N28776, N28777 (brute NONE), N61805, N61807 (unconfirmed);
  tower2 n'>1: N341, N470 (brute NONE), N1824, N6058, N6059, N16721, N20958 (unconfirmed); counts lp+exact cert:
  N19445 (t0), N40420 (t1); counts ILP (float) only: N56753 N56863 N56940 N57028 N57127 (2:5:[1,1] t1),
  N64649 N64733 N64789 N65048 N65097 (2:5:[3] t1); N470/N28776/N28777 also ilp.
- WT instances.csv 2026-11-19: already none in Lean: N470 N19445 N28776 N28777 (C48), N56753 N56863 N56940 N57028
  N57127 N64649 N64733 N64789 (C36). Still open: N341 N1824 N6058 N6059 N11879 N16721 N20958 N40420 N61805 N61807
  N65048 N65097. None of the 24 is in settle-i24.tsv (C46's 77).
- N19445 has an exact level-0 LP cert in cert_all.out ([54,-15,1,0,0,0]) => C46 as built covers it (needs only a row).
## Plan
- indep engine A (Rust, own code, scratch/parallel/round2/H99/indep/): top-down levels, per-coset tuples, square-sum
  pruning, full C3 autocorrelation per level, Ma congruence, marking leaf. Rows: the 12 tower rows.
- engine B (Python exact): count system per level via Y_{t+1} multisets + DP, for the 12 counts rows.
- 2026-11-19: indep/tower.rs (own Rust, rustc -O) built. First runs (both signs, cap 3e9):
  N341 quotient 3:1:[2,4] KILL 4.79M nodes; N470 3:2:[2] KILL 222K; N11879 2:2:[11] KILL 77K; N28776/7 3:1:[4] KILL 7.9K;
  N61805/7 2:2:[13] KILL 103.9M nodes.
- controls.py facts on all 525 WT objects, every Ma quotient (all j, all self-conj K): 4086 pairs, 0 violations
  (controls_facts.out). Broken input (one sign flipped in O13, O134, C12xC12 set): violations found (broken_saved/).
- RUNNING (bg): controls.py run mode: tower.exe on every known set's row x maximal quotients, cap 5e6 nodes, must not
  KILL -> controls_run.out (timeout 5400 s). Collect: tail controls_run.out.
- indep tower KILL (both signs): N6058/N6059 quotient C5 x C2^3 (c=4) 265.5M nodes; N20958 C7 x C8 (c=5) 3.43G nodes.
- counts_exact.py (own, exact, Y1-multiset enumeration + DP): INFEASIBLE for N470 (3:2:[2] t0), N28776 (3:1:[4] t0),
  N19445 (3:2:[10] t0), N40420 (2:6:[3] t1), and the 10 ILP rows (2:5:[1] t1 x5, 2:5:[3] t1 x5). For N19445, N40420
  and all 10 ILP rows: 0 multisets of Y_{t+1} meet sum and square sum => the kill is the pure divided contraction
  (Y_{t+1} = 0 mod p^min(t+1,b) + C3 moments; e.g. N56753: z = Y_2/4 needs sum 73, sum sq 674: parity), i.e. C34/C36,
  not the coset-type structure.
- indep tower KILL (both signs): N1824 C3 x C4 x C4 (c=2) 389.9M nodes 19 s; N16721 C5 x C17 (c=3) 1.469G nodes 40 s;
  N28777 C3 x C2 x C2 (c=27) 7.9K. => all 12 tower rows (incl. N6059 = N6058 quotient, N61805 = N61807 quotient) KILL.
- counts_exact: N28777 (3:1:[2,2] t0) INFEASIBLE. Count system FEASIBLE (so the tower is needed) on N341, N1824, N6058,
  N20958, N16721 (t0), N11879 (t0,t1), N61805/7 (t0,t1). C46-only system on H_1 (no level-1 divisibility):
  FEASIBLE for N40420, N56753, N64649 => those need C36 (two-level divisibility), not C46.
- controls_run.out DONE: 333 (known-set row, maximal quotient) tower runs: 327 FOUND, 6 CUT (5e6 cap), 0 KILL.
- RUNNING (bg, started ~now): controls_exists.py on every exists row x maximal quotient: tower (cap 5e6) + counts_exact
  every level -> controls_exists.out (timeout 3 h). Collect: grep TALLY / grep -v FOUND.
- Lean step Ma.dvd_contract_sub (WT lean/SignedDifferenceSets/MaDescent.lean:29): H = ZMod(r p) x K, u = (r,0),
  hyps: surjective, card, 0<r, p^i x = -x on K, p^e | n, 2b <= e, CycloFacts p r. Applies to every H_t (r = p^(j-t-1)).
- differential.py (seed 1, 150 draws): indep/tower.exe vs naive brute force from the definitions (level-0 C3, Ma
  congruence on every level from Y's coset sums, level-0 marking) on random tiny parameter sets over 10 quotient shapes
  (p = 2,3,5,7; j = 1..3; n' = 1 and > 1): 106 decided, 53 FOUND/FOUND, 53 KILL/KILL, 0 disagreements.
- Literature opened: Tan arXiv:1610.01914v4 Results 2.6 (Turyn 1965), 2.7 (Ma 1985 thesis): the F1 step source.
  Arasu-Ma 2001 JACO 14:91-101 (pdftotext): CW weight p^2 structure (Props 2.1-2.3, Thm 3.1: gA in Z[H] for
  A A^(-1) = p^(2r), 0/+-1, (p(p-1),w)=1, p>3; Thm 3.11) - lambda = 0 only, not the coset-type count or tower.
  Kajiura-Matsumoto arXiv:2512.24597 abstract: pushouts along quotients + LP over nonneg integer lattice with
  quadratic constraints (related method, difference sets). Searches for SDS + Ma tower: nothing beyond He-Wu.
- controls_exists.out DONE: 238 exists rows with a Ma quotient (WT instances.csv), 378 (row, maximal quotient) runs:
  tower 372 FOUND, 6 CUT (5e6 cap; p=2, n'>1, j>1), 0 KILL; counts_exact at every level: 622 FEASIBLE, 0 INFEASIBLE.
  Incl. 28 FOUND with odd p and n'>1 (p=3 n'=4 c=3; p=5 n'=4 c=5 (N7242, N12517); p=7 n'=4 (N31880, N31994);
  N449 on C9 x C2 with c=3, the N470 quotient shape).
- LIMIT BREACH (honest note): during controls_exists, tower.exe on N35872 (361,360,-1), p=19, built all 19-tuples of
  one coset in memory: 5.4 GB working set for ~2 min (free RAM then 17.8 GB); it finished (FOUND). Engine weakness
  only (tuple lists uncapped for large p); not relevant to H99 rows (p <= 7). No further runs of that kind.
- REPORT written: report.md (Findings 1-6, For the researcher, For the user, Verdict SURVIVES). Nothing running.
