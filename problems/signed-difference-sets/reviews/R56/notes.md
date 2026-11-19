# Validation notes (T1399), 2026-11-15

- Launcher: `run_low.sh <out> <cmd>` (RAM check >= 3 GB, idle priority via `start //low`, 20-min cap). Git Bash mangles
  `/low`; it must be `//low //b //wait`. Three old `indep_lat_fast.py` python processes (2026-11-11) are not mine.
- Step 1 (derivation): Tan 2018 Thm 3.4 read in the PDF (`tan2018.txt` l. 292-420). It is stated for ANY X in Z[zeta_u][G]
  with XX^(-1) = n, gcd(n, |G|) = 1; no coefficient bound, no lambda, no self-conjugacy. The SDS channel meets it verbatim.
- Step 2 done: `lift_search.py`. Control N236 (42,18,2): 8 contraction vectors, 300,800 lifts, 104 SDS found (pipeline
  finds sets). N863 (69,13,1): 4 contraction vectors (+-(-2[0]+Q), +-(-2[0]+N)), 531,441 lifts each, 2,125,764 checked,
  0 SDS. Outputs `lift_N236.out`, `lift_N863.out`.
- Step 3a done: `controls_objects.py` -> `controls_objects.out`. 107 objects, 99 na (gcd(v,n)=1 or V trivial), 8 tested
  (O21 O22 O23 O25 O57 O61 O62 O100): 370 (chi,t) pairs, 298 with t != 1, 0 violations. Non-admissible t fail on
  O23, O25, O57, O61 (the test has teeth). Gordon's N1181, N1216, N3408 sets are not in the repo (no download).
- Step 3b: `allsds.rs` (plain 3^v enumeration, leaves = (3^v-1)/2 confirmed) on Z6 Z10 Z12 Z2xZ6 Z14 Z15 Z18 Z3xZ6
  Z20 Z2xZ10 (done), Z21, Z22 (running). Files `all_*.txt`. Checker `controls_lists.py` (+ `orbitform.py`).
- Normal form I derived for the yield (stronger than the card's t^(2p)): chi of order p, T2 = admissible t = 1 mod p and
  = 1 mod e2 (2-part of expV); if some t0 in T2 has t0-1 invertible on the odd part of V, a translate has X^(t) = g_t X
  with g: T2 -> V_2 a homomorphism (the unit is 1 because the trivial character of V gives psi0(X) != 0), so X is
  constant on the orbits of T3 = T2^e2. `yield_filter.py` enumerates those X exactly.
- Limits changed by the coordinator mid-run: 4 threads / 4 GB total, >= 2 GB left free; rest as before.
- My first normal form (T3 orbits, needs a t0 with t0-1 invertible on odd V) covers only 75 open rows. Replaced by the
  general form (orbitform.py, bottom): ONE admissible t = 1 mod p, X^(t) = gX with unit 1 (psi0 argument), g over
  V/(t-1)V up to units, X constant on the orbits of h -> th - g. This covers all rows with a nontrivial t.
- `yield_filter.py open-count`: 5,662 open rows, 2,036 with a nontrivial t for some p (the other agent's count reproduced
  by independent code). Strata (cyclic/non, worst-class orbit count): cyc <=10 224, 11-40 184, >40 18; non <=10 1410,
  11-40 182, >40 18. File `open_hypothesis.tsv`.
- `yield_filter.py exists` -> `yield_exists.out`: 229 exists rows, 9 meet the hypothesis (same 9), 8 alive, 1 cut, 0 dead.
- `yield_ten.out`: the ten claimed kills all die in my engine too; N478 (55,31,11) dies as well; N205/N207/N212 alive.
- Controls with the unit-is-1 check: objects 0 violations (`controls_objects.out`); lists rerunning.
- Running: Z22 enumeration (all_22.partial -> rename to all_22.txt when "group" line present), yield sample
  (`yield_sample.out`, seed 20261115, 10 per stratum).
- census chunks 0-680, 680-1360 running (yield_all_*.out); chunk 1360-2036 to start when a slot frees (4-thread limit). Z22 (started 02:13:56) and controls_channel running.
- census restarted with NODECAP 300k, ROWSEC 8 (the 1.5M/30 s run was too slow: 91 rows in 5 min; its partial output in slow_census_stopped/).
- Census done: 2,036 rows, 85 dead, 1,394 alive, 557 cut (300k nodes / 8 s per row). `dead_rows.tsv`.
- Z22 list done (666 s); `controls_lists.out` final: 12 groups, 6,136 sets, 83,114 pairs, 0 violations.
- `filter_on_lists.out`: 129 parameter sets with a set, 0 killed. `controls_channel_u2.out` (stopped by hand),
  `controls_channel_u34.out` (77 s): 0 violations.
- `validation.md` written.
