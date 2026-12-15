# H96 refuter notes (index-q reduction, N63320), 2026-11-19

Resume: read this file; scripts in this folder; nothing reviewed yet unless listed under Findings.

## Findings
- Rows (instances.csv, worktree): N4531 (140,127,6,[140]) open; N4535 (140,131,10,[140]) open; N6011 (160,123,2,[2,80]) open;
  N22027 (288,189,20,[3,96]) open; N27275 (320,181,60,[2,160]) open; N27407 (320,223,102,[2,160]) open;
  N63314 (475,238,117,[475]) open; N63320 (475,241,120,[475]) exists "Gordon: Prime Power Pair" (Yes@e3bf810);
  N63319 (475,241,120,[5,95]) is Open@e3bf810 in Gordon's db, exists here via O107. Keys match H96.tsv.
- Stage 1 uses only (G, n, M): N4531=N4535 one problem (Z140, n=121); N27275=N27407 one problem ([2,160], n=121);
  N63320=N63314 one problem (Z475, n=121). No `exists` row shares any of the 5 (G, n) except N63320 itself.
- Math (check 1) re-derived by hand: t=1+u(e/q), q∤u (t≢1 mod e); P⊂G' needs q²|e; t^j x = x + j u (e/q)x since
  (e/q)²x=0 for all x (e | (e/q)²); |P|=q needs the unique-factor hypothesis. Fixed translate: Lean
  IsSDS.exists_translate_fixed' gives one translate fixed by all t in M at once with only gcd(v,n)=1 (no gcd(s,v)
  or one-minus guard needed). q=2: w(y)=D(y)-D(y+p0) on G' is odd under p0 and t-invariant (t p0 = p0); twisted A=nδ
  derived (Parseval on odd part gives Σ_Q W² = n). Sound.
- wstage.py read: sound as far as read (signed orbits, forced zeros when t x = x + p0, split complement
  {x[-1]≡0 mod 4} is M-invariant when 4||e, W->-W symmetry, exact integer check). The four 8|e rows have leaves=0:
  the kill is just 4·#(non-forced cosets) < n (e.g. N6011: 10 of 40 cosets forced zero -> max ΣW² = 120 < 121).
- q2check.py (own code, orbits on G' not on Q, exact w w* = 2n(d0 - dp0) in Z[G']): Z140 n=121: 15 orbit pairs,
  413,700 MITM candidates (= 2 x F4's 206,850 leaves, both signs), 0 solutions. [2,80] n=121: 20 of 80 G' points forced
  0, max sum W^2 = 120 < 121. [3,96] n=169: 108 of 144 forced, max 72 < 169. [2,160] n=121: 100 of 160 forced, max 120.
  So N6011, N22027, N27275, N27407 die by counting alone; N4531/N4535 by a real (small) search. All 4 agree with F4.
- ctl_objects.py: 0 of 524 stored objects fall under the reduction (gcd=1, q^2|e unique, M1 != 1). (First run had my
  own header-parse bug: all 14 "applicable" failed the SDS check; fixed, then 0 applicable.)
- small_exh.py: every SDS in Z4, Z8, Z9, Z2xZ4, Z12, Z16, Z2xZ8 (exhaustive {-1,0,1}^G): all (SDS,q) cases where the
  reduction applies pass (fixed translate found; constancy; D'D'*-n P-periodic). Only trivial sets apply:
  k=1, G-d0 (n=1), G-2d0 (n=4). Thin positive control (as F4 said).
- n475.py: own Z475 orbit search (GF(p) values, exact supports via cyclotomic remainders). First design brute-forced
  2^34 (too slow, killed); now groups subsets by cheap-class keys. Running n=4 control.
- Gordon db (scratch/data/gordon/sds.json @e3bf810): "Prime Power Pair" entries: (27,17,8,[3,9]) Yes (no set),
  (55,31,15,[55]), (91,49,24,[91]), (187,97,48,[187]), (247,127,63,[247]), (391,199,99,[391]) All (sets),
  (475,241,120,[475]) Yes (no set); (475,241,120,[5,95]) Open. Gordon arXiv 2212.10630v1 Thm 4.1 (opened, HTML):
  n=m², q=2m-3, r=q+6 prime powers, G = (GF(q),+) ⊕ (GF(r),+), (4n-9, 2n-1, n-1), minus set N={(0,0)}. q=19, m=11:
  GF(19)+ ⊕ GF(25)+ = C5 x C95. Same pattern as N74 (27,17,8,[3,9]) (GF(9)+ = C3²), already a known filing issue
  (inventory H73 "N74 filed under [3, 9]"). Every r prime case is cyclic and has sets; both r non-prime cases sit on
  the group with Z_r instead of GF(r)+ and carry no set.
- Literature on the reduction: one search, no exact source. Closest opened: Gordon, "On difference sets with small
  lambda", arXiv 2007.07292, Lemma 2 (orbits of <m^s>, m^s = 1 mod exp(H), on H x Z_p are (O, h)), building on
  Arasu 1989 (Arch. Math. 53). Same spirit (multiplier power = 1 on a factor gives coset-like orbits), different
  setting (G = H x Z_p, p-part of order p, not q² | e).
- O107 (o107check.py): exact (475,241,120) SDS on C5xC95, s=239, one minus at (0,0), fixed by M=<11> mod 95={1,11,26}.
  Not a control of the reduction: exp = 95, no q² | e. F4 sibling.py checks |chi(D)|²=121 on chars nontrivial on
  the 5-part: true for every SDS, cannot fail; it tests nothing specific to the reduction.
- ctl_rows.py: rows of instances.csv under the reduction (gcd=1, q²|e unique factor, M1 != 1): none 5688, open 448,
  exists 1 = N63320 only. So no exists row/stored set can serve as positive control; only conflict is N63320 itself.
- n475.py n=4 control: 64 exact solutions on 5Z_475 (target |chi|²=4); includes P-2d0 (4 orbits). Running
  ctl_n475.py (n=4 membership of G'-2d0 and P-2d0, 3 planted targets) -> ctl_n475.out; main run n=121 -> run_n121.out.
  Collect: cat those two files (each prints its result lines at the end).
- RESULT n475.py n=121 (run_n121.out): 28 classes supported on the 35 orbits of 5Z_475 (exact supports), 55 size
  key tuples pass the 4 cheap classes, 2,854,986 grid pairs, 0 mod-p survivors -> 0 solutions. N63320 and N63314
  (same n, M, one minus) none. Controls (ctl_n475.out): n=4 gives 64 solutions incl. G'-2d0 and P-2d0; planted
  seeds 1,2,3 recovered (2 solutions each).
- Hand re-derivation of the counting kills: N6011 G'=Z2xZ40, M on G' = {1,11}, p0<->20: forced y=2 mod 4 (20 pts),
  max 4*30=120<121. N27275/N27407 G'=Z2xZ80, M on G' = {1,11,41,51}, p0<->40: forced y odd or y=4 mod 8 (100 pts),
  max 120<121. N22027 G'=Z3xZ48, M on G' = {1,13,25,37}, p0<->24: forced y odd or y=2 mod 4 (108 pts), max 72<169.
- F4 record gaps: n63320/stage1.out, subgroup/ctl.log, ctl_exists.tsv, w2.log are 0-byte files; stage1.py prints its
  counts to the console only, so "Result: 0" had no saved output (reproduced here).
- For the user (not pursued): N74 (27,17,8,[3,9]) has the same filing pattern (Prime Power Pair, r=9 not prime,
  no set); s=15 so exactly one minus; an exhaustive check is C(26,16)=5.3M subsets with the minus at 0.
- Character-free form (for Lean): D = D' + P W1 (W1 outside G'); cross terms D'(PW1)* lie outside G'; (PW1)(PW1)* =
  q P W1W1*; so on G': D'D'* - n d0 = lam G' - q (P W1 W1*)|G', P-periodic. For q=2: sum_c W(c)² = (D'D'*)(0) -
  (D'D'*)(p0) = n; forced zeros where t x = x + p0. The 4 counting rows need nothing more.
- He, Chen, Ge, "New constructions of signed difference sets", arXiv 2306.05631 (DCC 92 (2024) 2323-2340), opened
  (HTML): no (475,241,120), nothing on Z_475 or on Gordon's prime-pair groups. So nothing in print builds a set on
  Z_475; the only construction (Gordon Thm 4.1) lives on GF(19)+ ⊕ GF(25)+ = C5 x C95.

## Verdicts so far (2026-11-19)
(1) math SURVIVES (wording: guard unnecessary given Lean; twisted W is signed-invariant with forced zeros; t != 1 mod e).
(2) engines SURVIVES (wstage, stage1 sound; float filter is only a necessary filter); record gap: empty output files.
(3) controls SURVIVES but thin: nothing nontrivial under the rule; O107 exact but outside the hypothesis.
(4) rows: all 8 none recomputed (q2check.py, n475.py). (5) correction supported; Thm 4.1 group = C5 x C95.
(6) no printed source for the reduction found; cite Gordon 2212.10630 Thm 4.1 + sds.json keys for the correction.
Pending: broken.py (O107 flipped/moved must fail; Z140 planted recovered; perturbed target 0) -> task output.
- Broken inputs: O107 with one sign flipped or one point moved fails the exact check (broken_o107.py); q2check on Z140
  with a planted sparse W (seed 7, weight 13): 40 solutions incl. the planted one; perturbed target: 0. Seed 8's
  perturbed target made chi(ww*) negative and crashed my isqrt (my control code; an impossible target, not a miss).
  Dense planted run (broken_q2.py) too slow at mid weights, killed. Nothing of mine is running now.

## Done (2026-11-19)
Overall SURVIVES. Full report delivered as the final reply. Scripts: q2check.py, n475.py (+search_block.txt),
ctl_objects.py, ctl_rows.py, small_exh.py, o107check.py, ctl_n475.py, broken_o107.py, broken_q2s.py (broken.py,
broken_q2.py too slow, superseded). Outputs: run_n121.out, ctl_n4.out, ctl_n475.out, ctl_objects.out, exh16.out, exh2_8.out.
