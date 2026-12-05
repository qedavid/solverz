# Night 1 results (2026-12-01/02)

## Agent 4

Items: Theorem A orbit tests (WP2.4), DDG side result (WP4.10b), N51446/N53236 re-run (WP1.20), E30 checks.
Work files: `scratch/agent4/`. New binaries (uncommitted): `solver/src/bin/x_group_orbit_exhaust.rs` (E10's orbit
exhaust under any given unit group), `solver/src/bin/x_dds_search.rs` (DDS exhaust for item 2).

- **E30 C₄³ (item 4a), done.** `pds_dfs.py 4,4,4`: PDS count **0**, **56,202,132 nodes** = R101's count exactly;
  05:10–05:24 (14 min, one process; it ran at normal priority by mistake: the Store-Python alias dropped the
  wrapper's priority) → `experiments/E30/out/dfs_4_4_4.out`.
- **E30 bf on C₂×C₄×C₈ (item 4b), done.** `bf.py 2,4,8 21 8 6`: 27 classes, **2,452,011 unions, PDS count 0**;
  05:27–06:00 (33 min, below normal). (A first start at 05:24 died after 3 min with no output, cause unknown; rerun.)
  Both of E30's open checks are done; E30's README to update.
- **Theorem A (item 1).** Groups: `scratch/agent4/e_thA/theorem_a.py` (R120's `thm.py` for M_t, goodness, R1/R2, (c)):
  per row the units (a)/(b) fire on, H = ⟨them⟩, F = the translate step's fixing group. Adding (c) and R1/R2 changes
  nothing on the 15 rows. |F| / orbits: N9542 10/30, N19291 4/82, N26013 6/80, N26014 12/60, N31416 150/6,
  N31660 3/126, N31661 3/118, N31670 3/126, N31671 3/118, N33765 5/96, N33766 10/72, N33768 10/60, N39199 6/84,
  N39200 6/72, N39376 6/84. Validation on all 117 `exists` rows with F ≠ 1: 96 found, 21 cut (cap 10⁸ for the first
  100 by orbit count, 10⁷ for the last 17), **0 none**; the binary's own checks (orbits by hand, E10's known sets,
  (79,40,2) killed) pass. Experiment number **E35** (claimed; E34 is agent 3's).
  **Exhaust of the 15:** killed (no F-orbit union is an SDS): **N31416** (1 node: 6 orbits, no union of size 20 + 1),
  **N9542** (926,969 nodes), **N33768** (1.2·10⁶), **N33766** (3.3·10⁷). Candidates remain (cut): N26014 at 5·10⁸;
  N39200, N26013, N19291, N39199, N33765, N39376, N31661, N31671, N31660, N31670 at 10⁸ (60–126 orbits).
  Independent cross-check with R89's `exh.rs` (X = G − D model, own orbit BFS, solutions rechecked on G): controls
  N1216 16 sets and N3408 24 sets (= R89's counts); N9542 0 sets (1.7·10⁶ nodes, done), N31416 0 (1 node);
  N33766/N33768 interrupted (the harness reaped the job under memory pressure), resuming. (Usage-limit pause
  ~07:30–13:29; resumed 13:29.) R89's engine is slower here: N33766 not done in 550 s, N33768 not in 170 s; a 1-hour run on both (13:56–14:56): **N33768 0 sets (233,517,003 nodes, 706 s, done)**; N33766 not finished in the hour, so it rests on one engine. Recorded as **E35** + index row (`experiments/E35/`, groups reproduce from the folder).
- **DDG (item 2), E36 claimed.** Direct exhaust instead of the fold: `x_dds_search` lists every D ∋ 0, |D| = 15, with
  D D⁽⁻¹⁾ = 15 + 6(N − 1) + 7(G − N), for every subgroup N of order 8 of each abelian G of order 32 (all 239 pairs; the
  complement covers (32,17,8,9)). Validation: on all 5 groups of order 16 × 5 parameter sets (N of order 4), counts
  equal to the independent `brute.py` (every k-subset) on all 285 (group, N, parameters) cases, 58 of them positive
  (e.g. DS(16,6,2) in Z₂×Z₈ found, none in Z₁₆); order 32: 239 subgroups of order 8, 219 with a split involution
  (= ddg.py), and the trivial (32,7,6,0) DDS N∖{x} found, count 7, on every one. **Result: 0 sets on all 239
  pairs** (13:31–13:54), including the fold's 20 uncovered pairs. Since λ₁ ≠ λ₂, the classes of an abelian Cayley
  DDG are the cosets of N = {0} ∪ {g : DD⁽⁻¹⁾(g) = λ₁}, so this excludes **every** abelian Cayley DDG with these
  parameters (stronger than the brief's "split involution" form). Recorded: `experiments/E36/` + index row.
  **Draft §9.5 sentence** (for the refuter in the morning):
  > For the divisible design graphs with parameters (32,15,6,7,4,8) and (32,17,8,9,4,8), open in the table of
  > [DDG table], an exhaustive computer search finds no divisible difference set with these parameters relative to a
  > subgroup of order 8 in any abelian group of order 32, so neither graph is a Cayley graph of an abelian group; not
  > checked in Lean, and both entries stay open.
  (Fallback if only the fold is wanted: "...the fold to an SDS(16,9,0) ... excludes those whose class subgroup holds an
  involution outside 2G".) The DDG table's citation key needs checking (E20 names it G23 only).
- **E30 done; README and index row updated** (`experiments/E30/README.md`, `_experiments.md`).
- **Item 3 (N51446, N53236), R89's `exh.rs` re-run by us:** `rm_groups.py` (R89's, path argument added) gives the
  same T (|T| = 15; 45 and 42 orbits); `exh.exe`: controls N3408 24, N1216 16 sets; **N51446 0 sets (13,359,118
  nodes), N53236 0 sets (9,253,080 nodes)**, node counts equal to R89's forward run. Second engine (ours,
  `x_group_orbit_exhaust`, same T): N53236 none (51,129,823 nodes), controls found; **N51446 none (1,382,844,834 nodes, 1,353 s)**.
  Recorded as **E37** + index row. **Labels:** `searches.tsv` is generated by
  `searches.py` from `late.tsv` (a direct edit would be overwritten), so I set the two R89 records in **`late.tsv`** to
  `exhaustive`, evidence "R89: r5/exh_extra.out, 0 sets, both orbit orders; own re-run E37/exh3.out: 0 sets, same
  node counts" (only those two lines changed), then ran `searches.py` and `opencases.py` (~14:10). e-audit: N51446
  E → E (already E by E32/R53), **N53236 − → E**. Note: the rerun also picked up agent 3's uncommitted
  `search_trace.py` change (E34 pass 1: 30 cases traced E), so `\openSearchExh` went 529 → 560 (= 30 + N53236),
  `\openSearchNoProof` 536 → 505, cert bands 294/151/59/25 → 313/157/64/26. Pre-run copies:
  `scratch/agent4/searches_before/`.
- **Extras (WP2.12 C71 count):** the 13 C71 "B rows" (`scratch/w19/g3r-progress.md`: N10739, N4034, N8415, N8416,
  N8421, N8422, N33330, N33331, N33405, N33406, N41317, N41355, N41435) are **all 13 still open** (instances.csv and
  census `open.tsv`): ≥ 10, so by decision WP2.12 C71's B part is worth doing. C41/C58 open counts **not done**: their
  row lists are not in one file (C41: the 175 exploration quotient kills minus R47's 141, `scratch/tomo3/`; C58: Z62's
  "12 more rows", list not found in the records).

## Agent 1

Items: Lean lane (N28227 via Kovaľ PDS, E6 sets, generator fixes, heavy rows, 4ndrxxs). Started 05:13 by the machine clock (Tue 2026-12-01).

- **Generator fixes (item 1c), files fixed; builds queued.** `JoinCosetRows/Part36S11.lean` and `Part37S16.lean`: the
  duplicated row theorems (`n51446_not_hasSDS`, `n60368_not_hasSDS`) removed from the last slices; cause fixed in
  `solver/joincosetrows.py` (the last chunk took the row theorem: `texts[i:i + CHUNK]` → `texts[i:min(i + CHUNK,
  len(texts) - 1)]`). `KleinJoinRows/Part05.lean` regenerated by `solver/kleinjoinrows.py write 05 N3985 N23549 N23550
  N23579 N23580` (no `--settle`): the diff is exactly N58697's block removed plus the intro line (original kept in
  `scratch/night1/KleinJoinRows-Part05.orig.lean`).
- **Objects written:** O529 (N28227), O530–O532 (E6 sets beyond the table), rows in `objects/_objects.md`.
  New generator mode `solver/answer.py beyond <object> <ranges> [modules]` → `lean/SignedDifferenceSets/BeyondSets/O<n>.lean`
  (states `HasSDS` for the group and parameters; no Instance).
- **(a) N28227 SDS(324,137,56,[3,3,6,6]) — settled (exists), pending the user.** Object O529 = P − [0] for Kovaľ's
  (324,136,58,56) PDS P (Zenodo 10.5281/zenodo.23210829, Construction 5.4) in Z₂² × Z₃⁴, moved to C₃ × C₃ × C₆ × C₆ by
  CRT (x = 3u + 4w); checked directly on that group (`scratch/night1/n28227_object.py`). Lean:
  `SignedDifferenceSets.Answer.N28227.hasSDS` (`answer.py split O529 N28227 8`, Kovaľ credited in the doc-string),
  `lake build --wfail` 79 s, peak 3.13 GB; axioms [propext, Classical.choice, Quot.sound]. Imported in the root.
  instances.csv not changed.
- **(b) O530 (601,225,9) on C₆₀₁ built:** `SignedDifferenceSets.BeyondSets.O530.hasSDS : HasSDS (ZMod 601) 225 9`,
  9 shift ranges, 254 s, peak 3.76 GB (axioms: batch check at the end). Beyond Gordon's table: no case settled.

## Agent 3

Items: E26 completion (C91S, Q2 and the cheap stopped rules on the cases one criterion excludes), E28 gaps, Q2 on
N785/N789/N839/N851, the exact re-run of the 47 float-enumerated E cases (E34). Started 05:10 by the machine clock.
Executor: `experiments/E26/pool.py` (persistent workers, below normal, 60 s / 4 GB per run, a run starts only with
>= 10 GB available, at most 3 workers and 2 running Q2; queue in `scratch/night1-a3/queue/`, log `pool.log`).
RAM note: from about 05:40 the machine had 9–10 GB available (explorer.exe at 11.8 GB private, two lean at 4.7–4.9
GB): runs wait for the 10 GB line, so progress is slow while that lasts.

- **E26 completion (item 1): running since 05:14.** 15,140 cases (reproduced: `none` cases exactly one criterion
  excludes in the matrix, criteria grouped as E27). Plan (`experiments/E26/complete.py plan`): only the unknown rules of
  the *other* criteria per case, cheap first, a run skipped once another criterion kills the case: RuleT 14,226,
  RuleT79 8,775, C26halfOrb 702, C91S 9,571, Q2 10,826 runs at most. Output `experiments/E26/complete/runs.tsv`.
- **E28 gaps (item 2): running since 05:15**, 1,066 runs (RuleT 499, RuleT79 130, C91S 308, C26halfOrb 5, Q2 124 on
  `exists` with v > 300); `experiments/E28/gaps.tsv`. At 05:41: 964 done, **0 KILL**.
- **RAM classes (05:45, 05:55):** a run's RAM cap is now per rule (cheap rules 1 GB, C91S 2 GB, Q2 2 GB: in 60 s
  Q2 stayed under 0.5 GB on E28's runs), so it starts with cap + 6 GB available (7 / 8 / 8 GB): the machine sat at 8–10
  GB available. Item 3 keeps its 11 GB start line.
- **E34 exact lists (item 4): engine built and validated; the 47 cases running (60 s each, one process).** Design
  (`experiments/E34/README.md`): join.py's lists with every float step replaced: exact-rational Fincke–Pohst for value
  sets, `xenum.rs` (enumk's orbit search with every |ψ(S)| test in certified integers: inputs within 2^-20, proven error
  bounds, a branch cut only when the bounds exclude the target), exact integer leaf checks, and for orders where the
  orbit search is too slow the structure engine's spectral builder with R54's exact lattice engine (xeng.py) in place
  of latmin3.exe. Validation: **20 of 20** rows equal to R53's independent exact engine ind12 (contraction count and
  every list size; 4 rows with a set, one empty list). First case: N16297 contraction 26, u = 2 list 3,528 = the join's
  record.
- **(b) O531 (1289,484,20) on C₁₂₈₉ built:** `SignedDifferenceSets.BeyondSets.O531.hasSDS : HasSDS (ZMod 1289) 484 20`,
  42 ranges, 1,360 s, peak 3.81 GB (axioms: batch at the end). No case (beyond the table).
- **(4) 4ndrxxs setup:** repo copied (without `.git`) and re-scanned (no `#eval`/`run_cmd`/macro/elab/`IO`/extern/
  `unsafe`/`native_decide`/`sorry`/axiom); toolchain leanprover/lean4:v4.36.0 installed with elan; Mathlib v4.36.0
  cache fetched (9,117 files). The build folder lives at `F:\WIN_DATA\lean\4nb` (junction from
  `scratch/4ndrxxs-build/`): under the long worktree path 53 deep Mathlib oleans exceeded Windows' 260-character
  path limit and failed to unpack. Our `lean/` untouched. Build pending (after our Lean lanes).

## Signed-Lehmer

Agent, started about 05:30; files in `scratch/signed-lehmer/` (`notes.md` first). Nothing committed, paper untouched.

- **Method (Lehmer 1953, Storer 1967).** D = ε₀[0] + Σ εᵢCᵢ on the octic classes of GF(q): DD⁽⁻¹⁾ = k[0] + Σ λₘCₘ with
  λₘ = Σ εᵢεⱼ (j−m, i−m) + ε₀(εₘ + ε_{m+4f}); SDS iff λ₀ = … = λ₇. With 64(i,j) linear in (q, x, y, a, b)
  (q = x² + 4y² = a² + 2b²; four cases: f parity, 2 a fourth power or not) this is 7 linear equations cut with two
  quadrics. Forms fitted and exact on all 2,460 fields of E6 (prime powers included, x, y, a, b from Jacobi sums) and at
  p = 101123161.
- **Agreement with E6.** Exact re-enumeration of all 3⁹ − 1 sign choices from the cyclotomic numbers: same hit counts
  and classes with the same (k, λ) at all 2,460 fields. The derived conditions predict exactly E6's hits and non-hits.
- **Complete for primes.** All 501 classes (negation, shifts, change of primitive root) × 4 cases solved exactly. For a
  prime p ≡ 1 (mod 8), apart from the trivial sets and the Paley set, D is an SDS exactly in these cases, and always
  p ≡ 9 (mod 16) with 2 a fourth power (this explains E6's "all ≡ 9 mod 16"):
  - L1 (Lehmer): p = 9 + 64w² = 1 + 8t²: C₀, G − C₀, G − 2C₀. Primes: 73, 104411704393, 160459573394847767113, …
  - L2 (Lehmer): p = 441 + 64w² = 49 + 8t²: C₀ + [0], its complement, G − 2(C₀ + [0]). Primes: 26041, 660279756217, …
  - **S1 (new to us):** p = 25 + 64w² = 18b² + 8b + 1: D = C₀ − C₁ − C₃, an SDS (p, 3(p−1)/8, w²), n = (23p+1)/64.
    Primes: 89, 601, 87641, **101123161** (checked directly: (101123161, 37921185, 1580049)), 1204160325280281689, …
  - **S2 (new to us):** p = 1225 + 64w² = 18b² − 56b + 49: D = C₀ − C₁ − C₃ − [0], an SDS (p, (3p+5)/8, (p−9)/64).
    Primes: 1289, 608847661675922180606186761, …
  - Sporadic, provably nowhere else (two conics meet in finitely many points): (73, 36, 4), (73, 64, 0), the second
    (89, 33, 1), (4201, 2625, 65); among prime powers ≤ 10⁵ also (25, 12, 1) (same class as (73, 36, 4)) and
    (361, 316, 141).
- **Corrections to E6's reading.** (601, 225, 9) and (87641, 32865, 1369) are one family with the first (89, 33, 1)
  (E6 did not identify classes under change of primitive root, so it saw at most two fields per shape); (1289, 484, 20)
  is the same shape with −[0]; (4201, 2625, 65) is isolated.
- **Infinitely many?** Proven: each of L1, L2, S1, S2 is the set of primes in finitely many binary recurrences
  (t² − 8w² = 1, 49; u² − 18w² = 7, 343), so at most O(log x) members up to x. Heuristic: about c·log log x members,
  so infinitely many but very thin; below 10³⁰⁰: 5, 5, 8, 6 (probable) primes. Open: infinitude, exactly as for
  Lehmer's sets.
- **Limits.** Forms fitted rather than copied from the tables (a proof given that such forms exist); prime powers
  beyond 10⁵ not examined for the four families; no new literature search for S1/S2; primes above 3·10²⁴ are
  Miller–Rabin probable primes; the continuation of Lehmer's lists is matched from memory only. None of this is in
  Lean.
- **Proposed statement:** `scratch/signed-lehmer/notes.md`, last section.
- 07:30 status: JoinCosetRows.Part36S00–S09 built (S00–S09 except S02: 429–782 s, 4.0–4.7 GB each); BeyondSets.O532
  Set, Part01, Part03–Part07 built (~12–18 min, 3.86 GB each). Part36S02 and O532.Part02 were killed by lean-build's
  watchdog at ~06:05 (machine free RAM fell under 4 GB) and are re-queued. Johnson's build stopped at Big084 (06:18,
  89/114 oleans; its agent was interrupted), so the heavy lane is not started yet.
- **Interruption (usage limit), about 06:35–07:28.** The pool kept running; the E34 runner was stopped by the harness
  (machine low on memory while idle; lean at 4.5–4.9 GB ×2) after 24 of 47 cases; resumed 07:29 on the other 23.
- **Item 2, E28 gaps: done, no fire.** 1,066 runs on the 650 `exists` cases (RuleT 499, RuleT79 130, C91S 308,
  C26halfOrb 5, Q2 124 with v > 300): **0 KILL**; 10 undecided (Q2 60 s timeouts N24490, N35840, N36846, N62263,
  N70459; C91S N35840, N36846, N70459; rule T node cap N44181, N5644). "No test rules out any of the 650" now holds
  for every rule on every case except these 10 pairs and E27's 4 Q2 timeouts (N4642, N9959, N11602, N22837 at 600 s).
  Recorded in E28 (`gaps.tsv`, `gaps.out`).
- **Item 3, Q2 on the rule P candidates: done.** N789 (65,49,23): **Q2 kills it** (C73 mode, p = 13; 501 s, 4.4 GB).
  N785 (65,36,10), N839 (68,21,4) Z2×Z34, N851 (68,55,38) Z2×Z34: Q2 went over the 6.5 GB cap (454 / 330 / 653 s):
  undecided. So ex:ruleP's replacement: the smallest is N785 (65,36,10) in Z65 if Q2 counts as open there; Q2 itself
  would need > 6.5 GB (not run larger: the machine's free RAM). Recorded in E27 (`night_q2.tsv`).
- **Handback at ~07:35 (Agent 1 stopped here).** Still running detached (not supervised any more):
  `scratch/night1/queue2.sh` lane A (`laneA2.txt`: Part36S10, S11, S02 retry, Part36, Part37S00–S16, Part37) and lane B
  (`laneB2.txt`: O532.Part08, KleinJoinRows.Part05, O532.Part00, O532.Part02 retry, O532 join); logs
  `scratch/night1/lane{A,B}.log`, per-module `scratch/build-<Module>.log`. Not started: heavy lane
  (`scratch/night1/heavy.sh heavy.txt heavy.log`; waits for Johnson's build, stopped at Big084), root imports for
  O530/O531/O532/JoinCoset/KleinJoin, the axioms batch, the root build, the 4ndrxxs build.
- **Cases settled tonight (pending the user):** N28227 only (`Answer.N28227.hasSDS`, axioms clean, in the root).

## Agent 2

Item: the E-pattern criterion (C63's "Tried", R63's idea) on paper, tested, with a Lean plan. Work files:
`scratch/epattern/` (`proof.md` is the full text; engines `epat.py`, `lean_mock.py`, `lean_mock2.py`, `mock_general.py`,
`differential.py`; outputs named there). Nothing committed, no Lean built, paper not touched, instances.csv not changed.

- **Statement (proof.md §2).** Under Result thm:ma's hypotheses with b ≥ 1 (H = ℤ_{p^j} × K, P of order p, fibres c,
  n′ = n/p^(2b)) the coset sums are Y = a + p^b E with a constant on the cosets of P, E ≥ 0 with minimum 0 on each coset,
  E ≤ ⌊2c/p^b⌋, and (E1) C_E(g) − C_E(g + du) = n′([g = 0] − [g + du = 0]) for all g and d ≢ 0; ζ = a + p^(b−1)σ_E is
  the divided contraction on H/P (prop:divided); box and C7's count hold. No such (ζ, E) ⇒ no SDS. Corollaries of (E1):
  the defect identity, at most n′ non-constant cosets, and no difference of H/P occurs exactly once among them.
- **Proof: complete on paper, journal level, no gap found; not yet reviewed.** Uses C3, C7, C21
  (`Ma.dvd_contract_sub`, `IsSDS.dvd_contract_nsmul`); C5 and C46 are not needed. A converse holds: the criterion is
  exactly "no Y on H meets C3, F1, box, C7", i.e. the tower's top-level test, factored so that E is searched without a.
- **Kill test.** All six cases excluded in 5 s (N341, N1824 by box + count; N6058, N6059, N20958 by box alone; N16721
  because (E1) has no solution at all on C₅ × C₁₇ — also by hand), confirmed by two further implementations and, for
  N341, by brute force from the definitions (0 vectors, 6.9·10⁷ nodes). Nothing that exists is excluded: 0 violations
  on 13,395 (set, quotient) pairs from 1,233 known sets (532 objects, Johnson's 701), 13,395 of 13,395 broken inputs
  caught; pipeline on the 487 `exists` rows with a Ma quotient: 679 FOUND, 151 CUT, 0 KILL, every CUT row covered by a
  real set; differential against brute force: 425 + 111 parameter sets agree, 0 disagree.
- **Reach: 27 open cases** (lower bound; 2,309 of 4,692 runs cut): the six, plus N1821, N14149, N14150, N16674, N20898,
  N27293, N27294, N35295, N35297, N35325, N35327, N41357, N49404, N49478, N56610, N56698, N61286 (all j = 1, c < p^b,
  n′ = 4), plus N24376, N2447, N32118, N32157 outside that regime (single engine for the last three). N49404 and N49478
  are open in Johnson's release too.
- **Lean plan (proof.md §5).** Scope j = 1, c < p^b (23 cases). Certificate = `MaTowerCert`'s quotient fields + the list
  of roots ζ; the checker recomputes supports, sizes and patterns. Counted work 5·10⁴ – 5·10⁶ steps per case for the six
  and N1821 (N16721: none beyond the supports), not measured in the kernel. New `MaEPattern.lean` (~700–1,000 lines),
  tests, rows, `solver/epatternrows.py`; `MaTower.lean` unchanged. Estimate 3–4 days with refuter and builds; the
  E-only end alone (N16674, N16721, N41357, N61286) about 1 day.
- **Open points.** Kernel cost unmeasured; N27293/N27294 need a root index (2·10⁷ tests); controls in the exact kill
  regime are few; literature for (E1) not searched tonight. The four "(E1) alone" cases also follow from a direct count: no
  admissible support exists in C₁₇, C₁₁, C₃₁ (`s2_cyclic.out`).
- **Second interruption (usage limit), about 08:05–13:29.** The pool kept running throughout (13:29: 22,070 runs);
  E34's pass 1 finished (47 of 47).
- **Item 4, E34 pass 1 (60 s per case): 30 EQUAL, 0 DIFFER, 17 undecided.** Every list the decision used has
  exactly the recorded size on 30 cases: join 11 of 12 (N16297, N27530, N29670, N31656, N49463, N52090, N52420, N54352,
  N54397, N60399, N69738; not N31358, contraction cut), structure 19 of 35 (N24896, N24956, N25001, N30801, N52050,
  N54532, N60736, N60751, N60845, N69017, N69219, N69365, N69383, N69553, N69554, N69578, N69579, N69688, N69689).
  Stronger than the record on three join cases: N31656 (u = 3), N52090 and N52420 (u = 8, a list the join had cut)
  have a **complete empty exact list**, so they are `none` from the lists alone (given C10 and Thm 3.4). No list
  differed anywhere: no floating-point drop found. Undecided at 60 s: 10 with the contraction cut (N31358, N43586,
  N43587, N43598, N43599, N58764, N58878, N61688, N69161, N69339) and 7 with a channel list
  cut (N24870, N24895, N24955, N25000 u = 8; N35235 u = 3; N49366 u = 6, 12; N49464 u = 3–12). Pass 2 on these 17 at 300 s per case (a longer time cap than the
  scans' 60 s; RAM cap 1 GB, peak 0.56 GB): running since 13:31.
- **13:31: start line back to cap + 4 GB** (coordinator: the user is away): cheap rules start at 5 GB available,
  C91S and Q2 at 6 GB, E34 at 5 GB. Queued: Q2 on N785 again with a 9 GB cap (starts at ≥ 13 GB available, one at a
  time), `experiments/E27/night_q2b.tsv`.

## Agent 1b

Takes over agent 1's Lean lane at 13:29 (after the usage-limit pause). RAM rule from the coordinator: start a process
only with free RAM >= its peak + 4 GB (the user is away); one heavy build at a time.

- **Light lanes, finished before the pause.** Lane A (10:27 done): JoinCosetRows Part36S00–S11, **Part36**, Part37S00–S16,
  **Part37** all built clean (`--wfail`). Lane B (08:24 done): BeyondSets.O532 Set, Part00–Part08 and **O532** built
  clean. **KleinJoinRows.Part05 failed**: (1) 73 `maxHeartbeats` linter warnings (no comment on `set_option
  maxHeartbeats 0 in`); (2) a real error, `decide` proved N3985's `CosetRow [2,66] [1,33] (4*1) 108 8 5 34` false.
- **Cause of (2), generator bug, fixed.** `solver/kleinjoinrows.py` took t = the least prime of m (n = 4m²) and ignored
  the prime 2 | n: C10 needs t to be a power of *every* prime of n mod lcm(ds). For N3985 (ds [1,33], n = 100) t = 5 is
  no power of 2 mod 33 (N58697's earlier failure, same `100 0 5 10` row, is the same bug). New `multiplier()`: p if it
  qualifies (so the built parts regenerate unchanged), else the element of largest order in ∩_q ⟨q⟩ mod lcm(ds); N3985
  gets t = 4 (= 2² = 5⁸ mod 33). Lean rechecks `CosetRow` anyway, so nothing unsound was ever accepted. (1) fixed in
  the generator too (comment `-- large literal lists and kernel decide`, as Parts 01–04 carry).
- **Part05 regenerated** with N23549, N23550, N23579, N23580 only (diff = N3985's block and the intro line; the file
  with N3985 kept as `scratch/night1/KleinJoinRows-Part05.with-n3985.lean`); rebuilding since 13:32.
- **N3985 moved to a new KleinJoinRows/Part16.lean** (t = 4): `check` still kills it (L0 6 lists, cost 999,522; L1 12,
  cost 1,041,812; join ops 6,696), about the cost of Parts 09–12 (593–694 s, 3.9 GB each). Build queued.
- **4ndrxxs Mathlib cache fixed:** `lake exe cache get` rerun from `F:\WIN_DATA\lean\4nb` itself: "Already
  decompressed 9117 file(s)", exit 0 (log `scratch/night1/4n-setup3.log`).
- **14:03 built clean:** KleinJoinRows.Part05 (N23549, N23550, N23579, N23580; 350 s, 3.22 GB) and Part16 (N3985; 867 s,
  3.27 GB; a first try at 13:37 was killed by the watchdog at 3.8 GB free, retried alone). **Imported in the root:**
  BeyondSets.O530, O531, O532, JoinCosetRows.Part36, Part37, KleinJoinRows.Part05, Part16. Axioms batch 1
  (`scratch/night1/ax_batch1.lean`, 10 theorems) running since 14:03; then the heavy lane (`scratch/night1/seq2.sh`;
  order N36257 8.5 GB → Part30 → MFG 10, 09, 03, each when free RAM ≥ peak + 4 GB).
- **4ndrxxs:** `lake build --no-build Mathlib` in `F:\WIN_DATA\lean\4nb`: "All targets up-to-date (18249 jobs)", so
  their build needs no Mathlib compile. Prepared: `scratch/night1/4n/build4n.py` (module-at-a-time scheduler, imports
  first, ≤ 3 jobs, RAM gate peak + 4 GB, watchdog at 4 GB, below normal) and `scratch/night1/4n/Cases4n.lean` (our 21
  rows, each `¬ ∃ f : <our group> → ℤ, IsSDS k λ f` from their `norm_cofactor_through_thirty`). Runs after the heavy lane.
- **Axioms batch 1 (14:03–14:05, 1 min 50 s, not 7.5 min):** all 10 depend only on [propext, Classical.choice,
  Quot.sound]: O530/O531/O532 `hasSDS`, JoinCosetRows `n51446_not_hasSDS`, `n60368_not_hasSDS`, KleinJoinRows
  `n23549`, `n23550`, `n23579`, `n23580`, `n3985_not_hasSDS` (`scratch/night1/ax_batch1.out`).
- **Newly settled (none), pending the user, instances.csv untouched:** N51446 SDS(429,357,249) `JoinCosetRows.Part36`;
  N60368 SDS(462,297,72) `JoinCosetRows.Part37`; N23549 SDS(296,256,60,[2,2,74]) and N23579 SDS(296,284,88,[2,2,74])
  `KleinJoinRows.Part05`; N3985 SDS(132,108,8,[2,66]) `KleinJoinRows.Part16`. (N23550, N23580 in Part05 are already
  `none`: a second proof.) O530–O532: beyond the table, no case.
- **Root build --wfail, about 14:16: passes** (`lake build --wfail SignedDifferenceSets`: "Build completed successfully
  (12155 jobs)", nothing left to build; the root with the 7 new imports had been built at 14:05 by Johnson's lane).
  Note for the commit: 4b711658 committed the root with these imports, but `KleinJoinRows/Part16.lean` (untracked),
  `Part05.lean` and `solver/kleinjoinrows.py` (modified) are not committed yet.
- **4ndrxxs build running since 14:11** (`scratch/night1/4n/out/`, log `build4n.log`, per-module logs). Lake 4.36
  warns on every non-`module` file importing Mathlib ("designed for use with the module system; consider adding
  `module`"), which fails `--wfail` on their unmodified files. So the scheduler builds without `--wfail` and fails a
  module on any *other* warning (same check as `--wfail` minus that one notice). First modules 14–94 s, ≤ 2.8 GB.
  The heavy lane (restarted 14:07, N36257 at 8.3 GB = its twin's measured peak) waits for free RAM ≥ 12.3 GB and
  starts when the 4ndrxxs jobs leave room; the scheduler starts nothing while a heavy-lane job runs.
- **14:49:** the heavy lane's first slot request (N36257) starved beside the 4ndrxxs jobs, so I stopped it before any build and chained it after the 4ndrxxs build (`scratch/night1/after4n.sh`): 4ndrxxs first (21 cases), then N36257 → Part30 → MFG.
- **Item 4, E34: done. 35 of 47 EQUAL, 0 DIFFER, 12 undecided** (pass 2, 300 s, on 17: N24870, N24895, N24955,
  N25000 u = 8 = 5,776 each and N35235 u = 3 = 6,240 now equal). Equal: join 11 of 12, structure 24 of 35. No list
  differed anywhere. Undecided: N31358, N43586, N43587, N43598, N43599, N49366, N49464, N58764, N58878, N61688, N69161,
  N69339 (contraction or a u = 2/3/6/12 list not finished in 300 s). `search_trace.py` now accepts E34's EQUAL as the
  exact trace (structure: "the lists equal the exact lists; R58's own join on them"; join: "...; join.py's join (R53)");
  `searches.py` and `opencases.py` re-run: **35 cases back to E**; \openSearchExh 565, \openSearchNoProof 500,
  \openSearchCut 978, \openSearchNever 1,055 (the last two moved with other agents' changes too). Recorded as E34
  (README, `_experiments.md`); `e-audit.tsv`, `searches.tsv`, `searches.md` regenerated.
- **Item 1, E26 completion: still running (14:50)** in the pool (pid 14096, 3 workers; it keeps running after this
  agent stops; `scratch/night1-a3/queue/stop` ends it after the running runs). 25,634 runs done of at most 44,100;
  **4,550 of the 15,140 cases have a second criterion now** (RuleT 2,769, C91S 1,761, Q2 20); left: about 1,300 RuleT,
  1,300 RuleT79, 702 C26halfOrb, 4,400 C91S, most of the 10,826 Q2 (many will be skipped). Interim only-it counts and
  the method in E26's README (section "Completion run"); `python experiments/E26/complete.py summary` refreshes them.
  data/reach.tsv regenerated (analyze.py, curate_reach.py) with **no change**: its reach and Only-it count complete
  scans only, and the four stopped rules stay prefix scans; overview.py and census.py re-run.
- **Queued:** Q2 on N785 with a 9 GB cap (starts only with ≥ 13 GB available).

## Signed-Lehmer fix

Agent, 2026-12-01, after R123 (FLAWED). Files: `scratch/signed-lehmer/` (`notes.md`, `pell.py`, `primality.py`,
`curves12.py`, `pell.out`, `pell.summary`, `pell_certs.json`; the first list kept as `pell.out.v1`). Nothing committed,
paper untouched. This replaces the prime lists and counts of the "Signed-Lehmer" section above.

- **Flaw 1, `pell.py`.** Both signs of u are tested (b may be negative; one sign always works, so every Pell solution
  counts); orbits from both signs of every seed, equal to brute force over w ≤ 2·10⁶; each q re-checked in its second
  form. Also fixed: the old L1 bound was t < 10¹⁵⁰ instead of q < 10³⁰⁰, and its "deterministic" Miller–Rabin used 12
  bases up to 3·10²⁴ (12 bases are proved only to 3.18·10²³; now 13 bases, proved to 3.317·10²⁴). Below 10³⁰⁰:
  - L1: 195 solutions, 5 primes: 73, 104411704393, 160459573394847767113, 103 and 119 digits; all proved.
  - L2: 584 solutions, 5: 26041, 660279756217, 1170981173979393997260217, 60 digits (proved); 287 digits (probable).
  - S1: 196 solutions, 13: 89, 601, 87641, 101123161, **783552089** (fifth), 1204160325280281689,
    275606186384944356472894809689, 3787286637619802811139245607627160338916441, 77, 79, 80, 92 digits (these twelve
    proved); 193 digits (probable).
  - S2: 389 solutions, 6: 1289, 608847661675922180606186761, 52, 64, 113 digits (proved); 89 digits (probable).
  - Proved = strong test to the 13 bases 2..41 below 3317044064679887385961981 (Sorenson–Webster 2017), else an N−1
    certificate (Pocklington, or Brillhart–Lehmer–Selfridge Thm 5; factors of q − 1 by rho and ECM), re-verified from
    `pell_certs.json` (26 of 26). Probable = 13 fixed + 40 random strong tests; no certificate found in 90 s.
- **Flaw 2, the 12 curve classes.** Written out in `notes.md` ("Curve classes by hand"; `curves12.py` prints the
  systems): in every curve case of the twelve the system is X = ±A, Y = B = 0, so q = X² is a square. None is of the
  type q = 4Y².
- **Flaw 3, L2's parity: proved.** In ℤ[√2] the solutions of t² − 8w² = 49 are ±(3+2√2)ᵏ times 7, 11 ± 6√2; w odd
  forces k even, and then 3 | w, so 9 | q (or 7 | w and 49 | q). Same argument: L1 with w even has 9 | q. So for primes
  the conditions without parity are Lehmer's. Also checked on all solutions with w < 10²⁰⁰.
- **Flaw 4, sources.** "As I remember" is gone: the forms are Lehmer's (1955; Storer 1967; neither opened), matched to
  Li–Momihara arXiv:2507.18045 Table 1 (f even, all entries) and Huczynska–Johnson arXiv:2201.07553v3 Thm 7.4 (f odd,
  the row (i,0)), with x = −X, a = −A (R123 finding 6). Left open and said so: the f-odd entries beyond (i,0) rest on
  the unopened originals plus the numerical checks (2,460 fields, 5,598 primes to 10⁷, p = 101123161).
- **Flaw 5, credit.** (73,64,0) is a CW(73,64) (Arasu–Hollon Table 14, E20 row AH-[73]-64; family attributed to
  Seberry Wallis–Whiteman 1975, not read), its zero class C₆ a (73,9,1) planar difference set; (73,36,4), (73,64,0),
  (89,33,1) were "exists" (E6: N970, N982, N1549). New as far as we know: the sets at 601, 1289, 4201, 87641,
  families (iii), (iv), and the completeness.
- **Flaw 6.** Final theorem, proof sketch and credit: `notes.md`, "Statement for a claim file"; §8 remark draft
  (labelled proved on paper, not in Lean; O530–O532 in Lean): same file, last section. `lehmer53` is not in
  `refs.bib` yet.
- **Limits.** Three members are probable primes only (L2 287, S1 193, S2 89 digits). Prime powers above 10⁵ not
  examined for the four families (the statement is for primes). The corrected statement has not been to the refuter.
- Compute: one thread, below-normal priority, under 100 MB, about 8 min.

## C113 Lean

Item: C113 (the E-pattern criterion) in Lean, the E-only end first. Log: `scratch/epattern-lean/log.md`. Nothing
committed (the researcher commits).

- **Built clean** (`lake build --wfail`, each 40–55 s, peak ≤ 3.3 GB; no sorry, no native_decide; `#print axioms`:
  propext, Classical.choice, Quot.sound only, `scratch/epattern-lean/axioms.out`, `axioms2.out`):
  - `MaEPattern.lean`: Theorem E for any `ZMod (r p) × K` (`IsSDS.exists_epattern`: Y = a∘π + p^b E, E ≥ 0, a zero on
    every P-coset, p^b E ≤ 2c, (E1)); (F2) `MaEPattern.sum_cosetSum_defect` and (S2) `MaEPattern.cosetSum_pair` for
    0/1 patterns.
  - `MaEPatternCheck.lean`: the support check `supportsDead` (supports ∋ 0 by translation, size profiles, (S2) in
    pair form), `false_of_supportsDead`, `IsSDS.false_of_eOnly`, `EOnlyCert`, `EOnlyCert.not_hasSDS`.
  - `MaEPatternRows/Part01.lean` (generator `solver/epatternrows.py`): **N16674, N16721, N41357, N61286 have no SDS**
    (`SignedDifferenceSets.MaEPatternRows.N<id>.not_hasSDS`; 680, 680, 175, 4,060 supports; whole part 37 s).
  - `Tests/MaEPattern.lean`: profile and (S2) checks, near-misses (ZMod 2 × ZMod 2, ZMod 10 keep a support; the
    ZMod 17 kill needs both (S2) and the profile), controls (60,36,0) on ZMod 3 × ZMod 10 and (42,36,0) on
    ZMod 3 × ZMod 14 not killed, broken certificates refused (b = 0, wrong n', n' = 0, wrong K, wrong i).
  - `MaEPatternRoots.lean` (step 2's mathematics): `IsSDS.exists_epattern_root` ((R) p ζ = contraction to
    ZMod r × K, |ζ| ≤ c, p Σζ = s, p² C_ζ = λpc + n[g = 0], box).
  - All five modules added to the library root (root not rebuilt here).
- **Controls**: `epatternrows.py controls`: the 5 (exists row, quotient) pairs in the regime are not killed.
- **Left (step 2)**: the checker for roots + box + (M) + pattern search (plan in the log, "State of step 2");
  N341 first.

## C88 bundle

Item: WP2.12, Arasu–Ma 2001 for signed sets on non-cyclic groups (C88, with C76's and C72's non-cyclic parts). Notes,
proofs and scripts: `scratch/c88-full/notes.md`. Mathematics and a Lean plan only; nothing built, nothing committed.
Not yet reviewed by the refuter.

- **Classical statement (paper opened, EMIS copy):** Props 2.1–2.3, Lemma 3.2, Thms 3.1, 3.8, 3.11 are stated for an
  abelian `G = <α> × H`, `o(α) = p^s`, and any `A ∈ Z[G]` with `|χ(A)|² = n` on the characters faithful on `<α>`. The
  paper is about CW matrices (coefficients 0, ±1, λ = 0): `D ≥ 0` is used nowhere. Only the counting steps use λ = 0
  and the coefficients. C88 today: cyclic `Z_p × Z_w`, `n = p^e`, `n/p ≡ 3 (mod 4)`.
- **Signed form, proved on paper for every abelian `H`** (hypotheses: `p` odd, `p ∤ |H|`, `gcd(n, |H|) = 1`,
  `t ≡ 1 mod exp H` fixing the primes over `n`):
  - S1 (any `n`, any integer coefficients): `D^(t) = ± α^a δ D + P·Y`, by the group-ring argument over `Z[ζ_(p^s)][H]`.
  - Theorem A (`s = 1`, `t` primitive mod `p`, `n/p` not a square, every twist seen by a real character or by one of
    order 4 with `n/p` not a sum of two squares): a translate is `t`-fixed, `D' = X_0 + P·A_1`, `X_0 X_0^(−1) = n` on `H`.
    Kills: `n` not a square; `n > 4|H|` (C76's bound); the count `b + c + 4d = n`, `(p − 2)c + (p − 4)d + pe = λ`,
    in particular the new `(p − 4)(n − |H|) ≤ 3λ` for `p ≥ 5`; the `X_0` search.
  - Theorem B (`s ≥ 2`, `t ≡ 1 + p^(s−1)`; no twist condition): a translate is `t`-fixed (confinement), so
    `(p − 1) n ≤ (v/p²)(p² − 1)` (C72's bound).
- **Second proof, the Lean route:** the non-cyclic statements follow from the cyclic ones applied to the contractions
  onto cyclic quotients, glued by an inversion identity on indicator functions (`Z_2²`: 3 lines − socle = 2δ; `Z_2³`:
  7 planes − 3·socle = 4δ; `Z_3²`: 4 lines − socle = 3δ). So S1 over `Z[ζ_p][H]` is not needed in Lean.
- **Tests:** S1 on 259 cases of the 1,226 stored sets and on 6,787 cases of their contractions (448 with non-cyclic
  `H`): 0 failures; the fixed translate of A and B in 3,474 and 1,008 contraction cases (270 and 72 non-cyclic):
  0 failures; twists do occur where the twist condition fails (56 cases). All 70,543 rows scanned: no `exists` row
  killed. Limit: no stored SDS lies in a non-cyclic group under A or B, so that regime is tested on contractions only.
- **Cases (all `open` in `instances.csv` today):** killed N25493, N25503 (A; `121 > 4·28`), N54221 (A; `137 > 60`),
  N43541 (B; `450 > 352`), N54604 (B; `1176 > 432`); these are exactly the open rows the criteria kill. N60380 is
  cyclic and not a case of this tool: it dies by the existing `A1Row` statement (no `X_0` on `Z_42`, re-checked,
  0 solutions); what is open there is the kernel cost of that search.
- **C76's non-cyclic part and C72's non-cyclic V:** both follow (Theorem A with C76's count; Theorem B).
- **Lean plan:** `QuotientGlue.lean` (the glue and the common translate), `ArasuMaAbelian.lean` (C82 on contractions,
  a 2-torsion sign lemma for N54221, the counts on `G`), `ConfinementAbelian.lean` (the translate factored out of
  `mul_le_of_confined`), tests, 5 rows; certificates: the existing cyclic certificate plus the list of quotient maps
  and the decided indicator identity, no search. About 1,300 lines, 4–5 days, modules of the usual 2.7 GB.
- **Handback at ~17:37 (Agent 1b stops here; context).** 4ndrxxs: 276 of 498 modules built, 0 failed, 1 style lint
  (`lints.tsv`); about 1 module/min, because other agents' jobs leave 6–10 GB free (one job at a time, two watchdog
  kills retried alone): about 3.5–4 h left. Still running detached, chained:
  1. `scratch/night1/4n/build4n.py` (state `4n/out/state.json`, log `4n/out/build4n.log`; restart with the same
     command, it resumes from the state; their files' own `#print axioms` lines print in the per-module logs, e.g.
     `4n/out/SignedThroughThirty.log`, `4n/out/Result.log`).
  2. then `4n/aftercases.sh`: `lake env lean Cases4n.lean` in `F:\WIN_DATA\lean\4nb` → `4n/cases4n.out` (21 theorems
     `Cases4n.n<id>_not_sds`, each followed by its `#print axioms`).
  3. then `after4n.sh` → `heavy.sh` (N36257 8.3 GB, Part30 10, MFG Part10/09/03 11 GB; each when free ≥ peak + 4 GB;
     log `heavy.log`), then `afterheavy.sh`: axioms batch 2 over the heavy modules that built → `ax_batch2.out`.
- **Left for whoever picks this up:** read `cases4n.out` (all 21 must elaborate with only [propext, Classical.choice,
  Quot.sound]) and `SignedThroughThirty.log`'s axioms line; for each heavy module that built clean and passes batch 2,
  add its import to the root (`QuotSplitRows.Part30`, `TomographyQuotRows.N36257`, `MFGRows.Part10/09/03`) and run one
  root `lake build --wfail`; MFG modules need ≥ 15 GB free, which today's load rarely gives.
- **Step 2 (after the commit of step 1), state at hand-off** (details: `scratch/epattern-lean/log.md`):
  - Built clean (`--wfail`), not yet in the root (no row checked yet, axioms not printed):
    - `MaEPatternSearch.lean`: the check `fullDead` (root DFS `rootGo`, column search `searchGo` with prefix test
      `okP` and leaf `leafP`, box on the support's columns and C7 `boxM`).
    - `MaEPatternSound.lean`: `MaEPattern.false_of_fullDead`. Columns and a root with (F2), (S2), (E1) in column
      form, the root relations, box and C7 contradict a passing check; includes the translation of the support to 0.
    - `MaEPatternFull.lean`: `IsSDS.false_of_fullDead` (the bridge from an SDS on a j = 1, c < p^b quotient),
      `EPatternCert`, `EPatternCert.not_hasSDS`.
    - `MaEPatternChunks.lean`: the same check in pieces (root search; slices of supports), `EPatternCert.kills_of`.
  - Mirror (`solver/epatternrows.py full-check`, `scratch/epattern-lean/epfull.out`): N341 and 18 more cases in the
    scope are dead; N27293 and N27294 were not run (they need a root index).
  - Kernel: **N341 not yet settled.** The first whole-row attempt ran 369 s and was killed by the RAM watchdog. The
    box was then restricted to the support's columns (still sound). The split row `MaEPatternFullRows/Part01.lean`
    waits for 8.5 GB free RAM.
  - `Tests/MaEPatternFull.lean` is written but not built: the control (60, 36, 0) on ZMod 3 × ZMod 10, and N341's
    certificate refused with a root removed, a wrong s, and n' = 5.
  - Next: build N341's row; time the pieces; generate the other rows with `full-split` (one part each); build the
    tests; print the axioms; then add to the root.
  - Running at hand-off (18:31): N341's row build (queued until 9 GB free; `scratch/epattern-lean/row341.out`) and the
    Python controls (`scratch/epattern-lean/full_controls.out`).
- **Unverified (21:30):** skeleton checks (kernel checks replaced by a scratch axiom) found generator errors; fixed,
  N3042 and N3066 regenerated (the other 15 not yet). The fixed N3042 skeleton then ran 3 h 10 min at 5.8 GB without
  finishing (stopped by the coordinator; elaboration cost, cause not identified). No row has elaborated. First step of
  the next quiet night: find the elaboration cost, rerun the skeleton check on N3066 and N3042, then build
  (`experiments/E38/out/queue.tsv`).
- **Agent 1b, second pass (21:52).** The 4ndrxxs build ended at 21:51: 357 built, 6 failed, 135 blocked behind them.
  None of the 6 is a proof failure: 4 were killed by the RAM watchdog, alone, at < 4 GB free (SignedSevenProfiles,
  SignedSmallCoefficients, SignedNinePrime5, SignedSmallTwelve; 2.7–4.9 GB each, under other agents' load) and 2 logged
  style notices (SignedSelfVariance: unused-tactic linter; SignedUnsigned49: `if_neg` deprecated). Both notices
  added to the allowed style lints (recorded in `lints.tsv`), failures reset, build resumed with the same scheduler.
  The first Cases4n check ran on the incomplete build (exit 1, missing imports) and the heavy lane had just started
  waiting; both stopped and re-chained in `scratch/night1/chain2.sh`: build4n → Cases4n (`4n/cases4n.out`) → heavy
  lane → axioms batch 2 (`ax_batch2.out`).

## 4ndrxxs: the build and our 21 cases (result, 2026-12-01 23:59)

- **Their repository compiles in full.** `scratch/night1/4n/out/build4n.log`: 498 of 498 modules built, 0 failed, in
  their environment (Lean and Mathlib v4.36.0, `F:/WIN_DATA/lean/4nb`, commit c2dc261), one module per `lake build`,
  every warning failing a module except three style linters logged in `out/lints.tsv` (an unused `simp` argument, an
  unused tactic, a deprecated lemma name). The six failures of the first pass were four RAM kills by the build's own
  watchdog and two of these linter notices; none was a failed proof.
- **Our 21 cases follow from their theorem.** `scratch/night1/4n/Cases4n.lean` derives each of the 21 open rows of
  R121 finding 3 (N4034, N5629, N8415, N8416, N8421, N8422, N8481, N8482, N10739, N11615, N33330, N33331, N33405,
  N33406, N33705, N41317, N41435, N62969, N41355, N44082, N44088) from `norm_cofactor_through_thirty`, on our group
  for each case; `cases4n.out`: exit 0, 21 theorems, each `#print axioms` = [propext, Classical.choice, Quot.sound].
- **What this is and is not.** The statements use their definition (`Signed39.Contraction.IsSDS k l f` for
  `f : G → ℤ`), in their toolchain; nothing of it is in our library (v4.35.0), so by the trust rule these are not
  our Solutions. They are formal proofs by 4ndrxxs that we compiled and specialised to our rows. Still to do before
  the paper says so: read their `IsSDS` against ours (a refuter pass on the statement), and keep `Cases4n.lean`
  with the record.
- **Needs the user (WP4.8):** confirm that the 21 enter the census as "formal proof elsewhere, compiled here",
  credited to 4ndrxxs.

