# P2 completeness: merged work list (2026-11-30)

Sources: completeness-a.md (claims, ideas, experiments, Solutions, state) and completeness-b.md (reviews, drafts, scratch, P1).
Finding: nothing from the research is absent from P2 altogether; the gaps are below, grouped into work packages.

## WP1 Write into the paper (finished work, not or not fully stated) — about 1.5 days of writing
- Statements counted but not printed: C42 mod-4 tomography on Z2^2 x K (67 cases, own Proposition); C52 Baumert's spectral decision (11 cases, App. C + Lean names in App. A); C103 contraction then lift (9 cases, App. C); C45 Z2-twist (N1575, N1593; family undecided); C7's integer count test (N27692, at prop:marked); C86 in prop:ruleT; C63's reach row.
- Results never stated: the infinite family behind O35/O36 (3t^2+3t+1, 3t^2+1, 3t(t-1)), q = 3t+1 a prime power (Gordon's Singer projection; credit to check); the v = 343 twins of O65/O66 among rem:c7c49's cases; C11/I7's 49 cases from a PDS with lambda - mu = 2; E6's sets beyond the table (decide in or out); P1's existence frontier (p-groups with n a power of p, ~350 cases) in 9.4.
- Negative results, one clause each: plain contraction kills 0 of 3,428; tomography on Z_{p^a} x Z_p 0 of 609; descent at p = 2 needs 8 | d; mod-q split limits; sharpness p^j = 2c; what doubling does not reach (I21).
- Accuracy: rem:fold and §2.4 still say "not in Lean"/"on paper" (Lean has them; also check rem:sc2); §11 problem 2 ignores Gordon 2020 (t <= 15 at lambda = 2) and LMS Thm 1.3's second p = 2 family (R94 F7); §6 opening overstates the multiplier failure (McFarland's M-function form plausibly survives, R109 F5); §9.5 must say the first program scanned only part of some tables (R112 F10); cite Christian-Shader 2004 for the lambda = 0 case of support parity (R66); App. B's (27,14,5) credit (Masselot first); N51446 and N53236 search labels (R89 exhaustive); small fixes listed in completeness-b item 10.
- §10 material (at C9): the check that caught halfrows.py's leaf count; A10a size statistics; A10b (case statements vs database keys).

## WP2 Settle more cases (unfinished leads) — ranked by cases per effort
1. Johnson's 232 sets in Lean (D3): 2-4 h. Overnight.
2. 52 open cases with a Lean file outside the library, plus 3 verified rule certificates: builds, 1-3 days.
3. Klein3Rows Parts 12-14: 11 cases, ~16 GB free RAM or split per bucket, ~1 day.
4. C55's long list: 13 cases with ready certificates + QuotSplitRows.Part30 (7): kernel time, 1-2 days.
5. Z_p^2 cases by line tomography: 10 cases, certified line lists missing, ~2 days.
6. Theorem A orbit tests on its 15 open rows: 2-4 h; then the remark (R120 §7 draft, 30 min); our Lean lemma 1-2 days.
7. C63's E-pattern theorem (N341 + 5): 1-2 days. Turyn lemma for ramified primes (N10153, N33149): ~1 day.
8. C112 in Lean (7 cases): 3-6 days.
9. Single-row and small leads (C34, C57, C58, C50, C54, C78, C41, rule R odd exponents, 258 one-minus-sign cases, N24175, doubling targets, 49 PDS targets): ~1 day or more each.
10. C62's 249 rows: weeks; out of scope for P2.

## WP3 Records cleanup (before the baseline)
Verify C105-C107, C110; C104-C107 "not in root"; objects index pending Lean (O13, O34-O37, O39); idea statuses; journal after 2026-11-25; README (16,101; Z1-Z33); understanding.md (5,566; 70); state.md Needs the user; Z47/Z39 row counts; record DS(4606) and the twins' MILP as Experiments; record N74's check (108 sets, Gordon's Yes stands); frame.md's stale Hagita-Schmidt note.

## WP4 Decisions for the user
Gordon's failing stored sets (decision 3) and what to send him; Johnson v1.0 download (24 first-public rows); DS(4606) re-check against the live repository (download); how strongly §1/§6 say Hall's theorems fail given Johnson's beta form; slice lemma "ours" vs "found independently"; RDS(469,...) sentence; finding F15's home; 4ndrxxs (Lean bump or re-proof); E6's sets; C45's family; 1,290 untracked Lean files before the archive; release (Zenodo, co-author, cover email).

## WP5 Plan steps
C9 §10, C10 appendices (App. A lacks res:onezero), C11 introduction and abstract (AI statement, date); credit checks (FLSS theorem number, C106, Leung-Schmidt Result 2.5, He-Wu Thm 3.2, thm:rigid wording, the fold's credit, unread Davis-Jedwab/Dillon/ALMNR/Ebert, unverified bibs, rule B folklore).
