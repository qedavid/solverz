# H97 refuter notes (W2 Wilbrink at p = 2, PZ planar zeros), 2026-11-19

## Status
- Started. Read report.md, handoff.md, H97.tsv, C8, C9, MultiplierWitt.lean (C9 Lean form: t coprime to v, for each prime p | n some f with t x = p^f x on G).

## Findings so far
- Hand check of the 9 rows' parameters (n, s^2 = n + lambda v, M condition): see below once scripted.
- W2 derivation re-done by hand: lambda parity never enters (chi(G) = 0 for chi != 1 kills the lambda G term both mod 2 and in GR(4,m)); signs never enter (D = S mod 2). D' = D + cG not needed.
- (4) rows: `h97_rows.py` (own parser of the worktree instances.csv, own W2/PZ test with explicit power witnesses): all 9 rows
  match H97.tsv keys; s^2 = n + lam v square for all; W2 holds for the 6, PZ for the 3; table-wide: 15 open rows meet W2 hyps,
  14 killed (6 still-open + N3472 N3474 N3476 N5332 N31866 N31878 N32094 N51667, decided elsewhere); 9 exists rows meet W2
  hyps, none killed; exists N982 (73,64,0) is PZ-planar but not killed (n_Z = 8). Agrees with O2's counts (3121/3175 none).
- (3) known sets: `h97_known.py`: 524 objects; 3 meet W2 hyps (O1, O75, O76): C9 translate fixed by 2 (signed) and
  S + S^-1 = 1 + G on all 3; necessity controls: O500 (343,99,1) C7xC49, O501 (343,100,2), O502 (343,115,17) C7^3 have
  n = 98 = 2 mod 4, k off-range, gcd(v,n) = 7 -> the gcd test is needed and refuses them; O73, O86 fail 2 in M.
- brute force `h97_brute.py` running (brute.out).
- brute force `h97_brute.py` (brute.out, done, exit 0): exhaustive (supports through 0, s >= 0 by negation, m = (k-s)/2
  minus signs): W2-killed cases (19,7,1), (19,16,10) Z19; (25,9,3) Z25, Z5^2; (25,25,11) Z5^2 (+Z25 off-hyp);
  (27,23,13) Z27, Z3xZ9, Z3^3; (29,8,2), (29,29,7) Z29; (43,7,1) Z43; (9,9,-1) Z9, Z3^2; (17,17,-1) Z17: 0 sets each.
  Allowed: (7,3,1) 6, (7,4,2) 8, (23,11,5) 22, (23,12,6) 24 sets: all have C9 translate fixed by 2 (signed) and
  S + S^-1 = 1 + G. PZ controls (lambda even, d(d-1) = v-1): (7,4,0) 8, (7,4,2) 8, (13,9,0) 72, (13,9,6) 36, (21,16,12) 32
  sets: every zero set planar. Necessity: (21,5,1) 10 sets, (15,7,3) 14 exist with n = 0 mod 4, k off range.
- rank step `h97_rank.py`: F2-rank of group matrix of E = D + eps G is (v+1)/2 on all 8 known sets with v odd,
  n = 2 mod 4 (O1, O73, O75, O76, O86 as O2, plus O500, O501, O502 on order 343 with gcd(v,n) = 7, k = 99/100/115 off
  range): rank step needs neither the multiplier nor gcd; idempotency (2 in M) is what forces k.
- D' = D + cG: (D + cG)(D + cG)^(-1) = n + (lam + 2cs + c^2 v)G, chi(D + cG) = chi(D) for chi != 1, so it holds for any
  integer c; it is needed only in the rank proof (s even <=> lam = 2 mod 4: rows N31877 N32009 N32093), and in DSS99's
  F_p transfer (p not dividing lam); the GR(4,m)/Witt proof of report.md needs neither.
- Literature: Gordon 2212.10630 (pdftotext, lit/gordon2212.txt): no Wilbrink, no mod-4 rule, no planar zero set.
  He-Wu 2608.22936 abstract: four obstructions, none of these. Arasu 1987 JCTA 44 156-158 abstract (corescholar): lambda odd,
  n = 2 mod 4, multiplier theorems => Hadamard (k = 2 lambda + 1, v = 2k + 1). Wilbrink 1985 JCTA 38 94-95: not opened
  (403). Christian-Shader EJC 11 (2004) N1 p.1: odd-order W(n,w): n >= w + sqrt(w) + 1, equality only if a projective
  plane of order sqrt(w) exists (lambda = 0 case of PZ).
- `h97_necessity.py`: broken rules refuse correctly: drop v2(n) = 1 -> 12 exists rows wrongly killed (N157, N352, N388,
  N479, N982, N1549, N1640, N11718, ...); drop 2 in M -> N116 (31,19,9), N913 (71,51,1); drop gcd -> sets O500-O502
  (rows N31752, N31758, N31766, Lean SetRows) wrongly killed. The rule as coded kills none of them.
- `h97_orbit.py` (orbit.out, done): exhaustive C9-orbit search on C7^2 and C49 (M = <2> mod 7 / <2> mod 49):
  (49,36,6), (49,36,18), (49,48,2), (49,48,26), (49,49,19), (49,49,-1) on C7^2 (400400, 21840, 8008, 120, 560, 12870
  candidates) and C49: 0 sets, as W2 predicts. Allowed (49,25,3), (49,25,7): 0 sets too (no identity test possible).
- W2 also kills 8 more table-open rows decided only by exploration searches: N3472 N3474 N3476 N5332 N31866 N31878
  N32094 N51667 (status `open` in the worktree CSV). Open row N5323 (151,75,1) meets W2 with k = (v-1)/2: its support
  must be skew (exactly one of g, -g).

## Final (all checks done, nothing running)
Verdict SURVIVES on (1)-(5); (6) literature: Wilbrink 1985 not opened (403), Arasu 1987 abstract only; SDS forms not
found in print. Full report = the final reply.
