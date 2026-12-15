# C12 literature pass: is NL_{2^m}(2^(m−1)+1) in C2^(2m) known for all m? (2026-11-27)

Target: claim C12 (`claims/C12.md`). Earlier pass: `reviews/R9.md` (F5, F6, F10, F14).
This report: `scratch/refuter/nl-family/C12-2026-11-27-1646.md` (the older `report.md` in this
folder is R9's source and is left untouched). Script: `scratch/refuter/nl-family/params.py`.

## Statement, restated

For every m ≥ 3, the elementary abelian group G = C2^(2m) contains a set P, 0 ∉ P, P = −P
(automatic in C2^(2m)), such that every g ≠ 0 has exactly λ representations g = x − y (x, y ∈ P)
if g ∈ P and μ if g ∉ P, with (v, k, λ, μ) = NL_n(r), n = 2^m, r = n/2 + 1.
Equivalent forms (all standard, elementary abelian case):
- complement G − 0 − P is NL_n(n − 1 − r) = NL_n(n/2 − 2);
- the 2m-dimensional binary projective code with P (as columns, up to the scalar ±1 which is
  trivial over GF(2)) has exactly two nonzero weights; P is a projective two-intersection set in
  PG(2m − 1, 2) whose nontrivial character values are r and r − n;
- an affine strongly regular Cayley graph Cay(C2^(2m), P).
Unambiguous; the only reading is "exists for every m ≥ 3".

### F1. Parameters (checked by `params.py`, exact integer arithmetic)

NL_n(r) = (n², r(n+1), −n + r² + 3r, r² + r) (Latin square type L_n(r) with n, r replaced by
−n, −r). It satisfies k(k − λ − 1) = (v − k − 1)μ, λ − μ = 2r − n, so r = n/2 + 1 gives
λ − μ = 2 exactly. Nontrivial character values r and r − n, i.e. n/2 + 1 and 1 − n/2.
General m (n = 2^m): v = n², k = (n/2 + 1)(n + 1), λ = n²/4 + 3n/2 + 4, μ = (n/2 + 1)(n/2 + 2)
= n²/4 + 3n/2 + 2.
Complement NL_n(n/2 − 2): k' = (n/2 − 2)(n + 1), λ' = n²/4 − 3n/2 − 2, μ' = n²/4 − 3n/2 + 2.
Binary two-weight code of P: [k, 2m] with weights n(n+2)/4 and n(n+4)/4; of the complement:
[k', 2m] with weights n(n−4)/4 and n(n−2)/4.

| m | n | NL_n(n/2+1) = (v,k,λ,μ) | complement NL_n(n/2−2) | code of complement | SDS (v, k+1, μ) |
|---|---|---|---|---|---|
| 3 | 8 | (64, 45, 32, 30) | (64, 18, 2, 6) | [18,6], w 8, 12 | (64, 46, 30) |
| 4 | 16 | (256, 153, 92, 90) | (256, 102, 38, 42) | [102,8], w 48, 56 | (256, 154, 90) |
| 5 | 32 | (1024, 561, 308, 306) | (1024, 462, 206, 210) | [462,10], w 224, 240 | (1024, 562, 306) |
| 6 | 64 | (4096, 2145, 1124, 1122) | (4096, 1950, 926, 930) | [1950,12], w 960, 992 | (4096, 2146, 1122) |
| 7 | 128 | (16384, 8385, 4292, 4290) | (16384, 7998, 3902, 3906) | [7998,14], w 3968, 4032 | (16384, 8386, 4290) |

λ − μ = 2 in every row (and −4 for the complement). The SDS triple matches the claim's
(n², (n+1)(n/2+1) + 1, (n/2+1)(n/2+2)). If the complement is GF(4)*-stable for some GF(4)-structure
on C2^(2m), it is a projective [k'/3, m] two-weight code over GF(4) with weights half the binary
ones (e.g. m = 5: [154, 5] with weights 112, 120, Dissett's code in Brouwer's table, R9 F5).

### F2. Known members m = 3, 4, 5 trace to published constructions; none of them is a family in m

- m = 3, NL_8(2) = (64,18,2,6) (complement of the wanted NL_8(5)): Calderbank–Kantor 1986
  Example TF1 (hyperoval of PG(2,4), field-reduced to GF(2)^6) and TF2 (Denniston maximal arcs);
  also Polhill, EJC 15 (2008) R125, Thm 5.1 / Cor 5.1 with q = 2 (r = q(q − 1) = 2, n = q³; the
  paper itself says q = 2 gives the known (64,18,2,6)). Maximal arcs of degree d in PG(2, q),
  q = 2^(2s), give NL type only when d = √q, and then r = q − √q, n = q^(3/2) (own check of the
  character values −|K| and q − d); r = n/2 − 2 forces s = 1. So the arc family has m = 3 only.
- m = 4, NL_16(9) = (256,153,92,90): Calderbank–Kantor Thm 9.1 / Cor 9.2 (union of |A| of the
  (q + 1)-st cyclotomic classes of GF(q^(2l)); NL type when l is even, r = |A|(q^l − 1)/(q + 1)) with
  q = 4, l = 2, |A| = 3; restated by Polhill EJC 2008 Thm 2.1 and credited there to Ma's survey
  Cor 10.4 and Baumert–Mills–Ward uniform cyclotomy. The project's O32 (three order-5 classes of
  GF(256)) is exactly this set (5 = q + 1 classes). So m = 4 is classical, not new. Equivalently
  3 disjoint elliptic quadrics (ovoids) of PG(3,4) from the cyclic ovoid partition.
- m = 5, NL_32(14) = (1024,462,206,210): only source is Brouwer's table row "Dissett: projective
  4-ary [154,5] code with weights 112, 120" (re-opened today, aeb.win.tue.nl/graphs/srg/
  srgtab1001-1050.html; reference list srgtabrefs.html: L. A. Dissett, "Combinatorial and
  computational aspects of finite geometries", PhD thesis, Toronto, 2000). The same row family
  shows Dissett 4-ary [11r, 5] codes for NL_32(r), r = 7, 9, 10, 11, 12, 13, 14 (all r from 7 to
  14 except 8): this looks like one computer search in PG(4,4), not a construction in m.
  Thesis not found online (one web search, no hit).

### F3. The m = 6 member is NOT new: Kohnert (2007) lists the [1950, 12] binary two-weight code

Kohnert, "Constructing two-weight codes with prescribed groups of automorphisms", Discrete Appl.
Math. 155 (2007) 1451–1457, doi:10.1016/j.dam.2007.03.006. Opened: the author's "updated version
August 2007" PDF (www.mathe2.uni-bayreuth.de/axel/twoweight07.pdf). Table 5 "Binary codes of
dimension 12", row
  `1950 12 2 960(2145) 992(1950) 4096 1950 926 930 new`
i.e. a projective binary [1950, 12] code with weights 960 (2145 words) and 992 (1950 words), SRG
(4096, 1950, 926, 930) = NL_64(30), marked "new" (code and graph both new in 2007). Its complement
in C2^12 − 0 is NL_64(33) = (4096, 2145, 1124, 1122), the m = 6 family member. Method: Kramer–Mesner
with a prescribed subgroup of GL(12, 2) (the PDF does not say which group for this row).
Consequences:
- `claims/C12.md` ("m = 6 (30 norm classes of GF(2^12), O33, new)") and `reviews/R9.md` F8/F10
  ("m = 6 our F8 (no source found)") must be corrected: the parameter set NL_64(30) in C2^12 was
  constructed by Kohnert 2007. Whether O33 is equivalent to Kohnert's set is unknown (his set is
  not printed). O33's own description (union of 30 norm classes x ↦ x^65 of GF(2^12), indices T)
  appears in no source I opened.
- Same table, same paper: Table 1 dim 8 row `102 8 2 48(153) 56(102) 256 102 38 42 known` (m = 4)
  and Table 3 dim 10 row `462 10 2 224(561) 240(462) 1024 462 206 210 [13]`, [13] = Dissett's
  thesis (m = 5). So Kohnert's tables carry the family for m = 4, 5, 6. Binary tables stop at
  dimension 12 (Table 4, dim 11, "no new codes"); nothing for dimension 14 (m = 7).
- Caveat: I read the author's updated version; that the 1950 row is in the printed DAM version is
  not checked (the update note in the PDF concerns dimension 9 only). The user may fetch the DAM
  version (doi above) to confirm.

### F4. Every general family I could open misses r = n/2 + 1 (equivalently n/2 − 2) beyond m ≤ 4

Checked against r = n/2 + 1 or its complement r = n/2 − 2, n = 2^m:
- Quadrics (CK RT2/RT3, Davis–Xiang arXiv:math/0409401 Thm 1.5): r = n/2 − 1, n/2. Miss.
- Brouwer's subfield differences of quadrics (Davis–Xiang Thm 1.6, Remark 1.7: |Δ0 \ Δ| =
  (n + 1)(n/2 − n/q)) and every union of classes of the amorphic chain of Davis–Xiang Thm 4.1:
  exhaustive over all subfield chains for m = 3..12 (`brouwer_chain.py`): no union has
  r = n/2 + 1 or n/2 − 2. (Divisibility: all classes but the first have r divisible by n/q1 ≥ 2.)
  Hamilton 2002 ("differences of nested blown-up quadrics", per its database abstract) is, by
  its title and abstract, this mechanism; not opened, so not certified.
- Calderbank–Kantor Thm 9.1/Cor 9.2 cyclotomy (r = u(n − 1)/(q + 1)) and semiprimitive uniform
  cyclotomy in general (r = u(n − 1)/N): only m = 4 (q = 4) — agrees with R9 F6.
- Calderbank–Kantor survey, all tabulated families (SU, TF, CY, RT, FE; Kantor's PDF opened): the
  only char-2 NL hits are TF1 (m = 3) and CY with q = 4, l = 2 (m = 4). FE3 (Hill's 78-cap of
  PG(5,4), v = 4096) has k = 234, not NL type.
- Polhill EJC 15 (2008) R125, §5 (opened): r = q(q − 1) at n = q³ and r = q(q − 1)(q² + 1) at
  n = q^5; for q = 2: NL_8(2) (m = 3 member) and NL_32(10) (not 14 or 17). His §3/§4 are in
  non-elementary groups with r = a(n − 1)/(p + 1). Miss beyond m = 3.
- Polhill DCC 46 (2008) 365–377 (abstract only, via search): product theorems in
  (Z2)^(4s0) × (Z4)^(2s1) × …, 4-class amorphic schemes; the r-values are not in the abstract.
  Not certified.
- Cossidente–Pavese JCTA 127 (2014) 303–313 (abstract only, iris.poliba.it record via search):
  (q + 1)-ovoids of W(5, q), q even, give NL_{q³}(q² − 1): q = 2 is the quadric r = 3, q = 4 gives
  NL_64(15). Miss. "Sporadic intriguing sets" unspecified. O33 is not stable under the subfield
  GF(4)* of GF(2^12) (own check: g^1365 shifts the class index by 42 mod 63; 11 ∈ T, 53 ∉ T) nor
  under GF(8)* (shift 18; 0 ∈ T, 18 ∉ T), so it is not the field reduction of a GF(4)- or GF(8)-set
  in that field structure (another GF(4)-structure on C2^12 is not excluded).
- Momihara–Xiang lifting (arXiv:1212.5752 Thm 3.1, Cor 3.2/3.3; library L32 text) and
  Momihara–Xiang 2018 partitions of subdifference sets (arXiv:1706.05460, opened): in char 2 only
  r = (n − 1)/N (semiprimitive) and r = n/q^d − 1 (subfield); the halving/partition results need
  q odd. Their quadratic-form lift (MWX survey Thm 4.14) maps a starter NL_q(|J|) on F_{q²} to
  r = |J| q^(m'−1) in F_q^(2m'): applied to O33 (q = 64, |J| = 30) it gives NL_4096(1920), not 2046.
- Momihara arXiv:2005.03183 (building blocks) and arXiv:2110.10959 (three-valued Gauss periods):
  q odd only. Cameron–Liebler line classes (Feng–Momihara–Rodgers–Xiang–Zou arXiv:2006.14206,
  Result 2.2): Latin square type, not NL.

### F5. No general construction, no nonexistence result, and no source stating the question

- m ≥ 7: no source found. Kohnert's binary tables stop at dimension 12; Brouwer's SRG table stops
  at v = 1300 (so v = 4096, 16384 are outside it); Eric Chen's online two-weight code database
  (moodle.tec.hkr.se/~chen/research/2-weight-codes/) answered with a server error (2026-11-27).
  Web searches for the parameter sets (4096,1950,926,930) and (16384,7998,…) found nothing beyond
  Kohnert.
- Nonexistence: none found. The parameters are feasible (integral eigenvalues n/2 + 1, 1 − n/2;
  the SRG identity holds, `params.py`); the necessary conditions I saw for NL type (Wang,
  arXiv:1905.03730) concern groups of non-prime-power order only.
- Statement as an open problem: not found. Polhill's EJC 2008 open problems (§6) and the
  Momihara–Wang–Xiang survey (library L28) ask for new NL constructions in general, not for
  r = n/2 + 1. The only place the family is singled out is the project itself (He–Wu's
  λ − μ = 2 step, R9 F1).
- So for every m ≥ 3 the existence of NL_{2^m}(2^(m−1)+1) in C2^(2m) is known only for
  m = 3, 4, 5, 6, each from a different mechanism (hyperoval/arc; (q+1)-st cyclotomy with q = 4;
  Dissett's computer search in PG(4,4); Kohnert's computer search with a prescribed group, and
  the project's norm-class union O33). No single construction covers two of them.

## Literature (opened 2026-11-27 unless noted)

- Calderbank, Kantor, The geometry of two-weight codes, Bull. LMS 18 (1986) 97–122,
  doi:10.1112/blms/18.2.97 — full text (darkwing.uoregon.edu/~kantor/PAPERS/2-WeightCodes.pdf).
- Kohnert, Constructing two-weight codes with prescribed groups of automorphisms, DAM 155 (2007)
  1451–1457, doi:10.1016/j.dam.2007.03.006 — author's updated version Aug. 2007
  (www.mathe2.uni-bayreuth.de/axel/twoweight07.pdf). Key source (F3).
- Polhill, Generalizations of partial difference sets from cyclotomy to nonelementary abelian
  p-groups, EJC 15 (2008) R125 — full text.
- Davis, Xiang, Amorphic association schemes with negative Latin square type graphs,
  arXiv:math/0409401 — full text (Thms 1.5, 1.6, 4.1).
- Momihara, Xiang, SRCGs from partitions of subdifference sets of the Singer difference sets,
  arXiv:1706.05460 — full text; Momihara, Xiang, Lifting constructions, arXiv:1212.5752 —
  library text L32; Momihara–Wang–Xiang survey arXiv:1809.03007 — library text L28.
- Feng, Momihara, Rodgers, Xiang, Zou, arXiv:2006.14206 — §2 read (L type).
- Abstracts only: Momihara arXiv:2005.03183, arXiv:2110.10959 (q odd); Wang arXiv:1905.03730.
- Brouwer's SRG table v = 1024 page and its reference list (aeb.win.tue.nl/graphs/srg/).
- Searched, nothing found: Dissett's thesis online; any source for m ≥ 7; any source stating
  the family; (4096,1950,926,930) outside Kohnert.

Not opened, matter, with DOI (for the user to fetch):
- Hamilton, Strongly regular graphs from differences of quadrics, Discrete Math. 256 (2002)
  465–469, doi:10.1016/S0012-365X(02)00390-4 (Elsevier open archive; 403 to scripts). Would
  confirm it is Brouwer's subfield mechanism (F4).
- Polhill, New negative Latin square type PDS in nonelementary abelian 2-groups and 3-groups,
  DCC 46 (2008) 365–377, doi:10.1007/s10623-007-9165-3 (non-elementary groups; r-values).
- Cossidente, Pavese, Intriguing sets of W(5,q), q even, JCTA 127 (2014) 303–313,
  doi:10.1016/j.jcta.2014.07.006 (its "sporadic intriguing sets" for q = 4 could include
  NL_64(30) or (33)).
- Bamberg, Kelly, Law, Penttila, Tight sets and m-ovoids of finite polar spaces, JCTA 114 (2007)
  1293–1314, doi:10.1016/j.jcta.2007.01.009.
- Dissett, Combinatorial and computational aspects of finite geometries, PhD thesis, Toronto
  2000 (no DOI; the m = 5 set and possibly its construction).
- Leung, Momihara, Xiang, Partial difference sets from unions of cyclotomic classes, FFA 108
  (2025), doi:10.1016/j.ffa.2025.102661 (closed; most likely place for a norm-class union like
  O33; no abstract available).
- Ma, A survey of partial difference sets, DCC 4 (1994), doi:10.1007/BF01388454.

## Do the project's sets match known constructions?

- m = 4, O32 (three order-5 classes of GF(256)): exactly Calderbank–Kantor Thm 9.1/Cor 9.2 with
  q = 4, l = 2, |A| = 3 (classes of (q+1)-th powers). Classical.
- m = 4, the second set of R9 F14 (norm classes N = 15, T = {0,1,2,3,4,6,8,9,12}): not a union of
  order-5 classes (T contains 0 but not 5, 10), so not the CK set; no source found for this
  description (Kohnert lists only the parameters, "known").
- m = 6, O33: parameters published by Kohnert 2007 (F3); the norm-class description and whether
  it is equivalent to Kohnert's set: no source found. Not a Momihara–Xiang lift (R9 F10, F4 here).

## Verdict

UNCLEAR (the statement is OPEN in the literature I could reach). Known: m = 3 (CK TF1, Polhill
EJC 2008 Cor 5.1), m = 4 (CK Thm 9.1), m = 5 (Dissett 2000, via Brouwer's and Kohnert's tables),
m = 6 (Kohnert 2007, computer; independently O33). Not known: any m ≥ 7, any construction for
infinitely many m, any nonexistence result; the question is not stated anywhere I found. Settled
by a construction for all m (or all m in a residue class) or by a nonexistence proof for one m.
Correction needed regardless: C12's "m = 6 … new" and R9 F8/F10 "no source found" are wrong;
cite Kohnert 2007 (and say equivalence with O33 is unknown).
