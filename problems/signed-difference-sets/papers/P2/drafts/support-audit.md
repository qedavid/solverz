# P2 support audit (2026-12-01)

Read-only audit: is every mathematical claim in P2 backed? Text read as of 2026-12-01 (working tree; build/main.pdf of
2026-11-30 22:56 for numbers and pages, so pages may drift). Written section by section.

Classes: **L** Lean (name exists in `lean/` and is in the import closure of `lean/SignedDifferenceSets.lean`), **C** cited,
**P** proved on paper by us, **X** computed, **S** standard, **U** unsupported.

## Lean names: mechanical check

All `\lean{...}` names in `sections/*.tex` (352 names, 362 occurrences) were resolved against a parsed index of every
declaration in `lean/` (124,566 declarations, 4,772 files) and the transitive import closure of the root (2,948 modules).
Every real name resolves to a declaration in an imported module; the 10 non-resolving tokens are not names (`true`,
`decide +kernel`, `propext`, `sorry`, the namespace prefixes `SignedDifferenceSets`, `General.`, `Multipliers.CW91`).
Three short names are ambiguous out of context (`isSDS`, `not_isMultiplier_two`, `not_exists_neg_two` in `ex:fmt`); the
text qualifies them by namespace `Multipliers.CW91`, where they exist. Scripts: `scratch/support-audit/leanindex.py`,
`resolve.py`. So for class L below, "exists, imported" is not repeated; only exceptions are flagged.

## Settled cases: mechanical check

`data/cases.tsv` (70,543 rows): every row with status `none` or `exists` that has a `lean` entry (18,622 + 502 = 19,124
theorem names) resolves to a declaration in an imported module; none missing, none outside the root. The 3,330 open rows
and the 47,941 + 148 rows settled by others carry no Lean name, as expected.

## Citations: how "read" was judged

`scratch/support-audit/cites.py` lists, for every `\cite[locator]{key}`, the record lines (reviews/, claims/, P2 drafts
and logs) that name the first author and the locator. A C item is marked **read** when a review or credit log reports
opening the source at that place (named below), **secondary** when the record reads it only through another paper, and
**no record** when nothing was found. Common surnames (Arasu, Gordon, He, Ma) make the automatic hit counts loose; the
verdicts below for those were checked by hand where it mattered.

## Abstract and §1 Introduction (abstract.tex, introduction.tex)

The introduction is the pre-reframe text (C11 not yet done): it still says the known results are stated "in
Section 2" and that "Section 10 describes the searches". Stale structure, not a support problem; listed once here.

| Location | Claim | Class | Support | Issue |
|---|---|---|---|---|
| abstract l.1-6 | of 22,459 open after He-Wu, we settle 19,086: 18,605 none, 481 exist; every case checked by Lean | L | per-case theorems in `data/cases.tsv` (all 19,124 names resolve, imported) | none (macros) |
| intro l.15-16 | Gordon introduced SDS as common generalization of DS and CW | C | gordon; read (R100 and earlier) | - |
| intro l.18-20 | 67,823 of 70,543 open in v1.2; He-Wu settled 45,364 with four obstructions and three constructions | C + X | he-wu (R14, R20 read the preprint and re-ran its four obstructions); counts from `numbers.py` | frame: He-Wu count differs by 3 (I6); "three constructions" recorded only in R14 (via the README) |
| thm:main (1.1) | 19,086 settled, each by a Lean theorem | L (collective) | per-case theorems | numbered statement with no row in App. A; App. A should point to `instances.csv` / `data/cases.tsv` for it |
| intro l.28-30 | 17 open cases already settled by published constructions; Lean checks of the sets | C + L | §9.3 tab:corrections (see §9) | - |
| intro l.30-32 | no CW(195,100); listed open by AGZ | L + C | thm:cw195 `cw195_100_not_hasSDS`; AGZ Table 10 read (R37) | - |
| intro l.36-43 | established tools extended, "immediate"; reduction to an integer-vector search with a Lean-checked certificate | P (overview) | §2.4, §10 | "We state these with their sources in Section 2" is stale (they are in §4-§7) |
| intro l.48-50 | bullet: p^min(t, ceil(e/2)) divides s | L | thm:sylow | see §4 (wording vs thm:sylow) |
| intro l.51-52 | bullet: pm, p not dividing m, p exactly divides n, m >= 3, m+2 <= p: no SDS; points to thm:slice | L | this is cor:ruleP (`Slice.not_hasSDS_of_large_prime`) | pointer should be cor:ruleP, not thm:slice |
| intro l.53-55 | bullet: cube rule | L | thm:cube | - |
| intro l.62 | "Each nonexistence criterion is proved once in Lean for every finite abelian group" | L (overstated) | true for the general criteria; App. B has per-group or per-case ones (thm:z3z3, prop:exp27, ex:n464, thm:twotorsion, thm:cw195) | say "each general criterion" |
| intro l.64-65 | only the three standard axioms | X/L | `data/method/axioms/` (AxAll.out, scan.out) | fresh check D2 pending |
| intro l.66 | the appendix maps every statement to its Lean name | L (overstated) | App. A | no App. A row for: thm:main, ex:parity, ex:complement, ex:halving, ex:sylow, ex:cube, ex:ruleP, ex:ruleR, ex:inertia, ex:tomosq, res:onezero, rem:parity (Lean-backed) and the remarks now in Lean |

## §2 Preliminaries (preliminaries.tex)

| Location | Claim | Class | Support | Issue |
|---|---|---|---|---|
| §2.1 | characters, Fourier inversion, abs(chi(D))^2 = n equivalence | S | Pott 1995 §1.1; BJL ch. VI | - |
| §2.1 l.35-37 | decomposition group, self-conjugacy | S (definition) | - | frame: check against the Lean definitions (open point) |
| lem:square (Res. 2.1) | s^2 = k + lambda(v-1) | L + C | `IsSDS.sum_sq`; gordon Lemma 1.1 read (R100) | - |
| lem:translate (Res. 2.2) | translates and -D | L + C | `IsSDS.translate`, `IsSDS.neg`; gordon §1, he-wu Thm 4.4 (R100) | - |
| lem:contraction (Res. 2.3) | contraction facts | L + C | App. A names; he-wu Lemma 4.1, gordon Lemma 5.2 read (R100) | cf. BJL Lemma VI.5.4: **not opened** (R100: "BJL not opened"; known via Gordon) |
| fig:contraction | the contraction of an SDS in Z6 | S | figure data | not checked here |
| §2.3 l.71-80 | DS = SDS without -1; G-invariant WM = SDS with lambda = 0; k = s^2 | S + C | gordon §1 | - |
| rem:fold (2.4) | fold of a DS over Z2 is an SDS (v/2, n, 0); "proved on paper ... This is not in Lean" | **L (mismatch)** | `HasDS.hasSDS_fold` (Fold.lean, 66ea309e, imported) | says "not in Lean" though Lean has it (WP1.14 decided; not applied). Credit of the fold still open (frame) |
| thm:pds (Res. 2.5) | PDS with lambda_P - mu_P = 2: P - [0] is an SDS | L + C | `IsPDS.isSDS_minusZero`, `IsPDS.hasSDS`; he-wu proof of Thm 5.3 (R100 Z14, R102) | - |
| rem:pds (2.6) | lambda_P - mu_P = -1: P - (G-P-[0]) is an SDS; "not in Lean" | C | hrs Thm 4 (R102 opened Hollon-Rangaswamy-Setlur 2019); hcg Lemma 3.1 (R100 opened He-Chen-Ge) | label right; no Lean declaration found |
| §2.4 l.111-121 | what a classical proof uses | S/P | stated as a guide, not a theorem | - |
| tab:carryover | DS vs SDS facts | S + P | rows follow from lem:square, lem:contraction, eq:complement | frame: hard to read (open point) |
| §2.4 l.141-148 | the listed Results hold "word for word" for SDS | L (each) | each has Lean in App. A | rem:leungschmidt has no Lean: for it the claim is P |
| §2.4 l.151-152 | congruent coset sums equal once m > 2c | S | elementary | - |
| §2.4 l.156-161 | multiplier proof outline; R >= 0, RR^(-1) = n2^2, sum n2 implies R = n2[g] | S | textbook (Lander; Pott; BJL multiplier chapter) | no source named for the R >= 0 lemma |
| eq:complement | (G -+ D)(G -+ D)^(-1) = n + mu' G | P (inline) + L | one-line derivation; used in `General.complement_bounds` | - |
| §2.4 l.182-186 | Hall's First (Hall-Ryser Thm 3.1), Second (LMS14 Result 1.2), multiplier conjecture, two Johnsen restrictions fail | L + C | ex:fmt, ex:smt, ex:multconj, ex:johnsen; Hall-Ryser read (A2, R109), LMS14 Result 1.2 (R96 s6, R109), johnsen64 (R110) | - |
| §2.4 l.187-189 | McFarland holds; Miller Thm 7 keeps its divisibility step and needs G - D | L + C | thm:mcfarland, thm:ramified; miller Thm 7 read (R30, R102) | - |
| §2.4 l.191-198 | Ma-Schmidt non-cyclic form open for SDS; the (9,8,-1) set has its form "(a direct computation, proved on paper)" | **L (mismatch)** + C | `Tests.MaNonCyclic.sds981_eq_subgroup_sum` (imported); ma-schmidt Lemma 3.2 and schmidt-jaco Lemma 4.2 read (R110) | "proved on paper" though Lean has it (frame §6 note; WP1.14) |

## §3 Counting conditions (counting.tex)

| Location | Claim | Class | Support | Issue |
|---|---|---|---|---|
| §3 l.6-8 | both ours; parity obtained independently by ProofXiv B; no earlier statement of the complement bounds | C (credit) | R118 (ProofXiv B Thm 1), R95 (C48) | - |
| thm:parity (3.1) | v odd, lambda even: zeros cover every difference; d(d-1) >= v-1 | L + P | `IsSDS.exists_zeros_of_parity`; proof in text | - |
| rem:parity (3.2) | odd multiplicity; equality case gives a planar Z | L (not printed) | `IsSDS.odd_card_zeros_pairs`, `IsSDS.existsUnique_zeros_of_planar`, `IsSDS.zeros_autocorr` (source comment only) | Lean-backed but the remark and App. A name nothing; still on frame's list L (should come off). WP1.18 credit clause (Christian-Shader, lambda = 0) not yet written |
| l.34-36 | classical WM bound (Wallis-Whiteman §2, crediting Geramita-Geramita-Wallis; Arasu-Seberry Thm 1(iii)); "the parity argument is Eades' proof as given by Seberry" | C + **U** | wallis-whiteman §2 (R112, R118); arasu-seberry (R102 opened it) | "Eades' proof as given by Seberry": no citation, no record where Seberry gives it |
| l.37-40 | none in print before ProofXiv B Thm 1; d = 2 is ProofXiv A Prop. 5.1; d = 1 in part He-Wu Cor. 4.5 | C | R118 (A, B), R117 (He-Wu Cor 4.5) | no record line for ProofXiv A "Prop. 5.1" (R118 compares rows, not this locator) |
| footnote | posted 6 Nov, cases 7 Nov | record | R119 | - |
| l.40-42 | v even forces lambda even | P (inline) | two-line argument | - |
| ex:parity (3.3) | (47,41,20) in Z47: d = 6, 30 < 46 | L + S | N318 `ParityRows.parityRows_not_hasSDS` | no App. A row |
| ex:parity | (11,9,4) in Z11 is the smallest case "only this bound" excludes; Gordon settled it by search | **X (unlabelled)** + C | reach scan (`data/reach-scan`), not a recorded Experiment; N7 is Gordon's "No" | computed only-it claim with no label |
| thm:complement (3.4) | the two inequalities | L + P | `General.complement_bounds`, `IsSDS.compBounds`; proof in text | - |
| l.82-85 | no earlier statement; ABN Thm 3.4 nearest, does not use 1 - D | C | abn Thm 3.4 read (R65, R105) | - |
| ex:complement (3.5) | (9,8,1) in Z3^2: s = 4, k_- = 2, mu' = 2, 2 <= 0 | L + S | N3 `Answer.N3.not_hasSDS` | (a) "smallest case that only thm:complement excludes" is an unlabelled computed claim; (b) frame: lead with (54,52,16) |
| ex:complement | ProofXiv A Thm 3.1 another proof; Masselot first by exhaustive search | C | R118, R121; cases.tsv first_public = masselot | no record line for ProofXiv A "Thm 3.1" |
| ex:complement | (54,52,16) in Z3 x Z18, Z3^2 x Z6: s = 30, k_- = 11, mu' = 10, 110 <= 106 fails | L + S | N469, N470 `ComplementRows.N46x.not_hasSDS` | (cases.tsv: first public Johnson; not credited here) |

**On "only this criterion" and "smallest case" claims (all sections).** They rest on the reach scan
(`data/reach-scan/`, report 2026-11-27: every rule run on all `none`/`exists` rows; validated, no rule fires on an
`exists` row) and on `overview.py`/`sieve.py`. The scan is not a recorded Experiment, and the report says some rules were
scanned only on a prefix (rule T to v <= 110 / 291, C91 with signs to v <= 242, the halving orbit search to v <= 485)
and Rule Q's variants not at all. So an "only X excludes it" claim is computed, unlabelled, and can be wrong for a case
beyond a prefix. Below each such claim is marked X (unlabelled).

## §4 Characters and self-conjugacy (characters.tex)

| Location | Claim | Class | Support | Issue |
|---|---|---|---|---|
| §4 l.10-12 | ours: box bound, Ma at its edge, divided contraction, rigidity for every lambda, signed halving, the three §4.3 theorems | credit | R96, R111 | frame: 'ours' wording of thm:rigid and §4.3 opening still open |
| thm:turyn (Res. 4.1) | coset sums congruent mod p^j | L + C | `IsSDS.contract_congr_pow` etc.; turyn; lander Thms 4.17, 4.33 read (R96 s1; credit-checks-log 4) | - |
| l.33-36 | elementary proof for j = 1 (Frobenius) | P + L | `congr_of_autocorr` | - |
| l.36-40 | H = G, j = 1 first stated by Gokanakonda Thm 3.1; odd v_p(n) excluded by He-Wu Thm 3.2 | C | Gokanakonda read (credit-fix-r121-log, credit-checks-log 4); he-wu Thm 3.2 read (credit-checks-log 4) | - |
| l.41-44 | CRT combination as in Turyn Lemma 3, Thm 6; Lean `not_hasSDS_of_compositeModulus`; combination with the box ours; settles Z22 | L + C | turyn Lemma 3/Thm 6 (R114, R33) | frame: C23 credit open; source comment `% C45` still at thm:turyn (WP1.4 says remove) |
| prop:box (4.2) | variance bound on divided coset sums | L + P | `not_hasSDS_of_box`; proof in text | - |
| l.67-68 | is Bhatia-Davis; settles \lrows{BoxRows} | C | bhatia-davis read (R96 n01) | - |
| thm:selfconjvalue (Res. 4.3) | chi(a) = eps m zeta^i | L + C | `ImageSearch.exists_tv_eq`; turyn; tan Result 2.3 read (R33, R68) | - |
| rem:selfconjvalue (4.4) | published form, all characters at once | C | turyn, tan Result 2.3 | - |
| thm:descent (Res. 4.5) | McFarland's descent on H | L + C | `IsSDS.hasSDS_divided`; mcfarland90; miller §3 (R105) | mcfarland90: no review records opening McFarland 1990 for this statement (C94 credit via Miller §3: secondary) |
| rem:descent (4.6) | descent for every m | C | mcfarland90; miller §3 | same as above |
| thm:rigid (4.7) | a = b + eps q[h0]; for SDS with n = q^2 | L + P | `Rigid.eq_rigid`, `FibreBlock.IsSDS.rigid_fibres`; proof in text | - |
| l.135-138 | lambda = 0: AGZ remark after Lemma 2.5, Tan Thms 4.6, 4.10; every lambda ours; settles \lrows{RigidRows} | C | agz Lemma 2.5 (R96 n02, n07); tan Thms 4.6/4.10 (R96 n05, s2) | - |
| thm:ma (Res. 4.8) | Ma's lemma, signed; p^b <= 2c | L + C | `General.ma_dvd_contract_sub`, `General.ma_le`; ma-thesis, tan Result 2.7, arasu-hollon Thm 4.2 | ma-thesis: records cite it via Tan Result 2.7 and Schmidt (R110 reads Lemma 5.2 through those); no record of the thesis itself opened - secondary |
| l.157-160 | cyclotomic association lemma; `General.cyclo_cert` | L | - | - |
| rem:ma-general (4.9) | z = p^b X1 + P X2 (proved in Ma thesis Lemma 5.2); coset sums satisfy it by Turyn (Gordon-Schmidt Result 2.3) | C | ma-thesis (secondary, as above); gordon-schmidt Result 2.3 (R2, R14, R118) | - |
| l.166-167 | DS bound p^b <= c; settles Z24 | S + L | - | - |
| prop:maedge (4.10) | p divides lambda c | L + P | `General.ma_dvd_lam_mul`, `IsSDS.dvd_lam_mul_of_ma`; proof in text | - |
| l.184-190 | corollary for cyclic Sylow (p divides lambda); ours; FLSS G/P step; for lambda = 0 empty; settles Z35 | P + C | inline; flss preprint read (R111, credit-checks-log 1) | the cyclic-Sylow corollary is P (one-line specialization, no Lean name of its own); FLSS journal theorem number not seen (open point) |
| ex:ma-noncyclic (4.11) | (9,8,-1) set; chi values; fails for each P; non-congruent on every coset | L | `Tests.sds981_isSDS`, `Tests.MaNonCyclic.*` | - |
| rem:ma-noncyclic (4.12) | the D = 3X1 + PX2 form also fails (argument) | P (inline) | two-line argument | - |
| rem:ma-noncyclic | whole-Sylow version would kill \noLossExists{} (445) cases that have a set; "computed, not checked in Lean" | X (labelled) | `data/noloss/noloss.py` (script; no Experiment, no review) | label present but no recorded experiment; also not one of the frame's two/three labels (a count, so "computed" is acceptable) |
| rem:ma-noncyclic | Ma-Schmidt Lemma 3.2 statement; the example has their form (Lean `sds981_eq_subgroup_sum`); open for SDS | L + C | R110 read ma-schmidt and schmidt-jaco | consistent here; §2.4 still says "proved on paper" for the same decomposition |
| cor:macomb (Res. 4.13) | p^b prod q_i^j_i <= 2c | L + C + P | `maCombRule`; turyn Thm 6, Lemma 5 (R96, frame "Turyn Thm 6, R96"); inline proof | - |
| l.230 | excludes CW(195,100); settles Z48 | L | thm:cw195 | - |
| thm:halving (4.14) | halving; second part with Z and T | L + P | `hasSDS_half_of_parity`, `halves_of_isSDS`; proof in text | - |
| thm:halving header | cf. Arasu 1998 Thm 4, Schmidt-Smith proof of Lemma 6.2, Tan proof of Thm 4.22 | C | R102 opened Arasu 1998, Schmidt-Smith 2013, Tan 2018 | - |
| rem:halving (4.15) | integers k', lambda', k'' always exist | L | `IsSDS.exists_halving_params`, `exists_halves_params` | Lean-backed, labelled with names in text; no App. A row; still on frame's list (HalvingParams, now off list L) |
| l.284-290 | sources split a CW as (1+[h])Z + (1-[h])T; lambda != 0 ours; settles Z29+Z37+Z40+Z69+Z32 | C | as header | - |
| ex:halving (4.16) | (72,48,12) in Z72 excluded via (36,15,6) | L + S | N941 `HalfRows.n941_not_hasSDS` | (a) "(36,15,6) is not in the table": true (no such key in cases.tsv); (b) "no criterion of Table reach excludes (72,48,12) without the halving step": X unlabelled; no App. A row |
| cor:mod8 (4.17) | 8 divides 2s - (k + lambda(2c-1)) | L + P | `not_hasSDS_of_maDescent`, `DescentCert.not_hasSDS`; proof in text | - |
| prop:divided (4.18) | parts 1-3 | L + P | App. A names; proof in text | source comment: "Lean: p sum Z = s is stated as p^2 (sum Z)^2 = k + lam (v-1)" - the printed statement (p sum Z = s) is stronger than what Lean states: a statement-vs-Lean mismatch for the refuter (rule: numbered statements say exactly what Lean proves) |
| l.340-346 | layered Ma (Ma-Schmidt JCTA Lemma 2.3), Arasu-Ma Prop 2.3, Thm 3.11, Arasu Thm 4 for p = 2, c = 1; ours: general c, lambda, the tests; settles Z39+Z42+Z43+Z63 | C | R108/R110/R111 (ma-schmidt-jcta Lemma 2.3); R63, R96 s6 (arasu-ma01); R102 (arasu98) | frame: the C63 row (Ma tower) still counted under prop:divided (WP1.7) |
| eq:inversion | N a(0) = sum psi(a) | S | orthogonality | - |
| thm:smallexp (4.19) | three divisibility tests | L + P | `not_hasSDS_of_realChars`, `_gaussChars`, `_eisensteinChars`; proof in text | - |
| rem:smallexp (4.20) | "proved on paper": the number is N a(0); part 1 shows n is a square, "which Lean takes as a hypothesis" | P (partly **mismatch**) | `General.exists_sq_of_two_quot` (thm:sylow part 2) proves n = m^2 from a Z2 quotient | the "n is a square" step is in Lean (as thm:sylow's lemma), so "proved on paper" overstates the gap for that part |
| l.403-410 | part 1 r = 1 is He-Wu Thm 4.2, for DS Turyn Thm 2; part 2 extends Turyn Lemma 8; part 3 Turyn Lemma 3, Lander Lemmas 4.35, 4.36; settles Z17, Z18, Z19 | C | he-wu Thm 4.2 (R110, R100); turyn Thm 2, Lemma 8 (R112, R121); lander 4.35/4.36 (R96 s1, s2) | - |
| thm:sylow (4.21) | parts 1, 2 | L + P | `General.sylow_*`, `General.exists_sq_of_two_quot`; proof in text | intro bullet matches part 1 |
| l.464-466 | Turyn Lemma 3 at the ramified prime; for DS from Turyn p. 334; "stated for SDS nowhere"; settles Z25 | C | turyn p. 334 read (R96 n02) | - |
| ex:sylow (4.22) | (112,84,20) in Z2 x Z56; (275,126,1) in Z5 x Z55; arithmetic checks (s = 48, s = 20) | L + S | N2640, N20055 (sylow rows) | "for an odd prime the smallest such case is (275,126,1)": X unlabelled; no App. A row |
| thm:cube (4.23) | r <= 2w + 1 | L + P | `General.cube_rule`, `IsSDS.cube_rule`; proof in text | - |
| l.488-489 | sharp: the Paley sets of GF(27), GF(243) attain it | P (unprinted check) | (27,13,6): n = 7 = 3^2-3+1, w = 1, r = 3; (243,121,60): n = 61 = 9^2-36+16, w = 2, r = 5 (my check: consistent) | no Lean, no record; one clause of verification would make it P proper |
| l.489-491 | found nowhere in print; Lander Table 6-1 uses intersection numbers for (81,16,3); settles Z74 | C | lander Table 6-1 read (R100, R101, R114) | - |
| ex:cube (4.24) | (243,45,2) in Z3^5 (r <= 3); (81,20,1) in Z3^4 | L + S | N14422 cube rows; N1227 (TomographyFlat) | "excluded by no other criterion of Table reach": X unlabelled; "Lean first settled that case with Result ils": consistent with cases.tsv (Lean name TomographyFlatRows) |
| §4 reach paragraph | App. B criteria; "Ma's lemma repeated up the tower" | pointer | C63, MaTowerCert | WP1.7: the tower sentence still has no label/Lean name in App. B |

## §5 A prime dividing n once (primeonce.tex)

| Location | Claim | Class | Support | Issue |
|---|---|---|---|---|
| §5 l.6-10 | mod-q vanishing and Wilbrink are character arguments, so hold for SDS | L | thm:modq, thm:wilbrink Lean | - |
| §5 l.12 | rule P "excludes every case with v = pw and 3 <= w <= p-2" | L | cor:ruleP | the opening drops the hypotheses p not dividing w and p exactly dividing n; cor:ruleP has them |
| §5 l.14-15 | parts posted first by 4ndrxxs | C (credit) | R121 | WP4.5 wording ("The slice lemma is ours; its diagonal case was posted first ...") not yet applied; may be mid-edit by the credit agent |
| thm:modq (Res. 5.1) | psi(D) psi(D^(-1)) = 0 in char q | L + C | `IsSDS.charSum_mul_charSum_neg`; pott Prop 1.2.16, lander §4.2 read (R100) | - |
| thm:wilbrink (Res. 5.2) | v odd, n = 2 mod 4, gcd(v,n) = 1, 2 a multiplier: k = (v +- 1)/2 | L + C + P | `IsSDS.wilbrink_two`; written-out proof in text | wilbrink, arasu-wilbrink: **secondary only** (R102: "Wilbrink 1985 ... via secondary sources only"; C95: "Arasu 1988, Jungnickel 1989, Pott unread"). The written-out proof awaits a refuter (frame §5; WP1.21) |
| l.54 | settles Z82 | L | macro | - |
| l.54-58 | quotient form (`IsSDS.w2q`, `IsSDS.w2q_counts`) ours; excluded no open case | L + X | C95, R90 (5,081 kills reproduced; "no open row") | the "no open case" clause is computed (R90), unlabelled; frame: "no macro for its 20" now gone from the text |
| l.62-64 | p^2 dividing v would force p^2 dividing n (also 4ndrxxs) | P (inline) + C | two-line argument | - |
| thm:slice (5.3) | the slice congruence and its twisted form | L + P | `General.slice_lemma`, `General.slice_lemma_twist`, ...; proof in text | - |
| cor:ruleP (5.4) | no SDS for pw, w >= 3, w + 2 <= p | L + P | `Slice.not_hasSDS_of_large_prime`; proof | - |
| ex:ruleP (5.5) | (77,45,1) in Z77 (arithmetic checks) | L + S | rule P rows | "(35,15,1) is the smallest that only rule P excludes among the database's searched cases": X unlabelled; no App. A row |
| cor:ruleW (5.6) | slice weights | L + P | `General.slice_weights`, `General.slice_weight_class`; proof | - |
| l.134-136 | search over slice sums settles \lrows{G3WRows} | L | Lean rows | - |
| thm:ruleR (5.7) | multiplier theorem at p | L + P | `General.ruleR_*`, `Ramified.*`; proof; McFarland step via gordon Thm 5.1 (R100) | - |
| l.157-160 | strictly stronger than Miller Thm 7 and Arasu-Xiang on its hypotheses | P + C | miller Thm 7 read (R30, R102); arasu-xiang **secondary only** (R102) | comparison with Arasu-Xiang rests on a source no record opened |
| l.161-162 | settles \lrows{G3RRows}; rule P settles \lrows{G3Rows} | L | Lean rows | frame: rule P's count sentence sits after thm:ruleR, not next to cor:ruleP (WP1.21) |
| ex:ruleR (5.8) | (69,64,25) in Z69: t = 4, orbit weights, sums 69 and 58 | L + S | (my check: s = 42, 4 = 3^3 mod 23, 4 = 13^5 mod 69, weights right); R108 SURVIVES (rules R and W, rule T also) | "No other criterion of Table reach excludes it": X unlabelled (rule T scanned only to v <= 291 in the reach scan; here v = 69, inside); no App. A row |
| rem:sliceh (5.9) | slice lemma over Z[zeta_h]; "proved on paper", "not in Lean" | P | proof sketch in text; R106 (S_h SURVIVES) | label right (no Lean declaration found). On list L |
| rem:sliceh | Butson consequence known, public, "not yet reviewed" | C (web) | footnote GitHub acprk/butson-hadamard-prime-once; R106 ("E1 Butson part true but not ours") | cited by URL footnote only, no bib entry |
| l.189-192 | DS decomposition in LMS14 and Leung-Schmidt Thm 4.1; exclusivity goes back to Wilbrink, Arasu, Pott; slice lemma not in print, "also after reading Lander's chapter 4" | C | leung-schmidt Thm 4.1 (R111, R94); lms14 (R96 s6); wilbrink/arasu-wilbrink secondary; pott (R100); lander ch. 4 (R96 s1) | Wilbrink/Arasu secondary |
| l.192-199 | 4ndrxxs posted on 28 Nov Lean proofs (not compiled by us) of three parts; equivalence of their form (r = -lambda abs(V) mod p); their n/p <= 30 classification | C + P | R121 read their repository | equivalence argument is P inline; their result uncompiled (stated) |

## §6 Field descent and multipliers (descent.tex)

Not yet written (WP1 decisions): WP1.13 negative results (field descent at p = 2 needs 8 | d; mod-q split limits);
WP1.16 the careful McFarland M-function sentence; WP4.4's full Hall wording. Johnson's Theorem A is one sentence.

| Location | Claim | Class | Support | Issue |
|---|---|---|---|---|
| §6 l.8-20 | overview: McFarland survives; Hall First/Second, multiplier conjecture, two Johnsen restrictions fail; ours listed | L + credit | the examples, R109, R110 | - |
| thm:fbound (Res. 6.1) | phi(u) n <= u F c^2 | L + C | `IsSDS.totient_mul_le_of_chain`; schmidt-lnm Thms 2.2.8, 2.3.2 read (R100: "Schmidt LNM 1797 opened"); tan Result 2.12 (R29, R33) | - |
| thm:unram (6.2) | unramified descent | L + P | `IsSDS.totient_mul_le`; proof | - |
| l.70-73 | at least as strong as Schmidt for gcd(u,n) = 1; (200,139,18) in Z2 x Z100 gives F = 10, Schmidt's F(100,121) = 20 decides nothing; settles Z30 | P + X | C27 ("Tan's F(100,121) = 20 kills nothing"); N9792 `unramifiedRows1` | "at least as strong" is a one-sentence argument (P); fine |
| thm:kronecker (Res. 6.3) | translate fixed by t of odd order mod p | L + C | `IsSDS.exists_translate_fixed_of_prime`; leung-schmidt Result 2.5 read (authors' version; credit-checks-log 3) | arasu-ma98 Lemma 1: known only as quoted by Leung-Schmidt (secondary) |
| thm:inertia (6.4) | no integer f on Z_pe with autocorrelation p[g=0]+mu | L + P | `General.no_autocorr_inertia`, ...; proof | - |
| l.143-146 | for DS, n = p is Lander's conjecture at prime order, reached by Leung-Schmidt; the integer-function form ours; settles Z77 | C | leung-schmidt (read, authors' version) | - |
| ex:inertia (6.5) | (55,13,2) in Z55; every case thm:inertia settles is also excluded by another criterion (here rule P) | L + X | N473 `InertiaRows.n473_not_hasSDS` (sieve: ruleP) | "every case ... excluded by another criterion as well": X unlabelled (sieve/reach); no App. A row; frame: ex:inertia used to name old tab:reach |
| rem:leungschmidt (6.6) | Thms A, B (proved in Leung-Schmidt); not in Lean | C | R102 attacked Leung-Schmidt 2005 (opened) | - |
| thm:mcfarland (Res. 6.7) | McFarland, signed | L + C | `IsSDS.exists_translate_fixed'`; gordon Thm 5.1 read (R100), tan Result 3.2 (R13, R109) | mcfarland-thesis Thm 9.1: R100 report cites it but credits via Gordon Thm 5.1; no record of the thesis opened (secondary) |
| rem:mcfarland (6.8) | integer form; common translate since gcd(s,v) = 1 | C + L | lander Thm 5.10 read (R100); `exists_translate_fixed_of_autocorr'` | mcfarland-rice "cf.": no record of reading |
| l.188-189 | settles Z15+Z27+Z108 | L | macros | - |
| thm:contracted (Res. 6.9) | contracted multiplier theorem | L + C | `IsSDS.exists_translate_fixed_contract'`; lander Thm 5.6 (R100), agz Thm 4.1 (R13, R33, R71) | - |
| thm:exempt (Res. 6.10) | self-conjugate exemption | L + C | `IsSDS.exists_translate_fixed_contract_selfConj`; gordon-schmidt proof of Thm 3.1 (R109, R118) | arasu-xiang: secondary only (R102) |
| rem:exempt (6.11) | parity automatic for H != 0 | P (inline) + C | gordon-schmidt Results 2.2, 2.3 (R2, R3, R6) | - |
| thm:partial (Res. 6.12) | partial multiplier theorem | L + C | `MF.exists_multiplier_of_partial`; LMS14 Thm 1.4 (R59, R74, R86, R120), gordon-schmidt Thm 3.1 | mcfarland-thesis: secondary |
| rem:partial (6.13) | published form | C | as above | - |
| l.209-219 | Hall-Ryser Thm 3.1 (abelian form Lander Thm 5.3), Second (LMS14 Result 1.2), conjecture; proofs use nonnegativity (GS §3); none holds for SDS | C + L | Hall-Ryser read (A2; R109, R120); lander Thm 5.3 (A2 "Lander read by A2 in the library"); LMS14 Result 1.2 (R96 s6, R109) | - |
| ex:fmt (6.14) | (343,99,1) N31752: 2 not a multiplier; CW(91,36) = CW(7,4) x CW(13,9) (Arasu-Seberry Cor 1): 2, 3 not multipliers | L + C | `Multipliers.N31752.*`, `Multipliers.CW91.*`; arasu-seberry (R102) | - |
| ex:smt (6.15) | (285,213,17) N21455: t = 7 not a multiplier | L | `Multipliers.N21455.not_isMultiplier_seven` | - |
| ex:multconj (6.16) | (217,112,12) N11602: 5 is, 2 is not | L | `Multipliers.N11602.*` | - |
| l.250-255 | not found in print; no set with lambda != 0, gcd = 1 where First fails; McFarland survives in the examples | C (credit) + P | R109 | - |
| l.257-268 | counts over 479 stored sets (40 with such a prime, 43 tests, 12 fail, 2 coprime, FMT 1 of 4, p = 2 12 of 17, ...); "computed ... not checked in Lean" | X (labelled) | `existence.py` (macros in build/existence.tex); R109 checked the examples | no recorded Experiment for the counts |
| tab:nonmult | the non-multiplier table | X (labelled by the paragraph) | build/existence-nonmult.tex | caption not seen in the .tex (generated); label lives in the prose |
| l.272-276 | Johnsen Thm 3.1, Cor 3.6, Thm 3.4, Thm 3.5; the last two fail for SDS | C + L | johnsen64 read (R110: Thms 3.1, 3.4, 3.5, Cor 3.6 quoted) | - |
| ex:johnsen (6.17) | (36,11,2) N170, (64,22,6) N672 | L + C | `Multipliers.Johnsen.N170.*`, `.N672.*`; Masselot first (R121) | - |
| l.293-297 | -1 a multiplier of 60 sets (16 in elementary abelian 2-groups); 60 parity; 49 gcd; 10 rank; "computed; not checked in Lean" | X (labelled) | existence.py; R110 (count 60, not 44) | - |
| prop:johnsensigned (6.18) | m divides vD(x) - s; m divides gcd(v,s) | L + P | `IsSDS.dvd_card_mul_sub_sum`, `IsSDS.dvd_card_and_dvd_sum`; proof | off list L now (a6785bed) - frame list L still names it |
| l.322-327 | for DS gives Johnsen Thm 3.4; see McFarland-Ma; Ang-Ma Thm 2.5 for lambda = 0 symmetric; every lambda ours; s = +-9, +-20 check | C + S | johnsen64 (R110); ang-ma05 Thm 2.5 read (R117); arithmetic checks | mcfarland-ma90: bib entry unverified (frame §6) and no record of reading |
| lem:pointmass (6.19) | n1 > v - 2s + lambda gives D^(t) = [g]D, fixed translate | L + P | `General.pointmass`, `General.exists_multiplier_of_dvd_W`; proof | - |
| thm:defectmult (6.20) | second multiplier theorem on G - D | L + P | `IsSDS.exists_fixed_of_defect`; proof (McFarland step via gordon Thm 5.1) | - |
| l.384-387 | Walsh-transform step on a fixed fibre settles Z54; ours | L | G2Cert rows | - |
| l.389-390 | Ex. smt consistent: s = 71, 160 > 49 | S | arithmetic (checks) | - |
| l.392-394 | Miller Thm 7 for DS; Arasu-Xiang for lambda = 0 | C | miller Thm 7 (R30, R102); arasu-xiang secondary | - |
| thm:ramified (6.21) | q^(E-1) divides W; multiplier when q^(E-1) > v - 2s + lambda | L + P | App. A names; proof | - |
| rem:ramified (6.22) | second prime r: q^(E-1) r^e divides W; multiplier | L | `General.pow_mul_pow_dvd_cross_ram`, `General.exists_fixed_of_ramified` (named in text) | Lean-backed remark; frame list L still has it (now off) |
| rem:ramified | Miller's condition n1/gcd(n1,v) > lambda is the same argument on D | C + P | miller | - |
| l.448-451 | Johnson sharpens to n1 > lambda + min(k, v-s) - s and states the signed GS Thm 3.1; "not checked in Lean" | C (labelled) | R120 SURVIVES (Johnson's Theorem A) | WP4.4 wording not fully applied |
| l.453-454 | settle Z53 | L | macro | - |
| prop:ruleq (6.23) | l(l-1) n <= U(l^2 - 1) | L + P | `RuleQ.mul_le_unforced`; proof | - |
| l.461-463, 484-486 | cf. Lander, Gordon 2020 Lemma 1; AGZ §2, Gordon §5 searches; the identity is Gordon (8) in Lemma 5.2 and BJL Lemma VI.5.4; settles Z57 | C | gordon (R96 n06, R118), gordon20 (R114), agz §2 | BJL Lemma VI.5.4 **not opened** (R100); lander without locator |
| prop:forced (6.24) | 2n <= 4F and 2n <= F + 3(k - s) | L + P | `IndexQ.two_mul_le_forced`, `_minus`; proof | - |
| l.518-522 | settle Z102, Z103; (475,238,117) in Z475: n = 121, s = 236, multipliers = 1 mod 5, at p0 = 95 the free elements are the 95 multiples of 5; 101 < 242, 4F = 380 | L + P | N63314 `IndexQSignRows.n63314_not_hasSDS`; arithmetic checks | the claim "free elements are the 95 multiples of 5" is an unprinted check (Lean certificate covers the case) |
| l.524-533 | Arasu-Ma Prop 2.3 structure; DS bound Arasu-Ma 2001 Thm 2, Miller proof of Thm 1; the two bounds ours; also covers q = 2 | C + P | arasu-ma01 Prop 2.3 read (R111); miller (R111) | arasu-ma-jspi01 Thm 2: bib entry unverified (frame §6); R111 names "Arasu-Ma 2001 Thm 2 (via Miller)" - **secondary** |
| §6 reach paragraph | App. B pointers | pointer | - | WP1.2: Baumert's method sentence next to the descent not yet written |

## §7 Lines and channels (lines.tex)

| Location | Claim | Class | Support | Issue |
|---|---|---|---|---|
| §7 l.9-11 | the identity published for DS, the channel theorem for WM; both hold for SDS | C + L | ILS 1996 §2 and Iiams 1999 opened (R96 s4); tan (many reviews) | frame: the opening "rests on bib titles" - now covered by R96 s4 for ILS |
| thm:ils (Res. 7.1) | the hyperplane identity | L + C | `TomographyFlat.sum_contract_flat`, ...; ils §2, iiams §2 read (R96 s4) | - |
| rem:ils (7.2) | the inversion formula; Lean has the counts of forms only as hypothesis, r = 2 also on its own | C + L | ils §2 | disclosed partial Lean coverage; fine |
| l.44-48 | line tomography settles Z44 + Z90 | L | macros | frame's 276 vs 278 now macro-based |
| thm:tomosq (7.3) | no SDS if cp < q + p - 1 and p not dividing q + 1 | L + P | `Tomography.not_hasSDS_sq`, `not_hasSDS_grp_sq`; proof | - |
| l.71-72 | p divides s always; for DS constancy mod p is Turyn Lemma 3; bound and signed form ours; settles \lrows{TomographySquareRows} | C + S | turyn Lemma 3 (R96 s4: "constancy mod p is Turyn Lemma 3") | - |
| ex:tomosq (7.4) | (147,134,85) in Z7 x Z21: s = 112, cp = 21 < 22, 7 not dividing 17 | L + S | N5091 `TomographySquareRows.N5091.not_hasSDS`; arithmetic checks | "for a single line the proof leaves (17,...,17,10), which meets every condition on Z7": P/X, unprinted check; no App. A row |
| thm:lineblocks (7.5) | Delta, alpha, beta relations; Delta = b + eps[y = y0] | L + P | `LineBlocks.IsSDS.fibreTypes`, `FibreBlock.IsSDS.rigid_fibres`; proof (uses thm:block in App. B) | "Lean proves the fibre relations with the maps psi_L and the inversion identity as hypotheses": the numbered statement assumes nothing of the kind, so Lean is weaker than printed - for the refuter (rule 2). Forward reference to App. B (frame) |
| l.108-112 | Turyn-Ma method of Ma-Schmidt Thm 3.2 in signed form; classification and list ours; settles \lrows{LineBlockRows} | C | ma-schmidt (R96 n04 opened Ma-Schmidt JCTA 70 §1-3) | - |
| l.114-115 | for DS the congruence of parallel line sums is McFarland 1989 and ILS | C | mcfarland89: **not read** (R96 n04: "paywalled or blocked: McFarland 1989"); ILS read | McFarland 1989 cited without anyone having read it |
| thm:tan (Res. 7.6) | Tan's channel multiplier theorem | L + C | `IsSDS.exists_channel_twist`, ...; tan Thm 3.4, Lemma 3.3 (R56, R65, R95) | - |
| rem:tan (7.7) | stated on G; period u/p characterization | C + P | tan Thm 3.4 | - |
| l.145-147 | settles Z91 + Z98 | L | macros | - |
| thm:signedam (7.8) | existence of X0, A; lambda >= 2n - 2w for p >= 10 | L + P | `ArasuMa.exists_x0_of_a1Base`, `ArasuMa.two_mul_sub_le`; proof | - |
| rem:arasuma (7.9) | Arasu-Ma for lambda = 0 (Lemma 3.2, Thm 3.1); extra conditions; Lean states existence only | C | arasu-ma01 read (R96 s4: "Arasu-Ma 2001 (L37)" opened) | disclosed |
| l.183-184 | X0 fixed by p; search finds none in Z94 cases | L | macro | - |
| eq:join and l.188-201 | Fourier inversion on E; join is ILS inversion with Tan's channels; five forms ours as complete tests | S + C | orthogonality; credit R96 s4 (C42 "SDS form of known") | WP1.1 (C42 own Proposition in App. B) and WP1.4 (C45 Example) not yet written |
| §7 reach paragraph | App. B pointers | pointer | - | - |

## §8 Constructions (constructions.tex)

Not yet written (WP1): WP1.8 the O35/O36 family remark; WP1.11 the E6 clause on (361,316,141) and the beyond-table sets;
WP1.13 the "what doubling does not reach" paragraph (computed labels).

| Location | Claim | Class | Support | Issue |
|---|---|---|---|---|
| §8 l.3-15 | settle 481 cases by sets; "construction" only where Lean proves a general theorem; the list of ours | L + credit | per-case set theorems; R111, R117 | - |
| thm:transfer (8.1) | (a), (b), (c)(i), (c)(ii) | L + P | `Transfer.card_sq_mul_sum`, `isSDS_comp_symm`, `hasSDS_of_quotientEquiv`, `hasSDS_of_flat`; proof; R111 (Lean SURVIVES) | - |
| thm:transfer header | signed Davis-Jedwab building sets; cf. Dillon, Hagita-Schmidt Thms 4.5, 4.6 | C | hagita-schmidt read (R117) | davis-jedwab and dillon85 **not opened**; the text says so ("We did not open these two papers and state their content from secondary sources"); frame: read them or drop the sentences |
| cor:transferbound (8.2) | n <= abs(N)^2 | L + P | `Transfer.sub_le_card_sq`; character proof printed, Lean's proof is different ("without characters"); cf. Hagita-Schmidt Lemma 4.2 (R117) | off list L now; frame still lists it |
| l.111-121 | (b), (c)(i), corollary ours, nowhere in print; (c)(ii) the signed DJ form; index 2 is Dillon | C (credit) | R117 (Hagita-Schmidt has neither) | Dillon secondary |
| l.123-128 | the transfer carries a stored set to \exTransferReach{} (330) cases, reaches no open case; reaches \exTransferExplains{} (116) of the transfer class; "computed; not checked in Lean" | X (labelled) | R111 (330 not 406; 116; no open case) | constants typed into existence.py from R111 (frame), not recomputed by the script |
| ex:twins (8.3) | A0, A1, A2 with the stated character property "(computed; found by an integer program)"; D on Z9 x Z27 and Z3 x Z9^2 are SDS (Lean); cross-constant "(computed)"; the two groups with a Z9^2 subgroup; Z3^2 x Z27, Z3^3 x Z9 | L + X (labelled) + S | `Answer.N1460x.hasSDS`; R115 SURVIVES; group count is elementary (checked) | no Experiment for the integer program (E24 is the failed (243,177,96) search, not this one) |
| ex:twins | the ovoid partition of PG(3,3) "[Ebert, Thm. 3 and §5]" | C | ebert85: **not opened** (R115: "only the Cambridge abstract"; the attribution comes from a snippet of Heimbeck 1998) | a theorem number and section printed for a paper no one read; bib note says so too |
| ex:twins | the four cases were open; sets posted before ours in Johnson's dataset | C | R115 (open in Gordon 0363d5b), R119; cases.tsv first_public = johnson | - |
| ex:twins | settled on all seven groups of order 243: five have a set; Z3 x Z81 and Z243 none by thm:ma | L | N14597-N14600, N14602 (sets), N14601, N14603 (`MaRows`) | - |
| ex:pds (8.4) | the PDS step at work; \excount{pds} sets; sources: Gokanakonda Thm 2.4 (q = 4), Calderbank-Kantor, Ma 1994, Malandro-Smith | L + C | sets in Lean; gokanakonda read (credit-fix-r121-log); calderbank-kantor (R104, R113); ma94 (R33, R100); malandro-smith (R101, R118) | - |
| rem:nl (8.5) | NL_n(n/2+1) PDS exist for m >= 3 (Calderbank-Kantor m = 3, 4; Polhill 2009 Thm 5.2, Cor 6.1, p. 276); the SDS family; Lean has the step and members m = 3, 4, 6 | C + L | polhill09 read (R117); members `Answer.N735`, `Answer.N17201`, `O33.hasSDS` | dissett (m = 5) and kohnert (m = 6): **not obtained** (frame overnight log: "Kohnert 2007, Dissett 2000 not obtained"); bib dissett "Title to verify"; polhill08 title and jedwab-li article number unverified (bib notes) |
| §8.2 RDS definition | RR^(-1) = abs(R) + lambda(G - N) | S | pott §1.1 | - |
| thm:rdsminus (8.6) | R - N is SDS iff q = (n+1)^2 | L + P | `IsRDS.isSDS_rMinusN_affine_sq`, `exists_isSDS_rMinusN_affine_iff_sq`; proof | - |
| l.180-186 | Bose's affine RDS (Pott Thm 2.2.12) give it for every prime power n + 1; n = 6 gives the (300,55,6) set (Lean); existence of Bose's sets cited, not formalized; n = 2, 3, 4 give Gordon's sporadic (20,11,2), (51,19,3), (104,29,4) | C + L + S | pott Thm 2.2.12 read (R103 report); arithmetic checks | - |
| thm:rdscomb (8.7) | parts 1, 2 | L + P | App. A names; proof sketch ("coefficients agree exactly under the stated conditions") | proof is a sketch, Lean carries it |
| l.195-206 | n = 5 gives He-Wu's (125,28,3) parameters (Thm 5.6); part 2 gives Gordon's (78,53,28), (80,72,36), (200,151,102) parameters; hyperoval R is semiregular by Gokanakonda Lemma 2.1; Gokanakonda's families Thms 2.2, 2.4 published first; 4q = (n-2)^2 forces n = 4(lambda+1) | C + S | he-wu Thm 5.6 (R16, R100); gokanakonda Lemma 2.1, Thms 2.2, 2.4 read (credit-fix-r121-log l.10, 37); arithmetic checks | - |
| thm:doubling (8.8) | parts 1-3 | L + P | `isSDS_double`, `isSDS_double_quot`, `isSDS_double_prod`, `hasSDS_prod_iff`; proof | - |
| l.257-266 | at lambda = 0 ALMNR Thm 2.3, AKKS Thm 4; "we quote the first from the second, not having opened it"; extension ours; \excount{doubling} sets; Doubling.N448 | C + L | akks10 Thm 4 (R111) | almnr06 **not opened** (said in text); frame: read or drop |
| prop:skewpds (8.9) | Q - B is an SDS; 4n = v + (r-s)^2 | L + P | `isSDS_skewMinus`, `skewMinus_params`, `hasSDS_skewMinus`; proof | off list L now (SkewPds.lean); frame still lists rem:skewpds |
| l.315 | identity nowhere in print | credit | R34 F5 (source comment) | no credit review of this identity named in the records besides R34 |
| ex:skewpds (8.10) | Paley Q in GF(3^5), BvLS (243,22,1,2) B, r, s = 4, -5; gives the (243,121,40) set on Z3^5; Lean checks Q, B, Q - B; "that they are Paley's and BvLS's sets is computed" | L + C + X (labelled) | `Tests.SkewPdsO64.*`; paley33, bvls73 (R34, R115); arithmetic checks (rs = -20, n = 81) | - |
| §8.5 l.322-343 | descriptions of the search methods; transfer counts \excount{transferTwo} etc.; Dillon's trick; Hagita-Schmidt folding Thm 4.6; Gordon §5 | X + C | existence.py; hagita-schmidt (R117) | Dillon not opened |
| tab:methods, tab:credits | counts and credits per method | X | build/existence-methods.tex, existence-credits.tex (existence.py from data/existence/*.tsv) | generated; not audited row by row here |
| l.348-354 | (64,22,6) on other order-64 groups: "an exhaustive computer search finds no (64,21,8,6) PDS in these groups; not checked in Lean"; ProofXiv A Prop 4.5 same; Z4 x Z16 also from Ma 1994 Thm 5.6(b) | X (labelled exhaustive) + C | R101 (pds_dfs.py, pds_milp.py, report); R118 (ProofXiv A); ma94 (R100) | label matches support (R101) |
| l.358-368 | priority: Masselot, Gokanakonda, ProofXiv A (Table 2), Johnson; "no public record before ours" for the rest; rdscomb(1) gives ProofXiv A's (64,18,2) and (64,46,30) sets | C | R118, R119, R121; cases.tsv first_public | frame: five ours-first sets (N16295, N19854, N23628, N36168, N44181) in no public record; priority per triple vs Gordon's 12 Nov update unchecked |
| l.368-373 | "for all other sets we found neither the set nor an SDS with these parameters on this group in print"; Gordon's update decides \exGordonDecided{} of these | C (negative search) | R115, R119, R121 searches; gordon-db-0363d5b (R115, R119) | a negative literature claim: support is the review searches, not a recorded dated search in README literature |
| l.375-383 | the parameters: triples, cyclic, elsewhere, new, first ours / elsewhere | X | existence.py macros | unlabelled counts (they are bookkeeping of our data, not mathematics) |
| ex:n49 (8.11) | the (25,12,1) set; s = 6 | L + S | `Answer.N49.isSDS`, `.hasSDS` | - |
| ex:n49 | "up to an affine map a signed union of four cyclotomic classes of order 8 (computed)"; ProofXiv A Prop 4.2 independently; Masselot first | X (labelled) + C | R118, R121 | no record of the cyclotomic check itself (script not named); ProofXiv A "Prop. 4.2": no record line with this locator |
| l.405-416 | structure: all signed with lambda > 0 and both signs; no triple has k(k-1) = lambda(v-1); \exMTrivial{} only trivial multiplier; \exNoFeature{} no tested structure; "computed ... not checked in Lean" | X (labelled) + P | existence.py; data/existence/structure.tsv | the k(k-1) = lambda(v-1) argument is P (sound) |

## Holding file after §8 (moved-from-s2.tex)

Prints Table known (`build/known.tex`, generated by overview.py: known results, sources, Lean names) and Figure open
under the heading "Known results (from Section 2; to be placed in their families)". Both go away at C11; not audited row
by row. fig:open: counts from figures.py (X, macros).

## §9 The status of Gordon's table (census.tex)

Not yet written (WP1): WP1.12 the existence-frontier sentence; WP1.17 "the scans are partial, so the counts are lower
bounds" in §9.5; WP4.6 the RDS(469, n, 208, lambda) sentence; WP4.7 the F15 sentence; WP1.9 the v = 343 twins clause in
rem:c7c49; WP4.10b the DDG sentence.

| Location | Claim | Class | Support | Issue |
|---|---|---|---|---|
| §9.1 l.18-26 | definitions of the table, case | S/C | gordon, gordon-db | - |
| §9.1 l.28-33 | v1.2 counts: \tableRows, ranges, \sourceOpen, \sourceNo | X | numbers.py from data | - |
| §9.1 l.33-36 | He-Wu settled \heWuSettled{} "(the count is ours: the cases of version 1.2 that their results decide)" | X + C | R14 (own re-implementation `hewu_rows.py`) | frame: count differs by 3 (I6); unlabelled as computed beyond "the count is ours" |
| §9.1 l.38-41 | v2.0 lists \gordonVtwoOpen{} open | C + X | gordon-db-0363d5b (R115, R119) | - |
| §9.1 l.43-47 | normalizations; Z5 x Z95 = Z5^2 x Z19 | S | invariant factors | - |
| §9.2 l.51-60 | sieve rule; order is cheap to expensive, also a procedure | X + P | sieve.py (B1) | "cheap to expensive" is a heuristic judgment, unmarked |
| §9.2 enumerate | one sentence per family describing its tests | P (summary) | §3-§8 | - |
| fig:sieve, tab:overlap | credited, reach, earlier, only-it counts; caption: "Computed, not checked in Lean" | X (labelled) | sieve.py, data/sieve.tsv; reach scan | no review of sieve.py recorded; reach scan partial for some rules (see note at §4), so "Reach" and "Only it" are lower bounds - the text says so for overlap ("so the overlap is a lower bound") |
| l.100-109 | overlap statements (\sieveOnlyOne, \sieveSeveral, three, "none by more") | X (labelled via table caption) | sieve.py | "none by more" (no case reached by four families) is an exact claim on partial reach data |
| l.111-118 | credited through a complete test / certificate alone; "Each test reproduces every case that its criterion settles in Lean, with one exception ..., and rules out none of the \tableExists{} cases that have a set" | X | reach scan report (validation on 646 exists rows, 2026-11-27) | **label vs support**: the scan validated against 646 `exists` rows; \tableExists{} is now 650 (the four Z110 sets N14598-N14600, N14602 were open then, so no rule was run on them as `exists`). The "none of the 650" claim needs a rerun on those 4 rows, or "646" |
| l.119-122 | Baumert's spectral method on cyclic groups; Lean checks its certificate in Z76 cases | L + C | `CyclicSearch.not_hasSDS_of_cycSearch`; baumert Thm 4.3, Cor 4.4 read (R102 report) | WP1.2 App. C paragraph not yet written |
| l.124-135 | the flow: 19,086 / 18,605 / 481; \sieveElsewhere{} = 17 corrections + \gordonFirst{} (Lean-checked) + \gordonOwn{} (Gordon's character searches only); Johnson certified = 0 now | L + C + X | cases.tsv; R115, R119 | - |
| l.137-144 | which tests first: cheap families get \sieveCheapShare\%; orbit searches cost the most; only-it of the small families | X + P | sieve macros | cost claims ("cost the most") are unmeasured judgment (no timing data cited) |
| §9.3 l.153-156 | correctionsConstr by Gordon and HCG constructions, Lean checks a set; correctionsRule by res:onezero | L + C | N10864, N14471, N14604, N31832, N49624, N63319, N67, N73 `Answer.*.hasSDS`; OneZeroRows | - |
| res:onezero (Res. 9.1) | (v, v-1, lambda), n = 1 mod 4: s = 0 or n = m^2 with m dividing s | L + C | `IsSDS.sum_eq_zero_or`; dgs71 Thm 2.1, §2 remark (ii) and AJMP read (R105) | frame: "sources stated from reviews not re-read" (DGS, AJMP); refs.bib has the AJMP paper twice (`ajmp` and `ajmp94`) |
| l.153-156 | one zero; symmetric up to translate (DGS); minus points a PDS (AJMP); eigenvalue multiplicities | C | R105 | no App. A row for res:onezero (App. A lists none) |
| l.156-158 | (475,241,120) in Z475 listed with a set has none; v2.0 corrects | L + C | `Tests.n63320_not_hasSDS`; cases.tsv (v1.2 Yes, v2.0 No) | - |
| l.158-162 | v2.0 records 3 of the corrections; others still open; ProofXiv A Prop 4.6 has the two Z3^3 ones | X + C | cases.tsv (N67, N73, N63319 v2.0 Yes); R118 | ProofXiv A "Prop. 4.6": no record line with this locator |
| tab:corrections | Paley sets with zero (Gordon Prop 2.3); prime power pairs (Gordon Thm 4.1); quartic residues (HCG Prop 5.5(2)); HCG Thm 4.1 at m = 2, x1 = 0 ("printed Example 4.2 is not a signed set"); res:onezero | C + L | gordon Prop 2.3 (R2, R14, R118), Thm 4.1 (R100+); hcg Prop 5.5(2) (R33), Thm 4.1 (R1, R100); Lean sets in cases.tsv | the "Example 4.2 is not a signed set" claim: record? (R1/R33 checked HCG examples; not re-verified here) |
| l.186-195 | Gordon's update decides \gordonDecided{} (87 + 18) of ours, agrees in every case; \exGordonSinger{} by Singer projections; credited to his forthcoming paper; (120,51,2) is Gordon's | C + X | gordon-db-0363d5b; R119/R121 "0 conflicts"; gordon-26 is a personal communication (bib: "in preparation") | crediting a paper nobody can read (gordon-26) - acceptable as personal communication, but it is not a checkable source |
| tab:state + paragraph | per source: decides, overlap, open here, evidence, first; "On every case that a source and our records both decide, the two agree" | X + C | census.py, data/census/*.tsv; R118, R119, R121 (0 conflicts each) | evidence classes ("checked here", "Lean not compiled") consistent with the reviews; "This paper (our repository) 5-19 Nov" vs R119 "6 Nov" (frame pre-refuter note) |
| l.236-252 | Masselot: all cases v <= 36, exists/none split; Gokanakonda: Thm 3.1 congruence and certificates, sieve credits; ProofXiv preprints AI-generated "as they state"; Johnson v1.0/v1.1 AI-produced "as the deposit states"; agreement; "an independent program of ours confirms each of its sets" | C + X | R121 (Masselot, Gokanakonda), R118, R119 | - |
| l.254-259 | first public record counts | X | census.py (first_public column) | - |
| §9.4 l.268-280 | open cases split by strongest other evidence; union-open; smallest; all below \unionOpenMinV{} claimed by Johnson | X | census.py, opencases.py | - |
| §9.4 band table | open cases by v | X | opencases.py | - |
| l.296-299 | \openRuleFires{} (3) cases where a Lean-proved criterion reports a certificate; \openLeanOutside{} (52) with a Lean file outside the library | X | drafts/lean-outside-inventory.md (WP2.2) | - |
| tab:opentypes + bullets | types by first failing hypothesis; medians of orbits | X + P | data/open/typology.py, typology.md | "odd power excluded by He-Wu Thm 3.2, and no open case has one": C (credit-checks-log 4) + X |
| l.358-359 | higher powers: Ma's congruences "on these cases have solutions, and so do the conditions built on them" | **X (unlabelled)** | typology/searches (not named) | computed claim, no label, no record named |
| §9.4 searches: definition of E and N | E requires complete, exact (or repeated exactly), reductions in Lean / published / reviewed | label rule | data/open/searches.md (same rule) | - |
| tab:searches | E 553 (151 coprime); N 487; N cut 1,072; not searched 1,218 | X (labelled E / N) | data/open/searches.py, searches.tsv | **label vs support**: the E rows rest on a script's classification of 1,148 search records ("The engines' kinds come from their reviews; a per-node audit of each engine was not redone"); the largest source is "check" (533 records), not traced here to a review or Experiment; only E1, E7 (and E10/E11 for N) are recorded Experiments; searches after 2026-11-23 are not parsed. The E label is defined strictly in the text but its per-case support is a bookkeeping file, not recorded exhaustions |
| l.384-392 | kernel-time estimates for E cases; Johnson has a set for 0 of the E cases | X | scratch/kernel-cost/cost.tsv (scratch: "nothing there counts") | estimates rest on a scratch file |
| tab:smallest | smallest open cases, their type, label, claims | X | build/tab-smallest-open.tex | generated |
| §9.4 worked case | (45,33,2) parameters, multipliers trivial, self-conjugacy fails, quotient vector counts, cut runs, float-only spectral runs labelled N; "spectral decision is a Lean theorem only on cyclic groups"; Johnson claims none | X (labelled N) + L + P | data/open/worked.py, worked.md, worked-N280.tsv; `not_hasSDS_of_cycSearch` (cyclic only) | "Our implementations of the tests of Table reach, run on this case, find no contradiction": X unlabelled (fine as an outcome statement) |
| rem:localglobal (9.2) | (a) proved on paper; (b) computed; the planes: \localGlobalPlanesLean{} in Lean ((49,33,4), (361,145,8)); others N | P + X (labelled) + L | R110 (C111 (a) proved, (b) computed); \localGlobalUnreviewed{} rests on an unreviewed program (said) | (a) on list L |
| rem:c7c49 (9.3) | no SDS with n = 196 on Z7 x Z49 (five-step sketch); "proved on paper"; not counted; ingredients Turyn, Kronecker, Schmidt; searched 30 Nov | P + C | R116 SURVIVES; claim C112; schmidt-lnm | correctly labelled and not counted. WP1.9 clause not written |
| §9.5 l.493-497 | DS and WM are SDS; fold `HasDS.hasSDS_fold` | L | Fold.lean | consistent here; contradicts rem:fold's "not in Lean" in §2 |
| thm:cw195 (9.4) | no CW(195,100) | L + P | `cw195_100_not_hasSDS`; proof | - |
| l.517-521 | AGZ Table 10 and Gordon's CW table list it open; argument is Turyn Thm 6 and Ma's; also follows from no CW(65,25) (Arasu 1998 Thm 4) "by halving" | C + P | agz Table 10 (R37); arasu98 (R102 opened) | "by halving" is the wrong word: 195 is odd; the reduction is dividing the Z65 contraction by 2 (McFarland's descent, Result thm:descent with m = 2), not thm:halving |
| §9.5 computational proofs paragraph | label "computational proof": criterion in Lean, hypotheses checked by two independent programs; tables used; neither program rules out an existing entry | X (labelled) | E20, E21, R112 | WP1.17 (partial scans, counts are lower bounds) not yet written: the counts read as complete |
| tab:crosstables | open entries, both, first only, second only | X (labelled in caption) | data/crosstables/crosstables.py from E20/E21 | - |
| l.553-566 | most are corrections by published theorems: Turyn on a quotient (\xt{all.py.turyn}); GGW odd-order bound (see Wallis-Whiteman §2); AGZ Thm 4.1 with orbit sizes; examples CW(155,12), CW(167,12), (416,166,66), weight 36 on Z2^2 x Z17; others not determined; R112 rederived about N with 0 errors | C + X | R112 (hits rederived; "many hits are corrections via published theorems"); agz Thm 4.1 (R13, R71) | Geramita-Geramita-Wallis bound cited only through Wallis-Whiteman ("see"): secondary |
| l.567-569 | DS v > vmax: only the second program; not checked | X (labelled) | E21 | - |
| l.571-581 | DS(4606,1536,512): open in Gordon's DS table; LMS 2010 Thm 1.3(ii) family t = 5; complement; contracted multiplier theorem [BJL Cor VI.5.13]; exhaustive search over \landerOrbits{} orbits in \landerPrograms{} programs finds none; "not checked in Lean"; ours | X (labelled exhaustive) + C | E23 (three engines), R114 SURVIVES; lms10 read as preprint (R114; journal data to verify) | **BJL Cor. VI.5.13 not opened** (no record; R100 "BJL not opened"); the multiplier step is also Result thm:contracted (Lander Thm 5.6, read), so BJL can go or be "cf." |

## §10 Formalization (method.tex) - mid-edit by another agent

Read as it stands (2026-12-01); the section is being rewritten (step C9), so items here are notes, not verdicts. It
inputs `build/method-statement.lean` and `build/method-axioms.txt`, which the current build does not have yet.

| Location | Claim | Class | Support | Issue |
|---|---|---|---|---|
| l.8-9 | "Every numbered statement of this paper ... is a theorem checked by Lean" | L (overstated) | App. A | numbered Remarks headed "proved on paper"/"proved in" (rem:fold, rem:pds, rem:sliceh, rem:localglobal, rem:c7c49, rem:leungschmidt, ...) are numbered too; prop:divided and thm:lineblocks are proved in Lean in a weaker/hypothesis form (their source comments say so). Say "every numbered theorem, proposition, lemma, corollary and Result" and fix the two |
| l.32-39 | the trust rule; no sorry / native_decide / axiom in the sources; axiom scan at \axiomScanTag{} over \axiomScanConstants{} constants; "modules added since were checked as they were added" | X + L | data/method/axioms (AxAll.lean/.out, scan.py, scan.out) | "checked as they were added" has no record named; D2 (fresh check at the final tag) pending |
| l.44-51 | three labels E, N, computational proof; reach and credit computed and marked | label rule | - | the paper also uses plain "computed; not checked in Lean" (Johnson counts, transfer reach, structure counts, noloss count): a fourth wording the section does not list |
| l.55 | "Each criterion is proved once, for every finite abelian group" | L (overstated) | as in §1 | per-group criteria exist in App. B |
| l.58-88 | worked certificate (45,37,21) in Z3 x Z15: n = 16, s = 31, N = 9, c = 5, q = 4, sum a^2 = 121; the eight (s', t0) pairs; (31,3): S1 = S2 = 1, bound -2; (-31,1): S1 = -10, S2 = 12, bound 9 | L + S | `BoxRows.part01_not_hasSDS`, `ScCert.not_hasSDS_of_boxKills`; my arithmetic check agrees on every number | - |
| l.101-111 | sizes and build times | X | data/method/size.json, build_times.tsv | - |
| l.115-123 | what Lean caught: (198,148,48), (198,150,50) halved to (99,49,24)/(99,50,25), which have sets ("the twin prime power difference set or its complement"); (456,116,16): 5 not a power of 2 mod 57 | S + X | 5 is not in the powers of 2 mod 57 (checked); both 198 cases open (cases.tsv) | the twin prime power DS (99,49,24) is cited without a source (standard: Stanton-Sprott / BJL), add a cite. WP2.2's N58697 example not (yet) here |
| l.124-126 | errors found by reviews: a search reporting "none" outside its hypotheses; floating-point integer programs | record | reviews (not named) | name the reviews |
| l.130-141 | keycheck.py: \keyMismatches{} mismatches; controls | X | data/method/keycheck.py, keycheck.json | - |
| l.149-150 | "the recorded computations behind the claims labelled as computed (experiments: E20, E21 and E23 to E25)" | **X (overclaim)** | E20, E21, E23, E24, E25 | most computed claims rest on scripts that are not Experiments: existence.py counts (§6, §8), noloss.py (§4), sieve.py and the reach scan (§9, every "only X" claim), searches.py (the E/N labels of 2,112 cases), R101's PDS search (§8), the twins' integer program (ex:twins), the worked case (worked.py). Either record them or say "scripts in papers/P2/data" |

## §11 Open problems (problems.tex)

| Location | Claim | Class | Support | Issue |
|---|---|---|---|---|
| item 1 | (243,177,96): sets on Z3^5 and Z3^3 x Z9 (second first in Johnson); none on Z3 x Z81, Z243 (thm:ma); 3 open; our HiGHS search found no building set "but we have no proof" | L + C + X (labelled N) | cases.tsv; E24 (non-exhaustive, D12); R119 | label matches D12 |
| item 2 | LMS 2010 Thm 1.3, first family; "We know no later progress (searched 28 and 30 November 2026)"; spike-rule conclusion would empty the family (proved on paper) | C + P | lms10 (R94, R107, R114; preprint read) | **contradicted by our records**: R114 F8 found Gordon 2020 (gordon20 §4: the lambda = 2 members excluded in cyclic groups for t <= 15); WP1.15 decided to replace "no later progress" - not yet applied. The P argument (even fibres give W = 0) is sound |
| item 3 | Ma-Schmidt for SDS open; (9,8,-1) has its form | C + L | R110; `sds981_eq_subgroup_sum` | - |
| item 4 | Johnson's Theorem A: informal, not in Lean; extra multipliers on \theoremACases{} open cases, untested | C + X | R120 | WP2.4 orbit test not done (said) |
| item 5 | 4ndrxxs: \fourndrxxsOurOpen{} open cases excluded by uncompiled Lean (later Lean) | C | R121 | WP4.8 may change this |
| item 6-10 | open work items | - | - | WP2.12 (one-minus-sign sentence, 258) and WP2.13 (C62 pointer) not yet written |

## How this work was done (ai.tex)

`\todo{AI statement}`: nothing to audit.

## Appendix A (appendix.tex)

All Lean names resolve and are imported (mechanical check above). Rows missing for numbered statements: thm:main,
res:onezero, and the examples ex:parity, ex:complement, ex:halving, ex:sylow, ex:cube, ex:ruleP, ex:ruleR, ex:inertia,
ex:tomosq (each settles a case with a Lean theorem in cases.tsv). The opening says "Every statement of this paper that a
case or a set rests on is a theorem of the library", which the missing rows do not contradict, but §1 says "the appendix
maps every statement". Remarks backed by Lean (rem:parity, rem:halving, rem:ramified, rem:ma-noncyclic, rem:mcfarland's
integer form) have no rows. WP1.2/WP1.6 App. A moves (Baumert's method; C86 from thm:exempt to prop:ruleT) not done:
`not_hasSDS_sc_exempt` still sits under thm:exempt.

## Appendix B (technical.tex with the holding file moved-to-appB.tex)

App. B statements are certificate templates; nearly all are "L + P" (Lean name in App. A, proof in text, all names
resolve). Only exceptions and non-L items are listed.

| Location | Claim | Class | Support | Issue |
|---|---|---|---|---|
| thm:planar (B.1) | planar zero sets excluded under a multiplier and sigma | L + P | `IsSDS.false_of_planarZeros` | source comment: Lean takes gcd(v, d-1) = 1 as a hypothesis (derivable; harmless) |
| rem:planar (B.2) | "proved on paper": the general form for planar sets; Hall's and Mann's counting (Baumert Thm 4.3); published results differ | P + C | hall47: **secondary only** (R102); baumert Thm 4.3, Cor 4.4 read (R102 report); wilbrink secondary; pott §5.2 (R102 report, R33) | a "proved on paper" remark **not on list L** |
| l.(appB)27-31 | \lrows{PlanarZerosRows}; all v = 343, d = 19; excluded first by ProofXiv B Cor 2 | L + C | R118 (ProofXiv B Cor 2) | - |
| thm:pdsconverse (B.3) | E symmetric and a PDS | L + P | `FullWeight.e_neg`, `FullWeight.e_add_N` | - |
| rem:pdsconverse (B.4) | "proved on paper": P = G - [0] - E is also a PDS; D = P - (G - P - [0]); Paley (7,6,-1) E skew | P + S | proof sketch | a "proved on paper" remark **not on list L** |
| cor:fullweight (B.5) | parity count on E | L + P | `not_hasSDS_of_d2` | - |
| l.(appB)77-81 | also follows from AJMP Thm 1.1 (Paley type or (243,22,1,2)); settles \lrows{FullWeightRows} | C | ajmp Thm 1.1: record only in claims/C68.md (no review line) | weak read record |
| rem:defect (B.6) | coset defects; "proved on paper"; for lambda = 0, c = 1 Arasu-Ma Thm 3.1; identity in He-Wu (4.2)-(4.3), Gordon Lemma 5.2 | P + C | R96 s4 (He-Wu identity; Arasu-Ma Thm 3.1 CW case) | on list L; used by thm:block's proof (so a Lean-checked count rests on it only through thm:defect, which is L) |
| Ma tower paragraph | repeating thm:ma up the tower settles Z64 (`MaTowerCert.not_hasSDS`); test ours | L | MaTower.lean | WP1.7: no label, no App. A row yet |
| thm:block (B.7) | block structure at n = p^(2a) | L + P | `FibreBlock.IsSDS.block_cls` (with `CycloFacts` hypothesis discharged by `General.cycloFacts_pow`) | - |
| l.(appB)128-133 | divisibility is Ma's; blocks ours; for DS excluded by Turyn's exponent bound (Lander Thm 4.33) | C | lander Thm 4.33 (R96 s1, n03) | - |
| rem:leungschmidtAB (B.8) | Thms A, B stated; consequences: Thm B shape gives thm:inertia; "on Z_(p^2 w) ... p^2 does not divide F(p^2 w, n), and Theorem A makes a translate constant" | C + P | leung-schmidt read (authors' version; Def 2.6 in R102 report) | the derivation "p^2 does not divide F(p^2 w, n)" is P, unlisted, used only as motivation (Lean proves thm:confinement by Kronecker descent) |
| eq:pcount | sum identity | P (inline) | as in prop:ruleq | - |
| thm:confinement (B.9) | p(p-1) n <= (u/p)(p^2-1) | L + P | `Confinement.mul_le_of_confined` | - |
| prop:splitsearch (B.10) | W properties; the Z140 example (multipliers 11, 71; 71x = x + 70 on odd x; psi(b,a) = 20b + 28a) | L + P | `IndexQSplit.*`, `IndexQRows.not_hasSDS_z140`; my check of the example's arithmetic agrees; credit ours (credit-checks-log 2, R96 n07, R105 F7) | - |
| thm:dichotomy (B.11) | centre dichotomy | L + P | `CentreDichotomy.*` | - |
| thm:twotorsion (B.12), prop:exp27 (B.13) | (256,246,182); (243,242,161) in exponent 9, 27 | L + P | App. A | prop:exp27's credit line cites AJMP Thm 1.1 (C68 claim record only) and BvLS |
| prop:marked (B.14) | marked counts by LP duality; Z16 + Z38; ours | L + P | `not_hasSDS_of_marked` | WP1.5 sentence (N27692, integer form) not written |
| ex:n464 (B.15) | (54,46,10) via halving; exhaustive pair search checked by Lean | L | `n464_not_hasSDS`, PairRows | - |
| thm:edge, cor:edgeblocks (B.16-17) | edge splitting; "we found nothing like them in print" | L + P + credit | App. A | negative-search claim; record R96? not traced |
| thm:rulee (B.18) | rule E; "nowhere in print"; method of Ma-Schmidt | L + P + C | ma-schmidt (R96 n04) | - |
| thm:defect, prop:blockB/M/Z/quot (B.19-23) | coset-type weights; four block arguments; ours | L + P | App. A | - |
| rem:sc2 (B.24) | "proved on paper": one active slice per direction at n = 4^e | **L (mismatch)** + C | `TwoPowerSlices.one_active`, `TwoPowerRing.two_pow_dvd_of_negacyclic` (both imported); turyn Lemma 6, Thm 8 (R114, R96 n02) | WP1.14: Lean has the pieces; make it a numbered statement if they match, take it off list L |
| l.268-274 | fixed-subgroup congruences (cf. Gordon 2020 Lemma 1); \lrows{FixedSubgroupRows} | L + C | FixedSubgroup.lean; gordon20 (R114) | unnumbered criterion without its Lean name printed (C66) |
| prop:fibreres, prop:crosslink, prop:orbitfibres (B.25-27) | templates; DS/WM mechanisms in Tan Thms 4.6/4.10, AGZ §2-4, Gordon §5 | L + P + C | R108 (wording FLAWED, fixed) | - |
| thm:periodpair (B.28) | quadratic period pair; "goes back to Mann (see Baumert)"; two tests ours; Z58 | L + P + C | `PeriodPair.not_hasSDS_pair`; baumert | Mann via Baumert (secondary, said) |
| prop:levels, thm:intchannel (B.29-30) | levels; integer channels; bound and sign step ours | L + P | App. A | - |
| thm:z3z3 (B.31) | coset counts on Z3^2; moment and box from He-Wu Lemma 4.1 | L + P + C | R100 | - |
| prop:ownership, prop:ruleD (B.32-33) | ownership; rule D (ingredients Turyn, Ma, ILS) | L + P | R108 (ownership SURVIVES) | - |
| prop:ruleT (B.34) | rule T; multiplier is Tan Thm 3.4; Z87 | L + P + C | tan Thm 3.4 | WP1.6 sentence (C86 exemption) not written |
| prop:join2/4/8, halvedjoin, oddfibre (B.35-39) | the five joins; Tan 2026 Thm 4.3, 3.1; Schmidt-Smith Lemma 6.2; ALMNR Type II construction | L + P + C | tan26 (R95, R96 n06, R117); schmidt-smith (R102); almnr: no specific read record | ALMNR (weight-16 CW paper) not traced to a review |
| prop:twoadic (B.40) | channels over a 2-group; "happens once abs(U) exceeds a bound ..., which we observe but do not prove" | L + P + observation | `TwoAdicJoin.*` | the observation is explicitly marked as unproved: fine |
| prop:spike (B.41) | spike rule; "the second McFarland's theorem [Tan, Thm. 3.4]" | L + P + C | `SpikeRule.even_of_spike` | citation slip: McFarland's theorem is Tan Result 3.2 (as in thm:mcfarland); Tan Thm 3.4 is the channel theorem |
| prop:modqsplit (B.42) | mod-q split, three closings (Fincke-Pohst verified); ours | L + P | App. A | - |

## Appendix C (data.tex)

| Location | Claim | Class | Support | Issue |
|---|---|---|---|---|
| §C.1 | one engine; a search with no surviving leaf is a proof, its tree the certificate; slices | L (by design) + P | §10 | WP1.2 (Baumert's method paragraph), WP1.3 (contraction then lift, credit Gordon 2023 §5 / AGZ Algorithm 1, Masselot first) not written; "Small cases" row of tab:tests has no credit yet |
| tab:tests | criterion to finite test map | pointer | - | - |
| §C.2, tab:triples | the parameter triples of our sets | X | existence.py | frame: 163 vs 162 triples (WP1.21) - now a macro |

## Appendix D (reach.tex)

Only `\input{build/reach}` (overview.py): reach per criterion, "computed" (§9.2 says so). Its validity is that of the
reach scan (partial prefixes for some rules; see the note before §4).

## Summary

### 1. U items (unsupported), most important first

1. **§11 item 2, "We know no later progress (searched 28 and 30 November 2026)"** on LMS's first p = 2 family:
   contradicted by our own R114 F8 (Gordon 2020 §4 excludes the lambda = 2 members in cyclic groups for t <= 15). Fix:
   cite gordon20 §4 as WP1.15 decided (and recheck LMS Thm 1.3's two families, R94 F7).
2. **"Only this criterion excludes it" / "smallest case that only X excludes" claims, unlabelled** (ex:parity (11,9,4),
   ex:complement (9,8,1), ex:halving (72,48,12), ex:sylow (275,126,1) "smallest", ex:cube (81,20,1), ex:ruleP
   (35,15,1), ex:ruleR (69,64,25), ex:inertia "every case ... also excluded by another"). Support is the reach scan,
   not a recorded Experiment, and partial for rule T, C91 with signs, the halving orbit search, and missing for rule Q's
   variants. Fix: label "(computed, not checked in Lean)" once in §9.2 and refer to it, or record the reach scan as an
   Experiment; check each example against the prefixes it needs.
3. **§9.2 "rules out none of the \tableExists{} (650) cases that have a set"**: the validation ran on 646 `exists` rows
   (reach-scan report, 2026-11-27); the four Z110 sets were open then. Fix: rerun the tests on N14598-N14600, N14602, or
   print 646.
4. **§9.4 l.358-359 "on these cases [Ma's congruences] have solutions, and so do the conditions built on them"**:
   a computed claim with no label and no named computation. Fix: label and point to typology.py, or cut.
5. **§3 "the parity argument is Eades' proof as given by Seberry"**: no citation, no record. Fix: cite the Seberry
   source (or cut the attribution).
6. **thm:cube "sharp: the Paley sets of GF(27) and GF(243) attain it"**: unprinted check (I verified both: w = 1, r = 3;
   w = 2, r = 5). Fix: add the two numbers (then P).
7. **§10 l.118-119 "the twin prime power difference set" (99,49,24)**: standard but uncited. Fix: cite (BJL or Stanton-
   Sprott).
8. **§9.5 "follows from the nonexistence of a CW(65,25) [Arasu 1998 Thm 4] by halving"**: the step is not halving
   (195 is odd); it is the division of the Z65 contraction by 2 (Result thm:descent with m = 2). Fix the word.
9. **§9.2 cost statements** ("the orbit searches ... cost the most", "cheap to expensive"): judgment without timing
   data. Fix: soften to "in our experience" or cite build_times.
10. Footnote level: §5 opening's rule P summary drops the hypotheses p not dividing w, p exactly dividing n; prop:spike
    cites "McFarland's theorem [Tan, Thm 3.4]" (Tan's McFarland is Result 3.2); intro bullet 2 points to thm:slice
    instead of cor:ruleP; §1 and §10 "each criterion proved once for every finite abelian group" (App. B has per-group
    criteria).

### 2. P items (proved on paper by us, not in Lean), reconciled with list L

Ranked by "should get into Lean before release". Effort: from the records where they give one, else my estimate
(marked "est.").

| Rank | Item | On list L? | Carries counts or a headline? | Lean effort |
|---|---|---|---|---|
| 1 | rem:c7c49 (no SDS with n = 196 on Z7 x Z49) | not on L (separate C112) | 7 open cases (not counted now); would also give the v = 343 twins (WP1.9) | C112: 1,200-2,000 lines, 3-6 days (R116 plan) |
| 2 | rem:localglobal (a) (pairs add a kill only if K1 cap K2 = 0, K1 + K2 != G) | yes | no count; underlies a §9.4 explanatory claim and \openNoPairGroups{} | est. 1 day (finite group lattice argument) |
| 3 | rem:sliceh (slice lemma over Z[zeta_h]) | yes | no count; a remark | est. 2-3 days (generalize SliceLemma to Z[zeta_h]-valued a, prime ideals) |
| 4 | rem:defect (coset defects) | yes | indirectly: thm:block's printed proof uses it, but thm:block and thm:defect are Lean (MaCosetCounts has the arithmetic steps `defect_step`, `defect_le`) | est. half a day; check first whether the identity already sits inside `IsSDS.false_of_cosetWeights` |
| 5 | rem:planar (general form for planar sets) | **no** | no (thm:planar is Lean) | est. half a day (it is thm:planar's proof without D) |
| 6 | rem:pdsconverse (P is a PDS; D is HRS's set) | **no** | no | est. half a day |
| 7 | rem:smallexp ("number is N a(0)"; n square) | **no** | no; the n-square part is already Lean (`General.exists_sq_of_two_quot`) | est. hours |
| 8 | rem:leungschmidtAB derivation (p^2 not dividing F(p^2 w, n) on Z_(p^2 w)) | **no** | no (thm:confinement is Lean by Kronecker descent) | not needed; mark it as motivation |
| 9 | prop:maedge's cyclic-Sylow corollary (p divides lambda) | **no** | no own count | est. hours (specialization) |
| 10 | §11 item 2's argument (even fibres empty the LMS family) | **no** | no | est. hours |
| 11 | §2.4 principle, eq:complement, inline arguments (v even forces lambda even; rem:ma-noncyclic's D = 3X1 + PX2 argument; rem:exempt's parity) | n/a | no | not needed (short, or used by Lean theorems already) |

Items on list L that are **now in Lean** and should come off it (and their remarks become Lean-backed statements):
rem:fold (`HasDS.hasSDS_fold`), rem:parity equality case (PlanarZeros), rem:halving k', lambda' (HalvingParams), the
Ma-Schmidt decomposition (`Tests.MaNonCyclic.sds981_eq_subgroup_sum`), the signed Johnsen condition
(prop:johnsensigned, done), rem:ramified (done, names printed), |N|^2 >= n (cor:transferbound, done), rem:skewpds
(prop:skewpds, done), rem:sc2 (`TwoPowerSlices.one_active`, `TwoPowerRing.two_pow_dvd_of_negacyclic`, WP1.14 check).
List L thus reduces to: C111 (a), rem:sliceh, rem:defect (plus rem:sc2 if WP1.14's check fails). The unlisted P remarks
(rem:planar, rem:pdsconverse, rem:smallexp, rem:leungschmidtAB's derivation) should be added to list L or reworded.

No P item carries a counted case or a headline claim: every counted case rests on a Lean theorem (mechanical check of
all 19,124 names in cases.tsv). The P items that matter for counts are the uncounted C112 rows.

### 3. C items with no record that the source was read for that claim

| Source | Where cited | Record |
|---|---|---|
| Ebert 1985 "[Thm. 3 and §5]" | ex:twins (ovoid partition of PG(3,3)) | R115: only the abstract; attribution via a Heimbeck 1998 snippet. A theorem number printed for an unread paper |
| BJL Lemma VI.5.4 | lem:contraction (cf.), prop:ruleq identity | R100: "BJL not opened" (known via Gordon Lemma 5.2) |
| BJL Cor. VI.5.13 | §9.5 DS(4606) multiplier step | no record (Result thm:contracted / Lander Thm 5.6 covers it) |
| McFarland 1989 | §7 "congruence of parallel line sums" | R96 n04: paywalled, not read |
| McFarland 1990 (mcfarland90) | thm:descent, rem:descent | R96 n04: "McFarland, JCTA 54 (1990)" blocked; known via Miller §3 |
| McFarland thesis 1970 | thm:mcfarland, rem:mcfarland, thm:partial | via Gordon Thm 5.1 and Lander (R100); thesis not opened |
| McFarland-Rice 1978 | rem:mcfarland (cf.) | no record |
| McFarland-Ma 1990 | after prop:johnsensigned | bib unverified (frame), no record |
| Ma thesis 1985, Lemma 5.2 | thm:ma, rem:ma-general, rem:ma-noncyclic, thm:block | via Tan Result 2.7 and Schmidt (secondary) |
| Arasu-Ma 1998 Lemma 1 | thm:kronecker | as quoted by Leung-Schmidt Result 2.5 (credit-checks-log 3) |
| Arasu-Ma 2001 JSPI Thm 2 | §6 forced zeros | via Miller (R111); bib unverified |
| Wilbrink 1985, Arasu 1987 | thm:wilbrink, §5, rem:planar | R102: secondary only |
| Hall 1947 | rem:planar | R102: secondary only |
| Arasu-Xiang 1995 | thm:exempt, thm:ruleR comparison, §6 | R102: secondary only |
| Davis-Jedwab 1997, Dillon 1985 | thm:transfer header, §8.1, §8.5 ("Dillon's trick") | not opened; the text says so |
| ALMNR 2006 Thm 2.3 | thm:doubling | not opened; the text says so (quoted from AKKS) |
| ALMNR (weight 16) "Type II" | prop:oddfibre | no specific record |
| Dissett 2000, Kohnert 2007 | rem:nl (m = 5, 6 found by computer) | frame: "not obtained"; bib dissett "title to verify" |
| Polhill 2008, Jedwab-Li 2021 | rem:nl ("see also") | read for R113 via secondary data; bib title/article number unverified |
| Geramita-Geramita-Wallis | §3, §9.5 (via "see Wallis-Whiteman §2") | secondary (said) |
| Mann (via Baumert) | thm:periodpair | secondary (said) |
| ProofXiv A Prop 4.2, 4.5, 4.6, 5.1, Thm 3.1; ProofXiv B Thm 1 | §3, §8, §9.3 | R118 read both papers; no record line per locator (weak, not absent) |
| Gordon 2026 (gordon-26) | §9.3 | personal communication, not a readable source |
| AJMP Thm 1.1 | App. B (cor:fullweight, prop:exp27) | only in claims/C68.md, no review line |
| Leung-Ma-Schmidt 2010 Thm 1.3 | §9.5, §11 | R114 read the preprint; journal data unverified |
| FLSS 2014 | prop:maedge | preprint read (R111, credit-checks-log 1); journal numbering not seen |
| acprk/butson-hadamard-prime-once | rem:sliceh footnote | URL only, "not yet reviewed" (said) |

### 4. Mismatches

Labels vs support:
- §9.4 label **E** on 553 cases: the text defines E strictly (complete, exact, reviewed reductions), but per-case support
  is `data/open/searches.tsv`, a script's classification of search records whose engine kinds "come from their reviews;
  a per-node audit was not redone"; the biggest source ("check", 533 records) is not traced to a review or Experiment,
  and searches after 2026-11-23 are not parsed. Only E1/E7 are recorded exhaustions.
- §10 "the recorded computations behind the claims labelled as computed (experiments E20, E21, E23-E25)": most
  computed claims (existence.py counts, noloss, sieve and reach, searches.tsv, R101's PDS search, the twins' integer
  program, worked.py) are scripts, not Experiments.
- §9.2 "none of the 650" vs a validation on 646 (item U3).
- rem:ma-noncyclic's 445-case count: labelled "computed", backed only by `data/noloss/noloss.py`.
- §8 transfer counts 330 and 116: labelled computed; constants typed from R111 into existence.py, not recomputed.

"Not in Lean" / "proved on paper" vs Lean:
- rem:fold (§2): "proved on paper ... This is not in Lean"; Lean `HasDS.hasSDS_fold` (and §9.5 cites it).
- §2.4 end: the (9,8,-1) decomposition "a direct computation, proved on paper"; Lean
  `Tests.MaNonCyclic.sds981_eq_subgroup_sum` (and §4 cites it).
- rem:sc2 (App. B): "proved on paper"; Lean `TwoPowerSlices.one_active`, `TwoPowerRing.two_pow_dvd_of_negacyclic`.
- rem:smallexp: "proved on paper" incl. "n is a square, which Lean takes as a hypothesis"; Lean proves it as
  `General.exists_sq_of_two_quot` (used by thm:sylow).
- rem:parity, rem:halving: Lean-backed but unlabelled and absent from App. A (not a false label, a missing one).

Numbered statements vs what Lean proves (for the refuter):
- prop:divided part 1: source comment says Lean states p^2 (sum Z)^2 = k + lambda(v - 1), not p sum Z = s.
- thm:lineblocks: Lean takes the maps psi_L and the inversion identity as hypotheses (said in the text after it).
- thm:planar: Lean has gcd(v, d - 1) = 1 as an extra (derivable) hypothesis.

Numbered statements with no Lean name in App. A: thm:main, res:onezero (Lean `IsSDS.sum_eq_zero_or`, named in text),
and the examples ex:parity, ex:complement, ex:halving, ex:sylow, ex:cube, ex:ruleP, ex:ruleR, ex:inertia, ex:tomosq
(all have per-case Lean theorems in cases.tsv).

Counts printed as hard numbers instead of macros: none found in the statements and prose audited; all counts are macros
(the frame's C95 "20" is gone). The arithmetic inside examples (e.g. 110 <= 106, s = 48) is derived, not counted.

### 5. Counts per class

302 table rows (one row may carry several classes): L 163, C 132, P 94, X 56, S 33, U 10 (above; one row tagged U, the
rest found as issues on L/C/X rows), "not in Lean"/"on paper" mismatches 5, unlabelled computed claims 10 (U2 + U4).
Lean names: 352 distinct names in the text, all resolve to imported declarations; 19,124 case theorems, all resolve.

### WP1 additions decided but not yet written, with their intended class

| WP | Addition | Intended class |
|---|---|---|
| 1.1 | C42 Proposition in App. B (mod-4 form; twists Turyn/Iiams/Tan) | L + C |
| 1.2 | Baumert's method paragraph in App. C; App. A entry; §6 pointer | L (`not_hasSDS_of_cycSearch`) + C (Baumert) |
| 1.3 | "contraction, then lift" paragraph in App. C (Gordon 2023 §5, AGZ Algorithm 1; Masselot first) | L (`not_hasSDS_of_lift`) + C |
| 1.4 | C45 Example after C42 (Turyn Lemma 3 + twist) | L (`not_hasSDS_90_18_2`, `_90_72_8`) + C |
| 1.5 | prop:marked sentence on N27692, integer form | L (`MarkedCountsInt.not_hasSDS_of_counts`) |
| 1.6 | prop:ruleT sentence on the exemption (Gordon-Schmidt Thm 3.1 (9)(ii), Tan Thm 3.4) | L (`KroneckerExempt.not_hasSDS_sc_exempt`) + C |
| 1.7 | label the Ma tower sentence; tab:reach cites it | L (`MaTowerCert.not_hasSDS`) |
| 1.8 | O35/O36 series remark (Singer projection) | C ("proved in Gordon") if his source states it, else X (fit to data) |
| 1.9 | v = 343 twins clause in rem:c7c49 | P (on paper, not counted) |
| 1.10 | 49 thm:pds targets | nothing until WP2.9 |
| 1.11 | E6 clause (octic classes, q <= 10^5) and beyond-table sets | X (E6) + C after credit check |
| 1.12 | existence frontier sentence in §9.4 | X (macro from opencases.py) |
| 1.13 | six negative results (plain contraction 0 of 3,428; tomography on Z_(p^a) x Z_p 0 of 609; field descent at p = 2 needs 8 \| d; mod-q split limits; sharpness p^j = 2c; doubling non-reach) | X (computed labels) and P (8 \| d, sharpness) |
| 1.14 | rem:fold and §2.4 to their Lean names; rem:sc2 check | L |
| 1.15 | §11 Lander: Gordon 2020; both LMS families | C |
| 1.16 | §6 careful McFarland M-function sentence (signed form open) | C (R109 F5) + open problem |
| 1.17 | §9.5 partial-scan clause (counts are lower bounds) | X (label) |
| 1.18 | Christian-Shader credit at the planar-zeros equality | C |
| 1.19 | App. B (27,14,5) credit to Masselot | C |
| 1.20 | N51446, N53236 exhaustive re-run as an Experiment, label E | X (E, if confirmed) |
| 1.21 | refuter batch (Wilbrink proof, C95, ex:ruleR, rule P count, 276/278, lineblocks forward reference, 162 triples) | review (no new class) |
| 4.4 | Hall wording in §1, §6 | L (our size-condition forms) + C (Johnson, informal) |
| 4.5 | slice lemma credit wording (4ndrxxs diagonal case first) | C |
| 4.6 | RDS(469, n, 208, lambda) sentence | L if the RDS fold is in Lean, else P |
| 4.7 | F15 sentence closing 9.2's guide | P (heuristic; mark as such) |
| 4.10b | DDG side result sentence in §9.5 | X (after experiment + refuter) |
