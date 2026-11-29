# Quick inventory rows (2026-11-29)

Columns: ID | short | origin | rel. to classical | evidence | role | P2 | note
Origin: DS = classical difference-set lit.; CW = weighing-matrix lit.; SDS = He–Wu/Gordon; ours.
Rel: same / changed / fails(cex) / none (no classical counterpart).
P2: yes unless noted (user: C6, C23, C103–C107 never named in P2).

## Claims

| ID | short | origin | rel | evid | role | P2 | note |
|---|---|---|---|---|---|---|---|
| C1 | square condition | SDS (Gordon L1.1) | same | Lean | struct | yes | basic |
| C2 | translate/negate | folklore | same | Lean | struct | yes | basic |
| C3 | contraction | SDS (He–Wu L4.1) / DS | same | Lean | struct | yes | basic tool |
| C4 | coset abs-sum, parity | SDS (He–Wu L4.1) | same | Lean | struct | yes | basic |
| C5 | Turyn self-conj on quotient | DS (Turyn, Lander) | same | Lean | crit | yes | 3,858 rows |
| C6 | SC++ residue+moments | ours on Turyn | same+search | paper (superseded) | crit | NO | superseded by C13/C14 |
| C7 | marked counts per coset (LP) | SDS counts + ours | none (SDS-specific mix) | Lean | crit | yes | 236+1 rows |
| C8 | support parity d(d-1)≥v-1 | CW (Wallis–Whiteman) | changed (λ even, not 0) | Lean | crit | yes | 377 rows |
| C9 | McFarland multiplier thm, fixed translate | DS (McFarland, Lander) | same (Z[G] form) | Lean (Witt) | crit | yes | 1,620+2,603 rows w/ orbit exhaust |
| C10 | multiplier-fixed coset sums | DS (Lander contracted MT) | same | Lean | crit | yes | 716 rows |
| C11 | PDS λ'−μ=2 ⇒ SDS | ours (implicit He–Wu) | none | Lean | constr | yes | 7 rows |
| C12 | NL family all m | lit (Calderbank–Kantor..Kohnert) | — | open | constr | yes (problem) | open from m=7 |
| C13 | moments test | DS (Turyn arithmetic) | same, ours as row rule | Lean | crit | yes | 2,213 rows |
| C14 | box bound | ours on Turyn | same-ish | Lean | crit | yes | 1,387; unique reach 0 |
| C15 | MT squarefree, elementary | DS (Hall/McFarland) | same | Lean | crit | yes | |
| C16 | C10 squarefree | DS (Lander) | same | Lean | crit | yes | |
| C17 | real chars on C2^r quotient | SDS (He–Wu T4.2 r=1) extended | same (extends He–Wu) | Lean | crit | yes | 213 rows; inside C22 |
| C18 | RDS minus subgroup, q=(n+1)^2 | ours on Bose RDS | none | Lean (conditional) | constr | yes | explains 3 Gordon sporadics; N24177 |
| C19 | Gaussian chars exp-4 quotient | ours (char sums) | same idea | Lean | crit | yes | 297 rows |
| C20 | Eisenstein chars exp-3 quotient | ours/Turyn ramified | same idea | Lean | crit | yes | 144 rows; big unique reach (4,491 per F12) |
| C21 | Ma's lemma, mixed quotient C_{p^j}×K | DS/CW (Ma 1985, Pott; Tan for CW) | same (cyclic Sylow needed; no-loss form FAILS, F4) | Lean (650 lines) | crit | yes | 1,457 rows |
| C22 | Sylow trace p^min(t,ceil e/2)|s; p=2 equality | ours on Turyn/He–Wu | none in print (half-step, p=2 equality) | Lean | crit | yes | 222 rows; contains C17 |
| C23 | composite modulus CRT | DS (Turyn T6) | same | Lean | crit | NO | 132 rows |
| C24 | mod-q vanishing ψ(D)ψ(D^-1)=0 | DS (standard; Pott) | same | Lean | struct | yes | engine for C47/55/62 |
| C25 | self-conj primes enlarge multiplier grp | DS (Gordon–Schmidt T3.1, Arasu–Xiang) | same (new in SDS form) | Lean | crit | yes | 26 rows |
| C26 | Ma at edge: halving, mod-8 parity | CW (Schmidt–Smith halving) + ours (general c) | changed (λ≠0; general c) | Lean | crit+struct | yes | 271 rows; halving structure |
| C27 | field descent w/o ramification via multipliers | DS (Schmidt) improved | changed (stronger than Schmidt for gcd(m,n)=1) | Lean | crit | yes | 259 rows |
| C28 | even contraction any c | ours on Ma | changed | Lean | crit | yes | 7 rows |
| C29 | Ma × self-conj modulus | DS (Turyn T6, Lander) | same | Lean | crit | yes | 11 rows; gives CW(195,100) |
| C30 | signed combos of RDS (4 families) | ours (He–Wu T5.6 is shape 1) | none | Lean | constr | yes | 19 sets; 2 Gordon members |
| C31 | no CW(195,100) | CW (AGZ open entry) | — (application of Turyn T6) | Lean | comp/app | yes | method not new (Turyn T6 on Z65) |
| C32 | Schmidt field descent one step | DS (Schmidt LNM 1797) | same | Lean | crit | yes | 60 rows |
| C33 | Ma at edge: p ∣ λc (cyclic Sylow p^j≥p², p²∣n ⇒ p∣λ) | ours (Ma + FLSS G/P step) | none for DS (λ = trivial there?); SDS-specific | Lean | crit | yes | 151 rows; elegant short statement |
| C34 | divided contraction W/p below Ma quotient | ours on Ma (Tan R2.7) | changed (new object) | Lean | crit | yes | 22 rows; unique reach 2,135 (F12, with C36/38/39) |
| C35 | Schmidt field descent chains | DS (Schmidt) | same | Lean | crit | yes | 66 rows |
| C36 | divided contraction 2 levels (W/p²) | DS (layered Ma, Ma–Schmidt L2.3) + ours | changed | Lean | crit | yes | 32/42 rows |
| C37 | T-side of halving (Z,T disjoint SDSs); N464 | CW (Schmidt–Smith L6.2) | changed (λ≠0) | Lean | struct+crit | yes | 1 row |
| C38 | divided vector + Turyn residue | CW (AGZ) + ours | changed | Lean | crit | yes | 14–15 rows |
| C39 | value counts of divided vector | CW (AGZ count test) | same on new object | Lean | crit | yes | 52 rows |
| C40 | line tomography Z_p² (ILS sieve) | DS (Iiams–Liebler–Smith) | same | Lean | crit | yes | 9 rows; "first global argument" |
| C41 | tomography on Z_p² quotient | DS (ILS) | same | Lean | crit | yes | 158 rows |
| C42 | Klein tomography mod 4 on Z2²×K | DS (Iiams Z2² collapse, Turyn) | changed (mod-4 form ours) | Lean | crit | yes | 67 rows |
| C43 | hyperplane tomography Z_p^r | DS (ILS higher rank) | same | Lean | crit | yes | 42 rows |
| C44 | tomography n = p² ⇒ p ∣ q+1 | DS (Turyn L3, T12) + ours | changed | Lean | crit | yes | 15 rows |
| C45 | Z2 twist of self-conj quotient: N1575, N1593 | ours on Turyn | — | Lean | crit (2 rows) | yes | 2 rows |
| C46 | coset-type counts on Ma quotient (LP) | DS (Arasu–Ma 2001 T3.1) + ours | changed (c>1, LP) | Lean | crit | yes | 77 rows; unique 1,008 |
| C47 | mod-q split, exact relations | DS (Turyn L3; duadic) + ours | same + certificate | Lean | crit/comp | yes | 1 row |
| C48 | complement positivity 1−D | ours (as far as searched) | none (DS needs no complement trick) | Lean | crit | yes | 65 rows; key "positivity costs μ'" |
| C49 | no (256,246,182) on 2-rank≥4 | ours | — | Lean | crit | yes | 5 rows |
| C50 | partial multiplier thm on quotient (MF) | DS (McFarland, Arasu–Xiang) | changed (complement bound needed) | Lean | crit | yes | 8–10 rows |
| C51 | Kronecker descent, ramified prime quotient | DS (Arasu–Ma 1998 L1) | same | Lean | crit | yes | 9 rows |
| C52 | spectral decision on cyclic grp, kernel search | DS (Baumert/Turyn spectral) | same + certificate | Lean | crit/comp | yes | 11 rows |
| C53 | Tan channels order 2 | CW/SDS (Tan 2018 T3.4) | same | Lean | crit | yes | 21 rows |
| C54 | rigid image on self-conj quotient n=q², lift | CW (AGZ λ=0) | changed (λ>0) | Lean | crit | yes | 12 rows |
| C55 | mod-q split on quotient + lattice enum | DS (Turyn) + ours | same + cert | Lean | crit/comp | yes | 41–44 rows |
| C56 | inertia: no integer f on Z_pe, autocorr p[g=0]+μ | DS (Leung–Schmidt T B; Lander conj at prime order) | changed (integer f; new at n=p) | Lean | crit | yes | 44 rows; F6 |
| C57 | one-block rigidity from Ma; rules B, M1, Z2 | ours (Ma divisibility) | none in print | Lean | struct+crit | yes | 13 rows |
| C58 | self-conj value model, joint image on non-cyclic Q | DS/CW (Turyn, AGZ P3.2) | same + search | Lean | crit | yes | 1 row (+12 unbuilt) |
| C59 | Wilbrink at 2: n≡2 mod 4 ⇒ k=(v±1)/2 | DS (Wilbrink 1985, Arasu 1987) | same in SDS (Teichmüller proof ours) | Lean | crit | yes | 14 rows; unique 1,569 |
| C60 | planar zeros + order-3 mult ⇒ none | ours (R102; first draft false, cex {0,1,3,9}⊂Z13) | none | Lean | crit | yes | 3 rows |
| C61 | block program on quotient mod 2^(a+2), exact cover | ours | none | Lean | crit | yes | 11 rows |
| C62 | mod-q split on orbits + lattice closing | CW (Tan 2026 T4.2, λ=0) + ours | changed (λ≠0) | Lean | crit/comp | yes | 45 rows |
| C63 | Ma tower as value lists | ours on Ma | none | Lean | crit | yes | 2 rows |
| C64 | S8 line blocks Z_q²×V: k = q²+|V|t²±2t | ours | none | Lean | crit (closed form) | yes | 75 rows |
| C65 | Second Multiplier Thm on G−D + Walsh squeeze | DS (Hall/Menon 2nd MT) | changed (needs complement; cost μ') | Lean | crit | yes | 11 rows; F3 |
| C66 | Fix(t) congruences | DS (orbit counting) + ours | changed | Lean | crit | yes | 89–99 rows |
| C67 | orbit fibres on rigid image | CW (AGZ λ=0) | changed (λ≠0) | Lean | crit | yes | 160 rows |
| C68 | edge splitting non-cyclic Sylow 2 (A); k=v−1 ⇒ minus set PDS (D) | ours (A); D converse ours + AJMP | none (A); changed (D) | Lean | struct+crit | yes | 33+6 rows; D3 sporadic (243,22,1,2) excluded: ours |
| C69 | slice lemma p ∥ n; rule P (m+2 ≤ p ⇒ none) | ours (not in Lander §4.6) | none | Lean | crit+struct | yes | 28 rows; reach 704/unique 437; F5 |
| C70 | S8' coset counts Z3² Sylow, 9∥n | ours | none | Lean | crit | yes | 7 rows |
| C71 | rule W slice weights | ours | none | Lean | crit | yes | 39 rows |
| C72 | confinement ZMod(p²w) bound | DS (Leung–Schmidt T A) + ours bound | changed | Lean | crit | yes | 25 rows |
| C73 | ramified multiplier theorem p ∥ n (rule R) | ours (Lander T5.4/Arasu–Xiang don't apply) | none / stronger than classical on its hyp. | Lean | crit (multiplier thm) | yes | 34 rows; F5 |
| C74 | halving below cyclic quotient; Klein join | CW (Arasu 98, Schmidt–Smith λ=0,c=1) + ours | changed (λ≠0, c>1) | Lean | crit | yes | 17+23 rows |
| C75 | coset ownership pigeonhole | DS (McFarland 89 line congr.) + ours | changed | Lean | crit | yes | 6–8 rows |
| C76 | integer channels ZMod(pw) n ≤ 4w | DS (Leung–Schmidt T B) + ours sign step | changed | Lean | crit | yes | 3 rows |
| C77 | Tan Thm 3.4 channel form prime order | CW/SDS (Tan 2018) | same | Lean | struct | yes | engine |
| C78 | orbit fibres on enumerated image chain | CW (AGZ λ=0), Gordon §5 | changed | Lean | crit | yes | 153–191 rows |
| C79 | rule T dead triples | ours on Tan | none | Lean | crit | yes | 32 rows |
| C80 | 2-adic channel joins U×Z_r | ours | none | Lean | crit | yes | 48 rows |
| C81 | cross-link on Fix(t) | CW (Tan, AGZ λ=0) + ours | changed | Lean | crit | yes | 18 rows |
| C82 | Tan Thm 3.4 prime-power channel order | CW/SDS (Tan 2018; Tan 2026 T5.4) | same | Lean | crit | yes | 2 rows |
| C83 | rule T on any Z_p×Z_r | ours on Tan | none | Lean | crit | yes | 16 rows |
| C84 | centre dichotomy Z_p×Z_r | ours | none | Lean | crit | yes | 6–7 rows |
| C85 | rule D line signs | ours | none | Lean | crit | yes | 7 rows |
| C86 | Kronecker step with self-conj primes exempt | DS (Gordon–Schmidt T3.1 proof) | same | Lean | struct | yes | 2–4 rows |
| C87 | partial multipliers on G | DS (McFarland, LMS 2014) | same | Lean | crit | yes | 18–21 rows |
| C88 | Arasu–Ma 2001 in SDS form | CW (Arasu–Ma 2001 λ=0) | changed (λ≠0 count) | Lean | crit | yes | 6 rows |
| C89 | rule E even contraction Z2²×V rigid | ours on Ma/Turyn | none | Lean | crit | yes | 21–25 rows |
| C90 | order-8 join Z2³ | ours | none | Lean | crit | yes | 13–23 rows |
| C91 | rule Q pair count over subgroup | DS (Arasu 89, Gordon 2020 orbit counts) + ours | changed | Lean | crit | yes | 148 rows; unique 859 |
| C92 | RM ramified 2nd multiplier thm (Menon on G∓D) | DS (Arasu–Xiang, Miller T7) | changed (positivity via complement; different condition) | Lean | crit | yes | 9–10 rows |
| C93 | SC2 2-groups n=4^e one active slice | DS (Turyn L6) + ours | changed | Lean | crit | yes | 13 rows |
| C94 | descent D: divide out self-conj primes ⇒ smaller SDS | DS (McFarland 1990 sub-DS) | changed (signed/integer) | Lean | struct+crit | yes | 6 rows; nice reduction |
| C95 | W2Q Wilbrink on odd quotient | DS (Wilbrink/Arasu) | changed (quotient, integer vectors) | Lean | crit | yes | 0 open rows (re-proves 20) |
| C96 | cube rule: 3-rank bound, sharp at Paley GF(27), GF(243) | ours | none | Lean | crit | yes | 26 rows; unique 123 |
| C97 | quadratic period pair F×Z_r | DS (Mann 1952 decomposition) + ours | changed | Lean | crit | yes | 9–10 rows |
| C98 | halved join on G/<g'> | CW (Schmidt–Smith) + ours | changed | Lean | crit | yes | 7–13 rows |
| C99 | odd-fibre split Z2×V | CW (ALMNR Type II) + ours | changed | Lean | crit | yes | 23 rows |
| C100 | spike rule Z2×V | CW (AGZ remark) + ours | changed | Lean | crit | yes | 11 rows; contains open LMS 2009 case (F25) |
| C101 | fibre residues under defect multiplier | DS (Gordon 2020, Arasu 89) + ours | changed | Lean | crit | yes | 3 rows |
| C102 | join contraction + order-2 channel |U|=2 | CW (Schmidt–Smith, Tan) + ours | changed | Lean | crit | yes | 2 rows |
| C103 | contraction then lift, exhaustive | SDS (Gordon §5, AGZ Alg 1) | same (method) | Lean | comp | NO | 9 rows (v ≤ 36) |
| C104 | IndexQ forced zeros 2n ≤ 4·#free | SDS form of known (partly) | same/changed | Lean | crit | NO | 62 rows; simple |
| C105 | IndexQSign with minus points | ours (no DS counterpart) | none | Lean (not in root) | crit | NO | 23 rows |
| C106 | IndexQSplit at an involution | ours | none | Lean (not in root) | crit | NO | 2 rows |
| C107 | one-zero rule: k=v−1, n≡1 mod 4 ⇒ s=0 or n=m², m∣s | DS (Delsarte–Goethals–Seidel 1971, AJMP) | same | Lean (not in root) | crit | NO | corrections, not ours |

## Ideas (tags: origin / role / P2)

| ID | short | origin | rel | evid | role | P2 | note |
|---|---|---|---|---|---|---|---|
| I1 | exhaustive per case | ours/method | — | computed + Lean rows | comp | partly (method) | 15 sets, 16 exhausted at v ≤ 40 |
| I2 | order-8 cyclotomic sign vectors | ours | — | computed | constr | yes? | found O12 (361,316,141) only |
| I3 | self-conj rules on quotients | DS (Turyn) | same | Lean | crit | yes | C5–C7 |
| I4 | support parity | CW | changed | Lean | crit | yes | C8 |
| I5 | multiplier-fixed orbit exhaust | DS (McFarland) + certificates | same | Lean | crit/comp | yes | biggest kill counts (Z15, Z27) |
| I6 | contraction on every open row | SDS (He–Wu, Gordon) | same | Lean rows (few) | comp | yes | 132 kills |
| I7 | PDS λ'−μ=2 search | ours | none | Lean sets | constr | yes | 49 targets untried |
| I8 | NL family | lit | — | computed (negative m=8) | constr | yes (problem) | |
| I9 | orbit-symmetric set search | ours | — | computed | constr | yes | |
| I10 | Schmidt field descent | DS | same | Lean (C27/32/35) | crit | yes | |
| I11 | Ma mixed quotients | DS | same | Lean | crit | yes | |
| I12 | Sylow trace | ours | none | Lean | crit | yes | |
| I13 | C9 via Witt vectors in Lean | ours (Lean technique) | same | Lean | method | yes? | formalization novelty |
| I14 | composite modulus | DS | same | Lean | crit | NO (C23) | |
| I15 | signed combos of RDS | ours | none | Lean | constr | yes | |
| I16 | exhaustion v<50 contraction+lift | ours/method | — | Lean (9 rows) | comp | partly | v ≤ 36 limit |
| I17 | mod-q split of orbit search | DS + ours | same + engine | Lean rows | comp | yes | |
| I18 | self-conj enlarge multiplier grp | DS | same | Lean | crit | yes | |
| I19 | cyclotomic/Singer/semilinear constructions | ours (R34: not in print) | none | Lean sets | constr | yes | ten open twins = existence frontier |
| I20 | Ma at equality filter | ours | — | Lean (via C26) | crit | yes | |
| I21 | doubling C2×K from halved SDS + weighing elt | CW (ALMNR 2006 T2.3) | changed (λ≠0, twisted) | Lean sets | constr | yes | 8 rows |
| I22 | Ma at edge p∣λc | ours | none | Lean | crit | yes | |
| I23 | line tomography (global) | DS (ILS sieve; credit corrected) | same | Lean | crit | yes | first "global" argument; pairs provably weak (D15x) |
| I24 | coset-type counts, Ma tower | ours on Ma | changed | Lean | crit | yes | |
| I25 | mod-q split on quotients | ours engine | same | Lean | comp | yes | |

## Findings in P2 (sections + drafts) with no claim file ("from P2 only")

| P2 place | short | origin | rel | evid | role | note |
|---|---|---|---|---|---|---|
| drafts/constructions §structure (F1) | multiplier conjecture and Hall's First MT FAIL for SDS (λ≠0, gcd(v,n)=1: (217,112,12), (285,213,17); Hall: (343,99,1) at p=2>λ); only McFarland's form survives | DS (Hall, multiplier conj.) | FAILS, cex | sets Lean; non-multiplier computed, Lean pending; unreviewed | struct | from P2 only; strongest "fails" item |
| prelims rem:ma-cyclic (F4) | Ma's lemma needs cyclic Sylow: (9,8,−1) on Z3² cex; no-loss form would kill 441 existing cases; Ma–Schmidt non-cyclic forms need D≥0 | DS (Ma, Ma–Schmidt) | FAILS, cex | set Lean; rest hand+computed | struct | from P2 only (understanding.md has D14x) |
| drafts/constructions §structure (F7) | Johnsen's −1-multiplier restrictions: parity carries over, gcd and rank conditions fail (36, 10 of 44 sets) | DS (Johnsen 1964) | parity same; counting FAILS, cex | computed, unreviewed | struct | from P2 only |
| prelims rem:carryover (F3) | principle: character-only proofs carry verbatim; D≥0 steps (Hall, 2nd MT, partial MT last step, Miller, non-cyclic Ma) do not; positivity only from G∓D at cost μ'=v∓2s+λ | ours (synthesis) | meta | remark (paper) | struct | from P2 only; the spine of frame (a) |
| results lem:pointmass | point-mass lemma via G−D (positivity step for C65, C92) | DS (Menon) adapted | changed | Lean (in C65/C92) | struct | partly in C65/C92 |
| results rem:sliceh (F24) | slice lemma over Z[ζ_h] (Butson/RDS reach) | ours | none | paper; R106: S_h SURVIVES, energy rule/E1 REFUTED, E4 vacuous | struct | from P2 only |
| results rem:parity | parity equality ⇒ zero set is a planar difference set | CW/ours | changed | paper | struct | from P2 only (strengthening) |
| results rem:pdsconverse | k=v−1: P = G−0−E also PDS λ−μ=−1; converse fails without λ≡v−2 mod 4 (cex) | ours / HRS, HCG | converse; fails without hyp. | paper | struct | from P2 only |
| results rem:ramified | RM at a second prime, condition n₁ > v+λ−2|s| vs Miller's n₁/gcd>λ | DS (Miller T7) | changed | paper (+certs) | crit | from P2 only |
| results rem:defect | coset defects Σδ(C)=(p−1)n, δ=0 or ≥(p−1)p^{2b} | CW (Arasu–Ma 2001 λ=0,c=1) | changed | paper | struct | C46 base |
| technical rem:sc2 | 2-groups n=4^e: exactly one active slice | DS (Turyn L6) | same | paper | struct | C93 base |
| drafts rem:doubling (F14) | doubling (1+u)Z+(1−u)T, λ≠0, weaker condition for non-split G | CW (ALMNR 2006) | changed (λ≠0, twisted) | paper; sets Lean | constr | I21 has it as idea, no claim |
| drafts rem:skewpds | skew Hadamard DS minus PDS (λ−μ=−1) is an SDS; gives (243,121,40) on Z3^5 | ours (not found in print) | none | paper; set Lean | constr | from P2 only |
| constructions (credits) | five sets are FMX three-valued Gauss periods; (363,122,1) via He–Chen–Ge T4.1; Singer+Ipatov+Legendre sets | lit + ours reading | — | sets Lean | constr | from P2 only |
| drafts constructions | (64,22,6) on 6 groups not from He–Wu T5.3: no (64,21,8,6) PDS there (computed) | ours | — | computed | constr/comp | from P2 only |
| constructions table + text (F17) | transfer through a cyclic quotient (signed Dillon/Davis–Jedwab); transfer class 142 sets (109 order 2, 24 order 3, 1 order 4, 6 non-cyclic, 2 foldings) from the E4 search, the theorem reaches 116; it carries a stored set to 330 other existence cases, no open one (computed; R111) | DS (Dillon, Davis–Jedwab, Hagita–Schmidt) | changed | sets Lean; theorem Lean pending | constr | method only in P2; theorem not in record |
| drafts constructions §structure (F16) | all sets genuinely signed; 356/524 trivial multiplier; no DS parameters among new triples | ours | — | computed | struct | from P2 only |
| tables tab:corrections (F20) | 17 listed-open cases already settled in print; Gordon update agrees on all 105 overlaps | lit | — | Lean sets + computed | comp | in corrections.md, not claims |
| results tab:overview (F12) | reach vs unique reach over 34 criteria (exp-3 chars 4,491 unique; divided contraction 2,135; Wilbrink 1,569; Turyn/box 0) | ours | — | computed | comp | in P2 table; not in record |
| drafts open §why (F10) | open-case typology (gcd=1: trivial M, no self-conj, even exponents; gcd>1: two primes, e=1, e=2 cyclic/non-cyclic, e≥3) | ours | — | computed | comp | understanding.md has core K version |
| drafts open §search/§worked (F19) | E/N labels: 648 exhaustive none (not Lean), 494 no-proof; worked case (45,33,2) | ours | — | computed | comp | from P2 only |
| drafts open §open problems | 6 open problems (two primes in gcd, trivial-M lift, spectral decision non-cyclic in Lean, cert size, mod p beyond Ma, NL m≥7) | ours | — | — | — | from P2 only |
| drafts method (F21–F23) | what Lean proves; size (≥80 h, 2,934 files); tool errors caught | ours | — | logs | method | understanding has halfrows.py |
| tables thm:cw195 | CW(195,100) | as C31 | | Lean | | in record (C31) |
