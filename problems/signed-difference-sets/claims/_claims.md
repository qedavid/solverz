# Claims

| ID | Claim | Uses | Status | Lean | Approved |
|---|---|---|---|---|---|
| [C1](C1.md) | Square condition: k + λ(v − 1) = s², and the signs sum to ±s (every Instance) | — | verified | `IsSDS.sum_sq` | — |
| [C2](C2.md) | Translation and negation keep an SDS an SDS (every Instance) | — | verified | `IsSDS.translate`, `IsSDS.neg` | — |
| [C3](C3.md) | Contraction: coset sums along G → H have autocorrelation λ times the fibre size (every Instance) | — | verified | `IsSDS.contract_autocorr`, `abs_contract_le` | — |
| [C4](C4.md) | Coset sums: Σ \|a\| ≤ k with the same parity; fibres of a surjection have \|G\|/\|H\| elements (every Instance) | C3 | verified ([R28](../reviews/R28.md)) | `IsSDS.sum_abs_contract_le`, `IsSDS.sum_abs_contract_parity`, `card_fibre_eq` | — |
| [C5](C5.md) | Rule SC: self-conjugacy congruence on a quotient | C3 | verified | `not_hasSDS_of_selfConj` | — |
| [C6](C6.md) | Rule SC++: residue class and moments | C1, C3, C5 | proved; superseded by C13, C14 | — | — |
| [C7](C7.md) | Rule A2: marked counts per coset | C4, C6 | verified (LP form, 237 rows) | `not_hasSDS_of_marked` | — |
| [C8](C8.md) | Rule A3: support parity | — | verified | `not_hasSDS_of_supportParity` | — |
| [C9](C9.md) | Multiplier theorem with a fixed translate | C2 | verified | `IsSDS.exists_translate_fixed'` | — |
| [C10](C10.md) | Multiplier-fixed coset sums on a quotient (A7) | C3, C4, C9 | verified | `IsSDS.exists_translate_fixed_contract'` | — |
| [C11](C11.md) | PDS lemma: λ′ − μ = 2 gives an SDS | — | verified | `IsPDS.hasSDS` | — |
| [C12](C12.md) | NL family: NL_{2^m}(2^(m−1)+1) PDS for every m | C11 | known: Polhill 2009 (R117) | — | — |
| [C13](C13.md) | Moments test: C6's arithmetic part, no search | C1, C3, C5 | verified | `not_hasSDS_of_moments` | — |
| [C14](C14.md) | Box bound: C13 with \|a_h\| ≤ c, replaces C6's search | C13 | verified | `not_hasSDS_of_box` | — |
| [C15](C15.md) | C9 for squarefree n: one translate fixed by every multiplier | C1, C2 | verified | `IsSDS.exists_translate_fixed` | — |
| [C16](C16.md) | C10 for squarefree n: multiplier-fixed coset sums | C3, C15 | verified | `IsSDS.exists_translate_fixed_contract` | — |
| [C17](C17.md) | Real characters on a C₂^r quotient: 2^r ∣ s′ + √n·T, T odd | C1, C3 | verified | `not_hasSDS_of_realChars` | — |
| [C18](C18.md) | RDS minus its subgroup: R − N is an SDS iff q = (n+1)² (n ≥ 2) | — | verified (conditional form; Bose's existence: literature) | `exists_isSDS_rMinusN_affine_iff_sq` | — |
| [C19](C19.md) | Gaussian characters on an exponent-4 quotient: N a₀ = s′ ± m… + 2Σx | C1, C3, C17 | verified | `not_hasSDS_of_gaussChars` | — |
| [C20](C20.md) | Eisenstein characters on an exponent-3 quotient: N a₀ = s′ + Σ(2A − B) | C1, C3, C19 | verified | `not_hasSDS_of_eisensteinChars` | — |
| [C21](C21.md) | Ma's lemma on a mixed quotient C_{p^j} × K: p^⌊e/2⌋ > 2c ⇒ no SDS | C3, C5 | verified | `maRule` | — |
| [C22](C22.md) | Sylow trace rule: p^min(t, ⌈e/2⌉) ∣ s on a p-group quotient (p = 2: equality) | C1, C3 | verified | `not_hasSDS_of_sylow`, `not_hasSDS_of_sylow_two` | — |
| [C23](C23.md) | C5, C13, C14 with a composite modulus (CRT over self-conjugate primes) | C5, C13, C14 | verified | `not_hasSDS_of_compositeModulus` | — |
| [C24](C24.md) | Mod-q vanishing: ψ(D)ψ(D^(−1)) = 0 in characteristic q ∣ n | — | verified | `IsSDS.charSum_eq_zero_or` | — |
| [C25](C25.md) | Self-conjugate primes enlarge the coset-sum multiplier group (N1a) | C5, C10 | verified | `IsSDS.exists_translate_fixed_contract_selfConj` | — |
| [C26](C26.md) | Ma's lemma at the edge: 8 ∣ 2s′ − (k + λ(2c − 1)) on a quotient C_{2^j} × K | C1, C3, C21 | verified | `DescentCert.not_hasSDS`, `HalfCert.not_hasSDS` | — |
| [C27](C27.md) | Field descent without ramification: φ(m) n ≤ m F c² on ZMod m, gcd(m, n) = 1 | C10 | verified | `IsSDS.totient_mul_le` | — |
| [C28](C28.md) | The even contraction (C26 at any c): halved coset sums on Z_(2r) × K meet no demands | C3, C26 | verified | `not_hasSDS_of_evenContraction` | — |
| [C29](C29.md) | Ma's lemma with an extra self-conjugate modulus: p^b·Q > 2c ⇒ no SDS (C21 × C5) | C21, C5 | verified | `maCombRule` | — |
| [C30](C30.md) | Signed combinations of a relative difference set: R − N, G − R − N, G − 2R − N, G − R − 2N (I15) | — | verified | `isSDS_rMinusN_semiregular`, `isSDS_gMinusRMinusN_semiregular`, `isSDS_gMinusTwoRMinusN_sq`, `isSDS_gMinusRMinusTwoN_sq` | — |
| [C31](C31.md) | CW(195, 100) does not exist (no SDS (195, 100, 0) in ℤ₁₉₅) | C29 | verified | `cw195_100_not_hasSDS` | — |
| [C32](C32.md) | Field descent, one step at an odd prime p (p² ∣ m, 1 + m/p ≡ q^e): φ(m) n ≤ m (m/p) c² (Schmidt; P18 M1) | C27 | verified | `IsSDS.totient_mul_le_of_descent` | — |
| [C33](C33.md) | Ma's lemma at its edge: p ∣ λc on a C21 quotient with b ≥ 1 (cyclic Sylow p of order ≥ p², p² ∣ n ⇒ p ∣ λ) | C21, C3 | verified | `IsSDS.dvd_lam_mul_of_ma` | — |
| [C34](C34.md) | The divided contraction below a Ma quotient: W/p meets demands with square sum (k + λ(pc − 1))/p² (p odd) | C33, C3 | verified | `IsSDS.false_of_maDivided` | — |
| [C35](C35.md) | Field descent along a chain d₀ → … → F (odd p, and p = 2 with 8 ∣ d): φ(m) n ≤ m F c² (Schmidt; P18 M2) | C32 | verified | `IsSDS.totient_mul_le_of_chain` | — |
| [C36](C36.md) | The divided contraction two levels below a Ma quotient: p² ∣ W, W/p² meets demands (any p, b ≥ 2) | C34, C21, C3 | verified | `IsSDS.false_of_maDivided2` | — |
| [C37](C37.md) | The T-side of C26 at c = 1 (Z, T disjoint SDSs on K), and no SDS (54, 46, 10) in C₃ × C₁₈ (N464) | C26, C21 | verified | `n464_not_hasSDS` | — |
| [C38](C38.md) | The divided contraction with Turyn's residue class: values of W/p congruent mod M (C34 × C5) | C34, C5 | verified | `IsSDS.false_of_maDividedRes` | — |
| [C39](C39.md) | Value counts of the divided vector: no counts with \|H′\| values, sum ±s′, square sum Q (levels 1, 2, any p) | C33, C36, C3 | verified | `DividedDemands.false_of_anyCountsMag` | — |
| [C40](C40.md) | Line tomography on Z_p × Z_p: the p + 1 line contractions sum to pD + s; no valid choice integral mod p | C3, C4, C2, C16 | verified | `Tomography.not_hasSDS`, `Tomography.not_hasSDS_prime` | — |
| [C41](C41.md) | Line tomography on a Z_p × Z_p quotient (box c, multiplier t, with or without centring) | C40, C3, C2, C10 | verified | `TomographyQuot.not_hasSDS_grp`, `not_hasSDS_grp_nc` | — |
| [C42](C42.md) | Tomography on a Z_2 × Z_2 × K quotient mod 4: z + d₁ + d₂ + d₃ ≡ 0, each twist d with autocorrelation nδ | C3 | verified | `not_hasSDS_of_kleinKills`, `KleinCert.not_hasSDS` | — |
| [C43](C43.md) | Tomography through the hyperplanes of a Z_p^r quotient: flats' contractions sum to αs + (N − α)Z | C40, C41, C3, C2 | verified | `not_hasSDS_flat`, `not_hasSDS_flat_nc` | — |
| [C44](C44.md) | Line tomography when n = p²: line contractions constant mod p, so p ∣ q + 1 is needed (s = pq) | C41, C3 | verified | `not_hasSDS_sq`, `not_hasSDS_grp_sq` | — |
| [C45](C45.md) | The Z_2-twist of a self-conjugate quotient: N1575 (90, 18, 2) and N1593 (90, 72, 8) | C5, C3, C42 | verified | `not_hasSDS_90_18_2`, `not_hasSDS_90_72_8` | — |
| [C46](C46.md) | Coset-type counts on a Ma quotient: per-coset defects sum to (p − 1)n; an LP Farkas certificate kills | C21, C3, C1 | verified | `IsSDS.false_of_cosetWeights`, `MaCosetCert.not_hasSDS` | — |
| [C47](C47.md) | The mod-q split with exact relations: per branch, relations exact over ℤ force the orbit vector constant | C9, C24 | verified | `not_hasSDS_of_modQ` | — |
| [C48](C48.md) | Complement positivity: Σ(1 − D)(1 − D′) = v − 2σ + λ, involution parity, pair and coset bounds | C3 | verified | `CompRow.not_hasSDS` | — |
| [C49](C49.md) | No (256, 246, 182) SDS on a group of 2-rank ≥ 4 | C3 | verified | `TwoTorsion.not_hasSDS` | — |
| [C50](C50.md) | MF: the partial multiplier theorem on a quotient (n₁ ∣ n, a point-mass certificate for S) | C3, C9, C10 | verified | `not_hasSDS_of_mfRow` | — |
| [C51](C51.md) | Kronecker descent: multiplier-fixed coset sums on a ramified prime quotient | C3, C10, C27 | verified | `not_hasSDS_of_rcosetRow` | — |
| [C52](C52.md) | The spectral decision on a cyclic group (A3) as a kernel search, level by level | C3, C7, C51 | verified | `not_hasSDS_of_cycSearch` | — |
| [C53](C53.md) | Channels of order 2 (Tan 2018 Thm 3.4, u = 2): rows with no channel | C3, C9, C10 | verified | `not_hasSDS_of_twistRow` | — |
| [C54](C54.md) | RL: the image on a self-conjugate quotient with n = q² is rigid, b + εq[h]; its lift has no vector with those fibre sums | C3, C5, C9, C10, C23 | verified | `not_hasSDS_of_rigidRow` | — |
| [C55](C55.md) | The mod-q split on a quotient (C24 from the demands), each branch closed by a verified Fincke–Pohst enumeration | C3, C24 | verified | `not_hasSDS_of_quot` | — |
| [C56](C56.md) | The inertia rule at a = 1: no integer function on Z_(pe) with autocorrelation p·[g = 0] + μ | C3, C51 | verified | `not_hasSDS_of_inertiaRow` | — |
| [C57](C57.md) | F3's block structure from Ma's divisibility (one fibre, one coset, one sign) and its rules B, M1, Z2 | C3, C5, C48 | verified | `false_of_blocking`, `false_of_mass`, `false_of_count3` | — |
| [C58](C58.md) | The self-conjugate value model: the coset sums have no image on a quotient (a sign and a point per class) | C3, C5, C51 | verified | `not_hasSDS_of_imageSearch` | — |
| [C59](C59.md) | Wilbrink at p = 2: n ≡ 2 (mod 4), gcd(v, n) = 1 and 2 a multiplier force k = (v ± 1)/2 | C9 | verified | `IsSDS.wilbrink_two` | — |
| [C60](C60.md) | Planar zeros: a planar zero set with an order-3 multiplier action and 3 ∤ d repeats a difference | C8, C9 | verified | `IsSDS.false_of_planarZeros` | — |
| [C61](C61.md) | F3's block program on a quotient: the congruence mod 2^(a+2) leaves classes of order ≤ 4, and no exact cover of the fibres | C3, C57 | verified | `not_hasSDS_of_quot`, `not_hasSDS_of_quotRes` | — |
| [C62](C62.md) | The mod-q split on multiplier orbits, closed by an integer lattice enumeration | C9, C24, C47, C55 | verified | `not_hasSDS_of_orbLat` | — |
| [C63](C63.md) | I24's Ma tower as value lists: no admissible coset sums up ZMod (p^m) × K | C5, C7, C21, C46 | verified | `MaTowerCert.not_hasSDS` | — |
| [C64](C64.md) | S8 on Z_q² × V: per fibre k_c = Δ_c² + (q − 1)(a_c + b_c), so k = q² + \|V\|t² ± 2t | C3, C57 | verified | `LineBlocks.not_hasSDS_data` | — |
| [C65](C65.md) | G2's fixed-fibre squeeze: a multiplier from the defect on G, then Walsh–Parseval on the fixed fibre | C3, C5, C9, C50 | verified | `G2Cert.not_hasSDS` | — |
| [C66](C66.md) | The fixed-subgroup congruences: D restricted to Fix(t) has weight ≡ k, sum ≡ ±s, autocorrelations ≡ λ mod the orbit gcd | C1, C9 | verified | `FixedSub.not_hasSDS_of_fixedSubRow` | — |
| [C67](C67.md) | Orbit fibres on the rigid image: squares and weights per multiplier class leave no admissible coset data | C3, C9, C54 | verified | `OrbitFibres.not_hasSDS_of_row` | — |
| [C68](C68.md) | Edge splitting at Ma's edge for a non-cyclic Sylow 2-subgroup (D = P·Z + (1 − h)·T), and the k = v − 1 parity rules | C3, C21, C57 | verified | `EdgeCert.not_hasSDS`, `BlockCert.not_hasSDS`, `not_hasSDS_of_d2` | — |
| [C69](C69.md) | The slice lemma for p ∥ n on Z_p × V, and rule P (p ≥ v/p + 2 leaves no SDS) | C3 | verified | `Slice.not_hasSDS_of_large_prime` | — |
| [C70](C70.md) | S8′: coset counts on a Z_3 × Z_3 Sylow part with 9 ∥ n | C3, C21, C64 | verified | `LineBudgets.not_hasSDS_data` | — |
| [C71](C71.md) | Rule W: slice weights against the contraction to Z_p (p ∥ n) | C3, C10, C51, C69 | verified | `not_hasSDS_of_wRow` | — |
| [C72](C72.md) | Confinement on ZMod (p² w): a uniform inertia shift confines D, so p(p − 1)n ≤ (m/p)(p² − 1) | C3, C51, C56 | verified | `not_hasSDS_of_confineRow` | — |
| [C73](C73.md) | The ramified multiplier theorem for p ∥ n (rule R), and slice orbits (T6) | C3, C9, C69, C71 | verified | `not_hasSDS_of_rRow` | — |
| [C74](C74.md) | Halving below a cyclic quotient, and the free real level on C₂ × C₂ × V (G2) | C9, C10, C28, C53 | verified | `HalvingCert.not_hasSDS`, `not_hasSDS_of_kleinJoinRow` | — |
| [C75](C75.md) | Coset ownership on (Z_p × Z_p) × W: pigeonhole over directions, or p² ∣ k | C3, C21, C64 | verified | `not_hasSDS_pigeon`, `not_hasSDS_of_not_dvd` | — |
| [C76](C76.md) | Integer channels on ZMod (p·w): a sign-fixed inertia translate forces (p − 1)·n ≤ 4(p − 1)·w | C3, C51, C56, C72 | verified | `not_hasSDS_of_channelRow` | — |
| [C77](C77.md) | Tan 2018 Thm 3.4 in channel form at prime order p (V = ZMod r, r prime) | C3, C51 | verified | `IsSDS.exists_channel_shift`, `IsSDS.shiftProfile` | — |
| [C78](C78.md) | Orbit fibres on an enumerated image (F2): a chain of quotients with signed orbit-size tables | C3, C9, C10, C67 | verified | `OrbitImage.not_hasSDS_of_f2Row` | — |
| [C79](C79.md) | Rule T: dead (p; Z_r; n′) triples — no line channel fits the box | C3, C21, C70, C77 | verified | `not_hasSDS_sc`, `not_hasSDS_nsc` | — |
| [C80](C80.md) | Channel joins over a rigid 2-group: no integral join on U × Z_r when r ∤ b | C3, C9, C54 | verified | `TwoAdicJoin.not_hasSDS_of_row` | — |
| [C81](C81.md) | Cross-link on Fix(t): rigid coset sums read D on the fixed subgroup | C3, C9, C54, C57, C66 | verified | `not_hasSDS_of_linkRow` | — |
| [C82](C82.md) | Tan 2018 Thm 3.4 at prime-power channel order, for composite cyclic V | C3, C51, C77 | verified | `IsSDS.exists_channel_twist`, `IsSDS.shiftProfilePow` | — |
| [C83](C83.md) | Rule T on any quotient Z_p × Z_r (any fibre) | C3, C21, C77, C79 | verified | `not_hasSDS_quot`, `not_hasSDS_quot_sc` | — |
| [C84](C84.md) | The centre dichotomy on Z_p × Z_r | C3, C10, C77 | verified | `not_hasSDS_dich` | — |
| [C85](C85.md) | Rule D: line signs on a Z_p × Z_p Sylow part | C3, C5, C40, C54, C70 | verified | `RuleD.not_hasSDS` | — |
| [C86](C86.md) | Kronecker's step with self-conjugate primes exempt | C3, C77, C79, C82 | verified | `not_hasSDS_sc_exempt` | — |
| [C87](C87.md) | Partial multipliers on all of G (enlarged fixed translate) | C3, C9, C50, C66 | verified | `not_hasSDS_of_mfgOrbitRow` | — |
| [C88](C88.md) | Arasu–Ma 2001 in SDS form on cyclic Z_p × Z_w | C3, C9, C10, C53, C82 | verified | `not_hasSDS_of_a1Row` | Arasu–Ma 2001 |
| [C89](C89.md) | Rule E: even contraction on Z2 × Z2 × V, rigid form | C3, C26, C54 | verified | `RuleECert.not_hasSDS` | — |
| [C90](C90.md) | The order-8 join on Z2³ | C3, C10, C74, C77 | verified | `not_hasSDS_of_klein3Row` | — |
| [C91](C91.md) | Rule Q: pair count over a subgroup with multiplier classes | C3, C9, C72, C73 | verified | `not_hasSDS_of_qRow` | — |
| [C92](C92.md) | RM: a second multiplier theorem at a ramified prime | C3, C9, C50, C87 | verified | `not_hasSDS_of_rmRow` | Miller 2025, Thm 7 |
| [C93](C93.md) | SC2: one active slice per direction on 2-groups, n = 4^e | C3, C92 | verified | `not_hasSDS_of_sc2Row` | — |
| [C94](C94.md) | Descent D: dividing out self-conjugate primes leaves a smaller SDS | C3, C5, C26, C56 | verified | `IsSDS.hasSDS_divided` | — |
| [C95](C95.md) | W2Q: Wilbrink at p = 2 on any odd quotient | C3, C9, C59 | verified | `not_hasSDS_of_w2qRow` | Wilbrink 1985 (group case) |
| [C96](C96.md) | The cube rule: Frobenius at 3 bounds the 3-rank | C3 | verified | `IsSDS.cube_rule` | — |
| [C97](C97.md) | The quadratic period pair on F × Z_r | C3, C9 | verified | `PeriodPair.not_hasSDS_pair` | Mann 1952 (method) |
| [C98](C98.md) | The halved join on G/⟨g′⟩ (G2) | C3, C9, C26, C53, C74 | verified | `HalfPairCert.not_hasSDS` | — |
| [C99](C99.md) | The odd-fibre split on Z₂ × V | C3, C9, C26 | verified | `not_hasSDS_of_liftJoinRow` | — |
| [C100](C100.md) | The spike rule on Z₂ × V | C3, C9, C26, C54 | verified | `not_hasSDS_of_spikeNoTRow` | — |
| [C101](C101.md) | Fibre residues under a defect multiplier | C3, C65 | verified | `false_of_resSearch_fixed` | — |
| [C102](C102.md) | The join of the contraction and an order-2 channel for \|U\| = 2 | C3, C10, C53 | verified | `not_hasSDS_of_join1Row` | — |
| [C103](C103.md) | Contraction, then lift: an exhaustive search organised by a quotient | C1, C2, C3, C4 | verified | `not_hasSDS_of_lift` | — |
| [C104](C104.md) | IndexQ: 2n ≤ 4·#{x : t x ≠ x + p₀ ∀ t ∈ T} for a multiplier-fixed SDS (forced zeros at one shift) | C2, C9 | verified | `IndexQ.not_hasSDS_of_forcedRow` | — |
| [C105](C105.md) | IndexQSign: 2n ≤ #free + 3(k − s), the forced-zero count with minus points | C1, C2, C9, C104 | verified (in the root since 425657c9) | `IndexQ.not_hasSDS_of_forcedSignRow` | — |
| [C106](C106.md) | IndexQSplit: w = D − D(· + p), 2p = 0, on a complement has \|W\| ≤ 2, autocorrelation nδ; split search on L × K | C2, C9, C104 | verified (in the root since 425657c9) | `IndexQSplit.false_of_splitCheck`, `IndexQRows.not_hasSDS_z140` | — |
| [C107](C107.md) | OneZero: an SDS (v, v − 1, λ) with n ≡ 1 (mod 4) has s = 0, or n = m² with m \| s | C1, C2, C48 | verified (in the root since 425657c9) | `IsSDS.sum_eq_zero_or`, `OneZero.not_hasSDS_of_oneZeroRow` | — |
| [C108](C108.md) | NonMultipliers: Hall's First Multiplier Theorem and the multiplier conjecture fail for SDS (N11602, N21455, N31752, CW(91,36)) | C9 | verified (R109) | `Multipliers.N11602.not_isMultiplier_two`, `Multipliers.N31752.not_isMultiplier_two` | — |
| [C109](C109.md) | Johnsen: −1 as a multiplier of an SDS keeps his parity conditions but not m \| gcd(v, k, λ) nor 2^{s₁} ≥ k/λ + 1 (N170, N672) | C1, C108 | verified | `Multipliers.Johnsen.N170.counterexample`, `Multipliers.Johnsen.N672.counterexample` | — |
| [C111](C111.md) | LocalGlobal: on the 107 D15x rows no pair of quotients kills (C3/C4 demands, Ma form, equal contraction to G/(K₁ + K₂)); a pair can kill beyond single quotients only if K₁ ∩ K₂ = 0 and K₁ + K₂ ≠ G; all p + 1 lines of Z_p² kill the 9 Z_p² rows among them | C1, C2, C3, C4, C21, C34, C40, C41 | proved (computation; R110) | — | — |
| [C110](C110.md) | MaNonCyclic: the single-subgroup extension of Ma's lemma to a non-cyclic Sylow subgroup fails (no published theorem fails; R110); for the (9, 8, −1) SDS on ℤ₃², 3 ∣ χ(D) for all χ ≠ χ₀ but a(h + u) ≢ a(h) (mod 3) on every subgroup of order 3 | C3, C21 | verified (R110; in the root since 17f2b965) | `Tests.MaNonCyclic.sds981_ma_noncyclic_fails`, `Tests.MaNonCyclic.sds981_not_modEq_on_coset`, `Tests.MaNonCyclic.sds981_chi` | — |
| [C112](C112.md) | C7xC49: no SDS with n = 196 on C7 × C49 (settles 7 open rows once in Lean) | C3, C27, C32 | proved on paper (R116) | — | — |
| [C113](C113.md) | EPattern: Y = a∘π + p^b E with (E0), the difference identity (E1), (R), box, C7; no pair (ζ, E) ⇒ no SDS; excludes 27 open rows (N341 …) once in Lean | C3, C7, C21 | proved (R124) | — | — |
| [C114](C114.md) | SignedLehmer: signed unions of octic classes of Z_p are SDS exactly in Lehmer's two families, two new Pell-type families, and four isolated sets | — | proved (R126) | — | — |
| [C115](C115.md) | ArasuMaAbelian: signed Arasu-Ma on non-cyclic G (S1, Theorems A, B); excludes N25493, N25503, N54221, N43541, N54604 once in Lean | C72, C76, C82, C88 | proved (R127) | — | — |
