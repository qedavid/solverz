# Last credit checks for P2: B40 (64,22,6) rows, C96, C69/C71/C73 (2026-11-26)

Refuter, literature task, read-only on the worktree `problems/signed-difference-sets/` (WT). Method and verdict scale as in
`reviews/R96.md` / `reviews/R96/summary.md` and `reviews/R100.md`. Scripts in this folder.

## Summary

| Item | Verdict | Suggested credit line (short) |
| ---- | ------- | ----------------------------- |
| N670 (64,22,6) C₂⁴×C₄, O120 | NOT FOUND (lag ruled out) | New; no (64,21,8,6) PDS in the group (computation), so He–Wu Thm 5.3 cannot give it; set is P − {0} with P ≠ P^(−1) |
| N671 C₂³×C₈, O121 | NOT FOUND (lag ruled out) | same |
| N673 C₂²×C₁₆, O122 | NOT FOUND (lag ruled out) | same |
| N674 C₂×C₄×C₈, O123 | NOT FOUND (lag ruled out) | same |
| N676 C₄³, O124 | NOT FOUND (lag ruled out) | same |
| N677 C₄×C₁₆, O125 | NOT FOUND (lag ruled out) | same; no nontrivial PDS at all in C₄×C₁₆ also by Ma 1994 Thm 5.6(b) (snippet via Malandro–Smith 2018) |
| C96 cube rule | NOT FOUND; CREDIT WRONG (pointer) | New; the Z₃⁴ case of (81,16,3) is Lander 1983 Table 6-1 / Ch. 4 Problem 22 (intersection numbers), not Arasu 1986 (Z₃²×Z₉, Z₉²) |
| C69 slice lemma, rule P | NOT FOUND | New; Lander §4.6 (Prop 4.29, Thm 4.30) needs self-conjugacy, Thm 4.31 is p = 2; Ma's lemma is the self-conjugate analogue |
| C71 rule W | NOT FOUND | New; built on C69 |
| C73 ramified multiplier | NOT FOUND | New; Lander Thm 5.4, Arasu–Xiang 1995 / Gordon–Schmidt 2016 Thm 3.1 do not apply when p | v |

Overall: SURVIVES for every "ours" credit tested here (nothing in print found), with one wrong pointer (C96 → Lander, not Arasu 1986)
and one library record fix (L160 is Arasu alone). The six B40 rows are not database lags of He–Wu Thm 5.3: that would need a
(64, 21, 8, 6) PDS, and none exists in these groups. Opened: He–Wu 2026, Malandro–Smith 2018, Lander 1983 (ch. 4, ch. 5 statements,
Table 6-1), Pott 1995 §1.2, Gordon–Schmidt 2016 §3, Arasu 1998 AJC 18, Brady 2024 (web). Snippet or abstract only: Ma 1994 survey,
Arasu 1986, Arasu 1988, Arasu–Ma 1998 DCC 15, Arasu–Xiang 1995.

## Item 1. B40's (64, 22, 6) rows N670, N671, N673, N674, N676, N677 (O120–O125): no He–Wu lag possible

**Question.** He–Wu 2026 (library L3, arXiv:2608.22936) Thm 5.3, opened (`scratch/library/text/papers/L3.txt` l. 646–690): if P is a
regular, inverse-closed PDS with λ_P − μ_P = 2, then D = P − 0_G is an SDS (k_P + 1, μ_P); its proof uses only P^(−1) = P and the PDS
equation, not the spread. For v = 64 this needs a regular (64, 21, 8, 6) PDS (Latin-square type PL₃(8), eigenvalues 5, −3). Do such
PDS exist in C₂⁴×C₄, C₂³×C₈, C₂²×C₁₆, C₂×C₄×C₈, C₄³, C₄×C₁₆?

**Answer: no, in none of the six groups.** So none of the six rows can be a database lag of He–Wu Thm 5.3 (or of any PDS → SDS step
that needs a (64, 21, 8, 6) PDS).

- *Structural reason for the PCP route.* A PCP of degree r ≥ 3 and order 8 needs subgroups H₁, H₂, H₃ of order 8 meeting pairwise
  trivially; then G = H₁ × H₂ and H₃ is the graph of an isomorphism H₁ → H₂, so G ≅ H × H: only C₂⁶, C₂²×C₄², C₈×C₈ (the groups
  of N669 and the two other known rows). None of the six groups is of this form (R97 G6 found the same for N669's PCP).
- *Exhaustive computation for every PDS, not only PCP.* The eigenvalues 5, −3 are rational, so σ_t(χ(P)) = χ(P^(t)) gives P^(t) = P for
  every t prime to exp(G): P is a union of generator classes {g^t}. Two independent programs over these unions:
  `pds_milp.py` (MILP, scipy/HiGHS; χ_K(P) = −3 + 8y_K for each nontrivial dual class, |P| = 21; class sums from complex characters,
  rounded and asserted integral) and `pds_dfs.py` (branch and bound counting all solutions; class sums as exact Ramanujan sums, no
  floating point).
  - Validation: C₂⁶, C₂²×C₄², C₈×C₈ feasible, each solution re-checked as a PDS by direct difference counting; C₆₄ infeasible
    (no PDS in cyclic groups, Bridges–Mena / Ma). `pds_dfs.py` finds exactly 256 (64, 21, 8, 6) PDS in C₈×C₈, which matches Malandro–Smith
    2018 (library L15, arXiv:1811.11223, Table 2, n = 3: 256 PDS of size 42 = the complements, type PCP(3)c), opened. A first version
    of the Ramanujan sum was wrong and gave 0 in C₈×C₈; the check caught it.
  - Result: MILP INFEASIBLE in all six groups (C₄×C₁₆, C₂²×C₁₆, C₂×C₄×C₈ < 0.2 s; C₂³×C₈ 0.1 s; C₄³ 0.6 s; C₂⁴×C₄ 0.7 s); DFS count
    0 in C₄×C₁₆ (115 nodes), C₂²×C₁₆ (209), C₂×C₄×C₈ (114 387), C₂³×C₈ (210 671), C₄³ (56 202 132 nodes); C₂⁴×C₄: the generic DFS was too slow
    (stopped), so a third, structural program `pds_e4c4_split.py` decides it: characters with χ(z) = −1 (z = (0, 2)) vanish on every
    order-4 class {g, g + z}, so they see only A = P ∩ Ω (Ω = the involutions and 0); this forces (|A|, |B|) ∈ {(13, 4), (9, 6)} and
    ψ(B_E) ∈ {0, ±2}; A is then fixed by Fourier inversion (odd part 1_A(e) − 1_A(e + z), even part 1_A(e) + 1_A(e + z)). Result: 448
    admissible B_E, **0 solutions**. Controls in the same group: (64, 7, 6, 0) gives 275 and (64, 14, 6, 2) gives 7680, exactly the
    number of order-8 subgroups and of pairs of them meeting trivially (PCP(2)), counted by brute force in `subgroups8.py`.
    Outputs: `dfs_small.out`, `dfs_big.out` (exact counts per group).
- *Literature agreeing for C₄×C₁₆.* Malandro–Smith 2018 §1.2 (opened) cite Ma 1994 survey (DCC 4) Thm 5.6(b): no regular nontrivial
  PDS in a group whose Sylow p-subgroup is C_{p^a}×C_{p^b}, a ≠ b. Ma's survey itself not opened (paywalled): snippet-level.
- *Searches (2026-11-26) for a published (64, 21, 8, 6) PDS in these groups: none found.* Web: "partial difference sets abelian groups
  of order 64 classification Latin square type nonelementary"; "partial difference sets" "groups of order 64" (64,21,8,6). Brady 2024
  (arXiv:2406.09550, opened): order 64 only (64, 18, 2, 6); no (64, 21, 8, 6) data. Davis–Xiang 2004 and Sánchez Menchén et al. 2026
  (library L35, L22) are negative Latin-square type, not this type.

**Are our sets themselves P − {0}?** Partly: each of O120–O125 has exactly one coefficient −1, at 0 (`check_sets.py`, which also
re-verifies the SDS identity for all six), so D = P − 0 with |P| = 21. But P is **not** inverse-closed:
|P ∩ P^(−1)| = 15, 11, 9, 13, 7, 13 for O120…O125, and PP^(−1) has multiplicity 8 on P ∩ P^(−1), 7 on the symmetric difference, 6
elsewhere (this is just the SDS identity PP^(−1) = 15 + P + P^(−1) + 6G). So P is not a PDS, and He–Wu's proof (which uses
P^(−1) = P) does not apply. Translates and automorphisms keep P^(−1) ≠ P, so no equivalent form is a He–Wu set.

**Verdict, per group:** N670 (C₂⁴×C₄), N671 (C₂³×C₈), N673 (C₂²×C₁₆), N674 (C₂×C₄×C₈), N676 (C₄³), N677 (C₄×C₁₆): **NOT FOUND**, and the
lag hypothesis is ruled out (no (64, 21, 8, 6) PDS exists there). This holds only for the PDS → SDS route; other (64, 22, 6) SDS
constructions were checked by R96 z1, not here.

**Suggested credit line.** "(64, 22, 6) SDS in C₂⁴×C₄, C₂³×C₈, C₂²×C₁₆, C₂×C₄×C₈, C₄³, C₄×C₁₆: new (ours, search). Each has the shape
P − {0} of He–Wu's Thm 5.3, but with P ≠ P^(−1); no (64, 21, 8, 6) partial difference set exists in these groups (exhaustive
computation over rational unions; for C₄×C₁₆ also Ma 1994, Thm 5.6(b)), so Thm 5.3 does not give them."

## Item 2. C96, the cube rule (r ≤ 2w + 1): NOT FOUND; the Z₃⁴ precedent is Lander's, not Arasu's

**Statement (WT `claims/C96.md`).** n = p·m², p ≡ 1 (mod 3) prime, every prime of m ≡ 2 (mod 3), p = a² − ab + b², w = v₃(ab(a − b)).
If G has a quotient Z₃^r then r ≤ 2w + 1. Proof by one sign ε for all characters of H, the Frobenius congruence F³ ≡ s·[0] (mod 3),
inversion and Parseval; it holds for any integer function with |χ|² = n, independent of k, λ.

**How (81, 16, 3) on Z₃⁴ is excluded in print (opened).** Lander 1983, Table 6-1 (library text
`scratch/library/text/books/Lander_1983_Symmetric_Designs_An_Algebraic_Approach.txt`, l. ≈49408–49420): rows 46 (81) "NO, Ch. 5
Problem 10", 47 (3)(27) "NO, Ch. 5 Problem 11", 48 (9)² and 49 (3)²(9) blank (open), 50 (3)⁴ "NO, Ch. 4 Problem 22" (the OCR renders
"NO" as "00"; row 6, (16,6,2) cyclic, "00 Theorem 4.30", confirms the reading). Ch. 4 Problem 22 (l. ≈40972): regard Z₃⁴ as AG(4, 3);
by contraction every translate of a 3-dimensional subspace meets D in 3, 6 or 7 points; take a translate H with 3 points and count D in
the four hyperplane translates through those 3 points. That is an intersection-number (contraction) argument specific to (81, 16, 3),
not a rank bound and not a Frobenius/Eisenstein argument. Rows 46, 47 are multiplier exercises (13 is a multiplier; it acts trivially
on Z₃⁴, which is why that group needed another argument).

**Arasu 1986** (JCTA 43, 350–353; abstract opened at corescholar.libraries.wright.edu/math/598; full text not reached, ScienceDirect
403): settles the two remaining groups. Arasu 1988 ("More missing entries in Lander's table could be filled", snippet only) names them
Z₃×Z₃×Z₉ and Z₉×Z₉. Both have 3-rank ≤ 3, which the cube rule (n = 13: a = 4, b = 1, w = v₃(12) = 1, bound r ≤ 3) does not touch. So
C96's recorded credit "consistent with Arasu 1986" points at the wrong source: the one overlap with print is Lander's Z₃⁴ case.

**Search for the rule itself.** In addition to R96 n07's five searches and R92's four (none found): Lander ch. 4 (opened in full via the
library text: Thms 4.4–4.41, Lemmas 4.35–4.37, Cor 4.34): its rank bounds (Thm 4.33, Cor 4.34) need a self-conjugate m with m² | n,
i.e. 3 | n, the opposite of C96's 3 ∤ n; no bound on the 3-rank for 3 ∤ n. Web (2026-11-26): "difference set abelian group rank of
Sylow 3-subgroup bound n = p m^2 p ≡ 1 mod 3 Eisenstein integers ..." found nothing relevant (hits: Lander-conjecture papers for
p ∈ {2, 3} with 3 | n, Ma–Schmidt McFarland). arXiv:2007.07292 ("On difference sets with small λ", ar5iv opened): no (81, 16, 3),
no rank bound. Arasu–Xiang 1995 (JCD 3, multiplier survey) not reached (paywalled; snippet search found no rank statement).

**Verdict.** NOT FOUND (statement and argument), with CREDIT WRONG on the recorded pointer: replace "consistent with Arasu 1986" by
Lander's Table 6-1 / Ch. 4 Problem 22.

**Suggested credit line.** "New. The one previously known instance, no (81, 16, 3) difference set in Z₃⁴, is Lander 1983 (Table 6-1,
Ch. 4 Problem 22), by an intersection-number argument; Arasu 1986 treats Z₃×Z₃×Z₉ and Z₉×Z₉, outside the rule's range. Ingredients
classical: F³ ≡ F^(3) (mod 3), the splitting of p in Z[ω], Parseval."

## Item 3. C69 (slice lemma, rule P), C71 (rule W), C73 (ramified multiplier R, T6): NOT FOUND in Lander ch. 4–5; Arasu–Xiang / Arasu–Ma give nothing on these hypotheses

**Statements (WT `claims/C69.md`, `C71.md`, `C73.md`).** C69 (S): a : Z_p × V → Z with autocorrelation n[g = 0] + μ, p | n, p² ∤ n,
p ∤ |V| ⇒ p | |V|·(a_i ⋆ a_j)(g) − z_i z_j for all slices i, j and g ∈ V (equivalently, in F_p[V] every slice correlation a_i a_j^(−1)
is a constant multiple of V; the p² ∤ n step is the "exclusivity" via the Teichmüller lift). (P): no SDS when |G| = p·m, p ∤ m,
p ∥ n, m ≥ 3, m + 2 ≤ p. C71: slice-weight leaf test built on (S). C73: for p ∥ n, p ∤ m, any u ≡ 1 (mod p) that is a power of p
modulo the factors of V and a power of each other prime of n is a multiplier (no n₁ > λ condition), plus a translate fixing every slice.

**Lander 1983, read in full for ch. 4 and the multiplier statements of ch. 5 (library text, opened).**
- Ch. 4 has the same setting, G = P × Q with cyclic Sylow p and p | v, p | n, only in §4.6: Prop 4.29 (if p is semiprimitive mod
  exp Q, every self-orthogonal G-code over F_p dies under contraction by the subgroup P′ of order p) and Thm 4.30 (Sylow p not cyclic if
  p | v, p | n, p self-conjugate mod exp G); after it Lander conjectures that self-conjugacy can be dropped and proves only a p = 2
  substitute, Thm 4.31 (2^{2i} ∥ n, 2^i ∥ k). These need self-conjugacy or p = 2 with an even exponent; C69 needs neither, only p ∥ n
  (odd exponent), and concludes a slice-correlation congruence, not A_{P′} ≡ 0. Lemmas 4.35–4.37 and Thm 4.33 are Turyn-type
  (self-conjugate m, m² | n): not this. Thm 4.27 (−1-type numerical G/K-multiplier with t p^j ≡ −1): not this.
- Ch. 5 multiplier theorems: Thm 5.4 (Second Multiplier Theorem) needs t ≡ p_i^j (mod exp G) for each prime of n₁ and n₁ > λ, which
  cannot hold for p | v; Thms 5.6, 5.19–5.21, 5.24 (contracted) need n₁ > hλ or n₁ = n and give G/H-multipliers. None gives C73's
  u ≡ 1 (mod p) multiplier without a size condition.
- Ch. 4 Problems 20–22 (Ap contraction, slices mod p for a (4p²…) family with p ≡ 3 mod 4; (81, 16, 3) in Z₃⁴): contraction exercises
  with self-conjugate p or a fixed design, not the p ∥ n lemma.

**Other sources.**
- Pott 1995 (LNM 1601, library text, opened) Prop 1.2.12 / Cor 1.2.14 (Ma's lemma): for cyclic Sylow p, χ(A) ≡ 0 (mod p^r) for all
  relevant characters ⇒ A = p^r X + P′Y, i.e. all slices congruent mod p^r. That is the self-conjugate analogue of C69's conclusion;
  under p ∥ n the hypothesis χ(D) ≡ 0 (mod p) fails (v_𝔓(χ(D)) + v_𝔓̄(χ(D)) = p − 1), so Ma's lemma does not reach C69.
- Gordon–Schmidt 2016 Thm 3.1 (library L6, opened), which contains Arasu–Xiang 1995's multiplier theorem: t must satisfy t ≡ u^{f_u}
  (mod v*) or u self-conjugate for every prime u | n₁, and n₁/(v, n₁) > λ or condition (6). For u = p | v the first option is impossible
  ((v, t) = 1), and dividing by (v, n₁) removes p; so it gives nothing on C73's hypotheses (agrees with R95 F4). Arasu–Xiang 1995 itself:
  abstract only (corescholar.libraries.wright.edu/math/579 via search snippet).
- "Arasu–Ma 1998": two different papers carry this tag. (a) The library's L160, `scratch/library/text/papers/L160.txt` (opened), is
  in fact Arasu alone, "A reduction theorem for circulant weighing matrices", AJC 18 (1998) 111–114: Turyn's self-conjugacy theorem and
  Ma's lemma for CW(n, s²), so p² | n; not C69/C73 (the index's "authors to verify" should read Arasu). (b) Arasu–Ma, "Abelian difference
  sets without self-conjugacy", DCC 15 (1998) 223–230 (abstract opened, corescholar.libraries.wright.edu/math/568; full text not reached):
  McFarland sets of order 81, Sylow 3 elementary abelian, two Kopilovich-table entries; the setting there is p⁴ | n, not p ∥ n with
  p | v. Snippet-level: cannot exclude a lemma inside it.
- Web (2026-11-26): "multiplier theorem difference set "p divides v" prime exactly dividing n ramified Arasu Xiang 1995 ..." found
  nothing beyond the above. R95 F4's searches and R96 n04/n09 (Wilbrink 1985, Arasu 1987, Pott 1992, Klemm 1986 for the unramified
  exclusivity) stand.

**Verdicts.** C69: NOT FOUND (nearest: Lander §4.6 Prop 4.29/Thm 4.30, Thm 4.31 for p = 2; Ma's lemma as the self-conjugate analogue;
unramified exclusivity in Wilbrink/Arasu/Pott). C71: NOT FOUND (built on C69; contraction searches in the style of Lander ch. 4–5
problems). C73: NOT FOUND (stronger than Lander Thm 5.4 / Arasu–Xiang / GS Thm 3.1 on its hypotheses). No CREDIT WRONG; one record fix:
library L160 is Arasu (sole author), not Arasu–Ma.

**Suggested credit lines.** C69: "New. In Lander's setting (cyclic Sylow p, p | v, p | n; §4.6, Thm 4.30) the known results need p
self-conjugate (or p = 2, Thm 4.31); the slice lemma replaces this by p ∥ n. Compare Ma's lemma (Pott 1995 Cor 1.2.14)." C71: "New;
uses C69." C73: "New; the multiplier theorems of Lander (Thm 5.4), Arasu–Xiang 1995 and Gordon–Schmidt 2016 (Thm 3.1) do not apply when
the prime divides v."

## Scripts and outputs (this folder; for R-folder archiving)

- `pds_milp.py <n1,n2,...>`: MILP existence test for a regular (64, 21, 8, 6) PDS over unions of generator classes (scipy 1.17 HiGHS);
  re-checks any solution by difference counting.
- `pds_dfs.py <n1,n2,...>`: independent exact branch-and-bound count (Ramanujan sums, integer arithmetic). Validation: C₈×C₈ → 256
  (= Malandro–Smith Table 2), C₆₄ → 0. Outputs `dfs_small.out`, `dfs_big.out`, `dfs_22224.out`.
- `pds_e4c4_split.py k r s` (C₂⁴×C₄ only; `pds_e4c4.py`, `pds_e4c4_param.py` are slower first versions) and `subgroups8.py`
  (its control).
- `check_sets.py <WT problem folder>`: re-verifies O120–O125 as (64, 22, 6) SDS and tests the P − {0} form and P = P^(−1).
- Not order-64 inputs (my typos while running the MILP batch, ignore): (2,64), (2,2,2,4,4).

## Verdict

**FLAWED (credit records only; no statement broken).** C96's credit pointer is wrong: the in-print Z₃⁴ case of (81, 16, 3) is Lander
1983 (Table 6-1, Ch. 4 Problem 22, an intersection-number argument), and Arasu 1986 covers Z₃×Z₃×Z₉ and Z₉×Z₉, outside the rule's range.
The library record L160 is Arasu (sole author), AJC 18, not Arasu–Ma. Everything else **survives** as recorded: C69, C71, C73 and
the cube rule itself are NOT FOUND in Lander ch. 4–5, Pott 1995 §1.2, Gordon–Schmidt 2016 §3 (Arasu–Xiang 1995) or the Arasu–Ma 1998
abstract. The six B40 (64, 22, 6) rows N670, N671, N673, N674, N676, N677 are NOT FOUND, and they cannot be lags of He–Wu Thm 5.3:
no (64, 21, 8, 6) PDS exists in any of the six groups (two or three independent exhaustive programs per group, validated against
Malandro–Smith's C₈×C₈ count and subgroup counts). Our sets have He–Wu's P − {0} shape but with P ≠ P^(−1).
Caveats: Ma 1994, Arasu 1986/1988, Arasu–Xiang 1995 and Arasu–Ma 1998 (DCC) were seen only as abstracts or snippets; the item-1
conclusion covers the PDS → SDS route only (other constructions: R96 z1).
