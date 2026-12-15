# Referee notes on P2 (signed difference sets), 2026-11-27

Notes appended section by section while reading. Final ranked report at the end.

## Abstract and introduction (sections/abstract.tex, introduction.tex)

- Main theorem (Thm 1.1) is a COUNT: 18,983 of 22,459 open cases settled (18,505 none, 478 exist). A specialist does not
  read a count as a theorem; the mathematical content (which criteria, which families) is only "illustrated" by 3 bullets.
- The three bullets (Sylow-quotient divisibility, slice theorem p||n with |G|=pm, cube/3-rank bound) are a reasonable
  start, but there is no statement that the intro picks *the* main structural results; reader cannot tell which of the
  ~40 criteria matter most. No infinite families of existence stated up front; constructions get one sentence.
- CW(195,100) nonexistence (answers an open case of Arasu-Gordon-Zhang) is mentioned in one line; that is likely the
  single result a weighing-matrix specialist cares about most and deserves a theorem in the intro.
- 14 "corrections" (open cases already settled by published constructions) appear in one sentence; reader wants to know
  which constructions were missed and why.
- No sentence on WHY the 3,437 remaining cases are hard, nor what they look like (only a pointer).
- Abstract says nothing about what kind of new criteria (no single named result), so it reads as a table-update note.
- "Lean" claim: "Every one of them is settled by a theorem of Lean" -- fine, but the intro does not say what is NOT
  covered (correctness of transcription of Gordon's table, the definition HasSDS), only defers to Sec 4.

## Preliminaries (sections/preliminaries.tex)

- 211 lines, ~20 results quoted without proof; a catalogue. Many are stated in heavy generality (Leung-Schmidt with F(uw,n),
  Thm fbound) only to be used once. Reader skips it. Consider: keep in prelims only what is used by >1 new result;
  move the rest to where it is used, or to a table "tool -> source -> SDS extension needed? -> cases".
- "we say where the step from the source to signed difference sets needs a remark" -- but almost nowhere is that remark
  actually made in the prelims (e.g. Thm turyn, ma, selfconjvalue, mcfarland: is the extension to D with values in
  {0,+-1} and lambda != 0 really immediate? For lambda != 0 the trivial character term matters). A referee will ask
  for a one-paragraph general principle: everything that only uses |chi(D)|^2 = n for chi != chi_0 transfers verbatim.
  That single remark would replace many scattered "for signed difference sets [ref]" attributions.
- Source comments "% Cn" naming repository claims are invisible in the PDF; fine for authors, irrelevant to reader.

## Section 3 "New nonexistence criteria" (sections/results.tex, 977 lines, ~55% of the paper)

- ~45 numbered results in one section; structured by tool (support, Ma, p-group characters, multipliers, descent, lines,
  channels, slices). Each ends with "it settles N cases". Reads as a lab notebook: every lemma that closed some rows is
  promoted to a theorem, with equal weight. A referee will ask which of these are of independent interest.
- Genuinely interesting, general, clean results (candidates for the headline):
  * Thm 3.x slice lemma (thm:slice) + rule P (cor:ruleP): |G|=pm, p||n, 3<=m<=p-2 => no SDS. Clean, char-p group-algebra
    proof, a statement anybody can read. Also the "ramified multiplier theorem for p||n" (thm:ruleR) "strictly stronger
    than Miller / Arasu-Xiang on its hypotheses" -- a multiplier theorem is a big deal in this field; buried at the end.
  * thm:sylow (p-group quotient => p^{min(t,ceil(e/2))} | s). Clean.
  * thm:cube (3-rank bound from n = p m^2), sharp (Paley GF(27), GF(243)). Clean; sharpness is a selling point.
  * thm:parity (d(d-1) >= v-1 for v odd, lambda even) and its planar-zero-set consequence: elegant, elementary.
  * thm:inertia: no integer f on Z_{pe} with autocorrelation p[g=0]+mu (p,e odd primes) -- this is a "Lander conjecture
    for prime n"-type statement for integer-valued functions, strong and general. Underplayed (one paragraph mentions
    Lander's conjecture). This is possibly the most interesting statement to a specialist and deserves discussion:
    for D >= 0 it is known (Leung-Schmidt), for integer f it is new? Compare with known results on "n = p" CWs.
  * thm:pdsconverse + cor:fullweight: links k=v-1 SDS to PDS (Paley type / AJMP sporadic (243,22,1,2)); the exponent-27
    case is a nice small result.
  * thm:signedam / thm:intchannel / thm:confinement / thm:unram: generalizations of Arasu-Ma / Schmidt to signed setting.
  * prop:ruleq (m(m-1)n <= U(m^2-1)) and lem:pointmass (positivity from G-D giving the "second multiplier theorem"
    for SDS when n1 > v-2s+lambda): the latter is the natural SDS multiplier theorem and a reader would want it
    highlighted as such (the obstacle to multiplier theorems for SDS is exactly the lack of nonnegativity).
- Many other items are case-specific or certificate-specific: thm:twotorsion is a single parameter set (256,246,182);
  cor:fullweight(2) a single case; thm:periodpair restricted to r in {7,11}; the five "join" forms are described in
  bullets with no statement at all ("we use it in five forms, all ours as complete tests"); line 351-356 describes
  "three short arguments (inversion mod 27, ...)" in one sentence with no statement. A referee cannot evaluate
  claims "the rules are ours" for things that are never stated. Either state them or demote them to the method
  section / supplementary material as certificate types, not results.
- Attribution style: almost every result ends "we found it nowhere in print" / "the rule is ours". Repeated ~25 times;
  a specialist will discount these. Better: one novelty table (result | known special case | our extension).
- Proofs are compressed to the point of being hard to check for several items (thm:inertia, thm:lineblocks, prop:spike,
  thm:edge's (A1) condition "checked per case by a permutation of kernel lists"). Some hypotheses are "checked per case"
  (thm:edge A1; thm:confinement y_g equal; thm:intchannel signs) -- so these are not criteria in the usual sense, they
  are certificate schemes. Say so honestly and separate "theorem" from "per-case verified condition".
- No worked example except Example ex:n464. Almost no theorem is followed by a small illustrative case showing *why*
  it bites where He-Wu's obstructions do not. A referee wants, for 3-4 headline criteria, one concrete parameter set
  that only this criterion kills, with numbers.
- Notation collisions: in thm:periodpair `v = D_1 - D_2` clashes with v = |G|; `F` is used for fixed subgroup, Schmidt's
  F(m,n), a field, a contraction and a group (thm:periodpair G = F x Z_r); `m` is the number of minus points, a modulus,
  sqrt(n/p), |V|; `c` fibre size and also elements of V (thm:lineblocks, c in V). `\mu` is both v-2s+lambda and PDS param.
- Line 241: \lrows{DescentRows} is not defined in build/numbers.tex (no lrowsDescentRows), so the sentence prints an
  empty summand ("settle + 95 + 23 cases"). Check the PDF.

## Section 4 Method (sections/method.tex, 2 pages)

- The one search engine is described in one paragraph: no pruning bounds, no sizes (nodes, time, largest certificate),
  no statistics per criterion. Table 2 (tests) is a list of jargon ("marked counts", "line certificates", "rule D's
  knapsack", "verified Fincke-Pohst") that the text never defines. A referee cannot judge the computations.
- The Lean part is two paragraphs. Missing: what a certificate looks like for one concrete case (tiny worked example:
  the Lean statement, the data, the Boolean checker, the soundness theorem); build time; largest kernel evaluation.
- Trust gap stated but under-addressed: the 18,983 statements are generated by scripts from repository keys, and
  "independent reviews compared case by case" is vague. A bug in group construction would silently prove the wrong
  statement. Suggest a Lean-side sanity check (card and invariant factors) or an explicit independent cross-check.
- Appendix maps several QUOTED theorems to certificate-soundness lemmas (e.g. thm:leungschmidt -> not_hasSDS_of_inertiaRow,
  thm:turyn -> not_hasSDS_of_selfConj); so "formally verified" means the case results and the consequences used, not every
  stated theorem in its stated generality. Say precisely which statements are formalized as stated and which only through
  the special form a certificate uses. Title "formally verified in Lean" invites the stronger reading.

## Section 5 Constructions (sections/constructions.tex, 2 pages)

- 478 sets in 163 parameter triples (26 cyclic), computed from instances.csv at the baseline tag. Only Thms rdsminus,
  rdscomb (infinite families from relative difference sets) and Example pds are general; they give 7+19+... sets.
- 404 of 478 sets (Z96: 241, Z50: 163) sit in one table row "Searches of 2026-11-15/17: transfers..., orbit sets, norm-
  equation lists, block structures, channel joins". A dated lab-notebook row is not a method; the repository evidence for
  these rows also only says "found in the rounds: constructions/join/ant/structure". A referee will ask: which method
  produced which set, and is there a general statement behind the transfers (a "transfer lemma" across groups with the same
  cyclic quotient would explain e.g. (32,20,4) existing in 6 groups of order 32)? This is where new infinite families or
  general existence statements could come from, and it is the biggest missing "interesting" part on the existence side.
- No table of the new existence cases (parameter triples and groups). Gordon (L1, Table 1) prints sporadic sets; He-Wu print
  theirs. At least the 163 triples with their groups should be in the paper or a supplement; one example (25,12,1) is printed
  with no comment on its structure (automorphisms, relation to a family: (q^2,(q^2-1)/2,1)?).
- No structural analysis of the sets: genuinely signed (|N|>0) vs DS-like; automorphism/multiplier groups; equivalence classes;
  whether the numerical-multiplier conjecture analogue holds on the 1,124 known sets. Cheap and interesting.

## Section 6 Results by criterion (sections/tables.tex, reach.tex)

- Table 3 credits "the first criterion whose Lean certificate settles it": chronology, not mathematics. Sums of internal IDs
  ("3,858 + 2,213 + 1,387 + 132") are meaningless to readers (Z-numbers are repository Solution IDs).
- The reach table (Table 5) is the most informative device in the paper and the right idea; it needs: He-Wu's four criteria as
  baseline rows; and "unique reach" (cases ONLY this criterion kills among those scanned) to show which new criteria are
  necessary. Without it, a referee cannot tell whether e.g. rule P (reach 704) adds anything beyond the box bound.
- The quantitative message hidden here: of 18,505 nonexistence results, roughly 7,600 are Turyn/moments/box and 4,200 multiplier
  orbit exhaustion, i.e. the majority are classical tools applied systematically with the coefficient bounds. The intro should
  say this with numbers; it is honest and it frames what the new criteria add.
- CW(195,100) (an open case of a published CW table) and the 14+1 corrections are buried in "Results by criterion". Move the CW
  result to the intro/a theorem of its own. Remark "it also follows from CW(65,25) by halving": Z_195 has no element of order 2;
  it is division by 2 of the contraction to Z_65 (Y in {0,+-2}), not Thm halving. Ask: does the machinery settle any of the
  remaining AGZ open CW cases (AGZ 22, Tan 2026 settled 8)?
- Accounting does not close in the text: 22,459 - 18,983 = 3,476, but 3,437 are open. The gap is 14 corrections + 19 other
  Lean-checked rows (leanOther = 33) + 6 decided upstream (gordonOwn); macros \leanOther, \gordonOwn exist in numbers.tex but are
  unused. Add a flow table: start -> He-Wu -> this paper (none/exists) -> corrections -> upstream -> open.

## Section 7 Open cases (sections/open.tex, <1 page)

- Too short; gives band counts, not reasons. The stated reason ("too many candidate vectors for a search whose certificate
  Lean's kernel can check in reasonable memory") is a limitation of the certification pipeline, not of mathematics.
- "For some of them our searches find no SDS; we do not count these as settled": how many? A design-theory reader will want this
  number (computationally excluded, not certified) - it is what Gordon's repository would record.
- The smallest open cases admit a sharp explanation that the paper does not give: (45,33,2) and (45,36,5) in Z3xZ15 have n = 31
  with gcd(v,n)=1, but 31 = 1 mod 15 = exp G, so the numerical multiplier is trivial; (48,42,6), (60,20,4), (60,48,32) have
  gcd(v,n) > 1 and square n (no self-conjugacy obstruction). A short typology of the 3,437 (trivial multiplier mod exp G /
  gcd>1 / n square / ...) with one worked smallest case would explain "why hard" and point to what tool is missing.
- 1,139 open cases have gcd(v,n) = 1: why do multipliers not finish them? Not said.
- The NL_n(n/2+1) question is a nice open problem; it is the only "open question" posed. A Conclusion/Problems section with
  2-4 conjectures backed by the near-complete table would be valuable (see report).

## Comparison with He-Wu (library L3) and Gordon (L1)

- He-Wu: a contributions table up front (Type | Result | Main idea | Consequence: cases), an Example after each theorem with a
  small case that the new criterion kills and the previous one does not (Examples 3.4, 4.3, 4.6, 4.8), a pinned database
  snapshot (sds.json) stated in the intro, a short Conclusion with directions. P2 has none of these four.
- Gordon: constructions as named infinite families with small examples, plus a table of sporadic sets (Table 1). P2 prints one
  set and lists none of the 163 new triples.
- Literature search 2026-11-27 ("signed difference sets" arXiv 2026): only He-Wu (arXiv 2608.22936) and an unrelated signed-
  sumset paper; no competing SDS paper found. Tan 2026 (L16) settles 8 of AGZ's 22 open CWs; CW(195,100) is not among them.

## Final ranked report: see the hand-back message (same content).

## Referee report (final)

Summary. The paper takes Gordon's table of SDS cases (v<500) after He-Wu (22,459 open) and settles 18,983: 18,505 none, 478
exist, each case Lean-checked. Nonexistence comes from (a) classical tools (Turyn, Ma, multipliers, field descent, ILS, Tan)
moved to SDS and applied systematically with the contraction bounds, and (b) about 40 new criteria. Existence comes mostly from
computer searches plus two RDS families. Also: CW(195,100) does not exist; 14+1 corrections to the repository.

Major issues, ranked:
1. Main results are a count, not theorems. State Theorems A-E in the intro (slice lemma/rule P + p||n multiplier; Sylow
   divisibility + sharp cube rule; positivity via G-D (multiplier theorem, complement and parity bounds); inertia theorem for
   integer functions on Z_pe; RDS families; CW(195,100)); name two in the abstract; add a He-Wu-style contributions table.
2. Section 3 is a catalogue: 15 of 30 pages, ~45 items of equal weight mixing general theorems, certificate templates,
   single-case theorems and unstated "rules". Split into tiers; move templates and per-case arguments to an appendix or
   supplement; state or drop what is only described (blocks' three arguments, rule D, the five joins, T(q,r), rule T).
3. What the new criteria add is not shown. Say that about three quarters come from classical tools (my estimate from Table 3);
   add unique reach and He-Wu baseline rows to the reach table; add a worked example per headline criterion.
4. The existence side is thin: 404/478 sets in one dated row; no table of the 163 triples; no transfer lemma; no structure.
5. Open cases: no typology, no count of the cases searched but not certified, no conjectures, no Conclusion.
6. Scope beyond SDS untested: the criteria are about integer group-ring elements; run them on AGZ/Tan CW tables and the DS
   repository. CW(195,100) is the one instance and is buried in Section 6.
7. Verification scope: state which theorems are formalized as stated vs only through certificate lemmas; worked certificate
   example; transcription cross-check; statistics; pinned versions of Gordon's repository.
