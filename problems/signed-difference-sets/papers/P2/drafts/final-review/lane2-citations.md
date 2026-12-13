# Lane 2: citations of P2 (final review)

Reviewer: lane 2 (citations), 2026-12-13. PDF: `P2-review.pdf` (125 pages). Sources: `main.tex`, `sections/*.tex`,
`figures/*.tex`, the generators (`existence.py`, `census.py`, `overview.py`) with their data
(`data/existence/credits.tsv`, `data/census/written.tsv`), `refs.bib`.

Scripts (in `lane2-citations/`): `cites.py` lists every `\cite` with file, line and pinpoint (output `cites.tsv`);
`ctx.py` prints the source lines around each citation of a key; `pdftext.py` extracts the text of a downloaded
open-access PDF and lists its numbered statements. Downloaded copies were kept outside the repository (scratchpad)
and never executed. Two helper agents read part of the sources (batches A and B below, named per row); I read the
rest myself. Earlier decisions in `review-decisions.md` and `reviews/_reviews.md` were read first; nothing below
repeats a point recorded there as fixed, unless the PDF still shows the problem.

## Summary

No citation is wrong in the sense of a wrong work, a wrong number pointing to a different statement, or a false
attribution. Of 91 references, 59 could be opened (some only as an author preprint or arXiv version) and every
pinpoint checked in them exists and says what the sentence needs, with the exceptions listed under Findings: 2
overclaimed, 6 unclear, 11 minor. No "[?]" in the PDF. 32 references could not be opened (list at the end).

## Inventory (check 4)

- 374 `\cite` occurrences in the sources (tex and generators); 86 distinct keys in the tex files, and 5 more
  (`singer38`, `whiteman62`, `ipatov`, `ding-helleseth98`, `koval`) only through `data/existence/credits.tsv`
  (Table 15). The PDF prints 91 references, [1] to [91].
- No citation prints as "[?]" (whole text extraction searched, pages 1 to 118).
- Every reference [1] to [91] is cited somewhere in pages 1 to 118 (checked by number).
- `refs.bib` has 102 entries; 11 are never cited and so not printed (finding M1).
- `overview.py` also holds citation tuples (`Known`, `Item`), but its tables are not in the PDF (keys such as `bjl`
  that only it uses do not appear in the reference list); not reviewed further.

## Bibliography data (check 3)

All 59 DOIs of the cited entries were looked up on Crossref (api.crossref.org, batch filter by DOI, 2026-12-13).
Authors, title, journal, volume, pages and year agree with `refs.bib` for every one, except `ma-schmidt-jcta` (title,
M2). `bhatia-davis`'s DOI 10.2307/2589180 is a valid alias of 10.1080/00029890.2000.12005203. Entries without a DOI:
`panasenko-shalaginov` lacks volume and pages (M3); `abn` agrees with Tan's reference list and the journal PDF;
`christian-shader` agrees with Crossref (EJC 11(1), N1); `lean4` and `mathlib` agree with Crossref (CADE 28, LNCS
12699, 625-635; CPP 2020, 367-381); `lehmer53`, `arasu98`, `arasu-seberry`, `arasu-hollon`, `akks10`,
`goryainov-shalaginov` agree with the journal first pages (helper A). Missing issue numbers (`agz` no. 5,
`arasu-ma01` no. 2, `ma94` no. 4, `ma-schmidt-jcta` no. 2, `schmidt-jaco` no. 3, `dgs71` no. 5, `turyn` no. 1,
`ajmp` no. 1, `ding-helleseth98` no. 2, `gordon-rdscw` no. 2) are optional fields and not reported as findings.

Non-journal sources: Gordon's repositories, checked on GitHub: `gordon-db` commit e3bf810 (24 April 2026),
`gordon-db-0363d5b` commit 0363d5b (12 November 2026, title "Add files via upload", body "Final update to SDS dataset,
code.", as quoted), `gordon-ds-db` e936aab, `gordon-cw-db` a0b0e52, `gordon-rds-db` ed71b70 (all 12 November 2026;
"Version 1.0" of the RDS repository not seen). Zenodo records: `johnson-sds` versions 1.0 (24543368, 25 November,
old title as quoted), 1.1 (24643024, 29 November), 1.2 (24842630, 4 December), concept DOI 24543367, all as in the
bib (but see M6); `johnson-p3`, `johnson-p2b`, `johnson-135`, `johnson-method` (4 December 2026, version 1, DOIs as in
the bib; the method preprint describes dataset v1.1, as the bib says); `gokanakonda` (13 September 2026, v1.0.0),
`masselot` (12 August 2026, v1.0; the GitHub link redirects correctly), `koval` (7 October 2026). `4ndrxxs`: commit
c2dc261 of 28 November 2026, repository archived, `lean-toolchain` v4.36.0, as in the bib. ProofXiv: note A, version
1 of 16 November 2026, PDF says "run and submitted by Aleksandr Bersenev" (as in the bib), author line "Claude (AI
model by Anthropic)"; note B, 19 November 2026, "GPT-6 (OpenAI), operated by bay-astra2" (as in the bib).

## Table of citations checked

Verdicts: C confirmed, P partly (see the finding), X could not open (listed under "Not checked"). Versions: the
version I or a helper read. "Helper A/B": read by the helper agent of that batch. Counts are citation occurrences.

| [#] key | n | pinpoints cited | verdict | version read, notes |
|---|---|---|---|---|
| [1] 4ndrxxs | 11 | none | C (9), X (2) | README and commits at c2dc261: p<w and p<2s (= p^2<2n), none with n/p<=30 except v=p, multiplier with p‖n. The slice case i=j (primeonce.tex:159, 211) is in the Lean files, not read |
| [2] ang-ma05 | 1 | Thm 2.5 | X | |
| [3] arasu-wilbrink | 1 | none | X | |
| [4] arasu89 | 1 | none | C (indirect) | Gordon 2022 arXiv v1 p. 1 describes Arasu's orbit argument |
| [5] arasu98 | 3 | Thm 4(i), Thm 4 | C (2), P (1) | journal PDF (AJC), helper A; P: O2 |
| [6] abn | 1 | Thm 3.4 | C | journal PDF, helper A |
| [7] adj95 | 2 | none | X | |
| [8] arasu-dillon | 2 (+1 table) | Thm 2.9 (Table 15) | X | |
| [9] agz | 11 | Lemma 2.5, Thm 4.1, Table 10, §2, Algorithm 1 | C | arXiv 1908.08447v3 (as the bib says); Table 10 lists CW(195,100), Table 9 contracts it to Z39 with multiplier 5 and 6 candidates; see O1 |
| [10] arasu-hollon | 5 | Thm 2.1, Table 14 | C | journal PDF, helper A |
| [11] ajmp | 2 | Thm 1.1, Lemma 2.1 | X | |
| [12] akks10 | 1 (+1 table) | Thm 4 | C | journal PDF, helper A |
| [13] almnr06 | 2 (+1 table) | Thm 2.1, Thm 2.3 | X | akks10 p. 45 calls Thm 2.3 the doubling (helper B) |
| [14] arasu-ma98 | 1 | Lemma 1 | X | Leung-Schmidt quote Result 2.5 "from [1, Lemma 1]" |
| [15] arasu-ma-jspi01 | 1 | Thm 2 | X | |
| [16] arasu-ma01 | 13 | Prop 2.1, 2.2, 2.3, Lemma 3.2, Thm 3.1, 3.11 | X | no free copy (helper B) |
| [17] arasu-seberry | 7 | Thm 1(iii), 1(iv), Thm 3, Thm 12, Cor 1 | C | journal PDF, helper A |
| [18] arasu-xiang | 2 | none | X | quoted form in Arasu-Seberry Thm 12 confirmed |
| [19] baumert | 3 | Thm 4.3 | X | |
| [20] bvls73 | 2 (+1 table) | none | X | |
| [21] bhatia-davis | 1 | none | X | bib data C (Crossref) |
| [22] bose-connor | 1 | none | X | bib data C |
| [23] calderbank-kantor | 2 (+2 table) | none | C | journal scan (Kantor's page), helper B; M9 |
| [24] christian-shader | 1 | p. 1 | C | EJC, helper A |
| [25] davis-jedwab | 4 (+1 table) | pp. 22-23, p. 24, Thm 2.4 | C | author preprint (SFU), helper A; journal pages not checked; M10 |
| [26] lean4 | 2 | none | C | Crossref |
| [27] dgs71 | 4 | Thm 2.1, §2 remark (ii) | C | journal PDF, helper A |
| [28] dillon85 | 1 | §4 | X | |
| [29] ding-helleseth98 | table | none | X | bib data C |
| [30] ebert85 | 1 | Thm 3 and §5 | C | journal PDF, helper A |
| [31] flss | 1 | proof of Thm 5.1, Rem 5.2 | C | author preprint 11 Sept 2013, helper A |
| [32] fmx | 5 | Table 1, §4.3 with Lemma 2.5 | C | arXiv 1409.8350v2 and journal PDF (same numbering), helper B; the seven cyclic cases on p. 66 are exactly Table 1 rows; see U3 |
| [33] gokanakonda | 6 (+3 table) | Thm 2.2, 2.4, 3.1 | C | Zenodo PDF v1.0.0; see U1, M5 |
| [34] gordon-ds-db | 2 | file, commit | C | GitHub |
| [35] gordon-cw-db | 2 | file, commit | C | GitHub |
| [36] gordon-rds-db | 1 | file, commit | C | GitHub ("Version 1.0" not seen) |
| [37] gordon-db | 2 | v1.2, commit | C | GitHub |
| [38] gordon-db-0363d5b | 8 | commit | C | GitHub |
| [39] gordon20 | 4 | Lemma 1, Thm 2, §4 | C (§4), P (numbering) | arXiv 2007.07292v1: §4 excludes the order-4^t biplanes in cyclic groups up to order 2^30 (t<=15); U2 |
| [40] gordon | 21 (+2 table) | Lemma 1.1, Prop 2.1, 2.2, 2.3, Thm 5.1, Lemma 5.2 (8), Table 1, §1, §3, §5 | C (20), P (3) | arXiv 2212.10630v1; Table 1 has (20,11,2), (51,19,3), (104,29,4), (78,53,28); P: O1 |
| [41] gordon-rdscw | 1 | Thm 12 | C | arXiv 2501.14924v2 |
| [42] gordon-schmidt | 9 | Thm 3.1, §2.3, Results 1.1, 1.3, 1.4, 2.2, 2.3, Conj 1.2 | C | author preprint 30 Sept 2015, helper B; M11 |
| [43] goryainov-shalaginov | 2 | none | C, P | SEMR journal PDF, helper A; U5 |
| [44] hagita-schmidt | 1 (+1 table) | Lemma 4.2, Thm 4.6 | C | author preprint (undated), helper B; Thm 4.6 is the folding theorem |
| [45] hall-ryser51 | 1 | none | C | journal PDF, helper A |
| [46] hcg | 7 (+3 table) | Lemma 3.1, Thm 4.1, Prop 5.5(2), §3, §5 | C | arXiv 2306.05631v1; (421,316,25) fits Prop 5.5(2) (f=105, 421=15^2+14^2) |
| [47] he-wu | 12 (+2 table) | Lemma 4.1, (4.2)-(4.3), Thm 3.2, 4.2, 4.4 (proof), Cor 4.5, Thm 5.3 (and proof), 5.6 | C (10), P (2) | arXiv 2608.22936v2; 45,364 = 45,361 + 3 of 67,823 as in the paper; M7, M8 |
| [48] hrs | 4 | Thm 4 | X | |
| [49] huczynska-kalayci | 1 | appendix | C | arXiv 2605.19596v1, helper B |
| [50] iiams | 2 | §2, Thm 4.8 | X | |
| [51] ils | 2 | §2 | X | |
| [52] ipatov | table | none | X | |
| [53] johnsen64 | 2 | Thm 3.4 | C | journal PDF, helper A |
| [54] johnson-method | 2 | none | C | Zenodo PDF (4 Dec 2026) |
| [55] johnson-p3 | 29 | Lemma 3.2, 4.1, 6.4, 7.2(I)(L)(M), 7.3, 8.1, Thm 3.3, 4.2-4.4, 5.1, 7.4(a)(b)(c), 8.2(a)(b), 9.1, Prop 3.5, 6.2, 6.5, 7.6, 8.6, 10.2, Comp 10.3, Ex 7.5(ii), Cor 8.7 | C | Zenodo PDF (4 Dec 2026); every number exists and matches (Ex 7.5(ii) is G-2{0,1,4,6} on Z13; Thm 9.1 is the Legendre-symbol classification; Thm 5.1 is 6|s|+k<=3v+4λ) |
| [56] johnson-sds | 18 (+5 table) | none | C (bib), X (content) | Zenodo versions; "first public in his dataset" claims need the dataset files by version, not checked; M6 |
| [57] johnson-135 | 4 | Thms A-D | C | Zenodo PDF |
| [58] johnson-p2b | 10 (+4 table) | Thm 2.5, Cor 2.6, Thm 3.6, Rem 3.7, Thm 5.5, 6.1, 6.6, Cor 6.8 | C | Zenodo PDF; parameters recomputed: Thm 5.5 gives (125,32,7), (343,58,9); Thm 6.1 gives (63,39,3), (432,360,36); Cor 6.8 gives (208,108,8), (312,112,12) |
| [59] koval | table | Construction 5.4 | C | Zenodo PDF: cyclotomic (324,136,58,56) PDS in F4 x F81 |
| [60] lander | 6 | Lemmas 4.35, 4.36, Thm 5.6, 5.10, §4.2 | X | |
| [61] lehmer53 | 2 | none | C | journal PDF, helper A |
| [62] lms10 | 2 | Thm 1.3, 1.3(ii) | C, P | author preprint 23 Feb 2009, helper B; U6 |
| [63] leung-ma-schmidt14 | 3 | Thm 1.4, Result 1.3, §5 | C | author preprint, helper A |
| [64] leung-schmidt | 6 | Result 2.5, Thms A, B, Def 2.6 | C | author preprint, helper B |
| [65] li-momihara | 1 | Table 1 | C | arXiv 2507.18045v1, helper B |
| [66] ma-thesis | 1 | none | X | |
| [67] ma94 | 2 (+1 table) | none | X | |
| [68] ma-schmidt | 3 | Lemma 3.2 | C | journal scan (Schmidt's page), helper B |
| [69] ma-schmidt-jcta | 2 | Lemma 2.3, Thm 3.2 | C | journal scan, helper A; M2 |
| [70] malandro-smith | 1 (+2 table) | none | C | arXiv 1811.11223v1 (abstract level), helper B |
| [71] masselot | 4 | none | C (bib), X (content) | Zenodo record and GitHub; census content not checked; U1, M5 |
| [72] mcfarland-thesis | 3 | Thm 6 | X | the quoted forms (Gordon-Schmidt Result 1.4, Miller Thm 6, Gordon Thm 5.1, Tan Result 3.2) confirmed |
| [73] mcfarland90 | 1 | none | X | Miller §3 describes the result as quoted |
| [74] miller | 7 | §3, Thm 6, Thm 7, proof of Thm 1 | C | arXiv 2511.10231v1 |
| [75] paley33 | 1 | none | X | bib data C |
| [76] panasenko-shalaginov | 1 | none | C | arXiv 2109.12805v3, helper B; M3 |
| [77] polhill09 | 2 | Thm 5.2, Cor 6.1, p. 276 | X | |
| [78] pott | 19 | many | X | |
| [79] proofxiv-a | 6 (+2 table) | Prop 4.6, Prop 5.1 | C | ProofXiv PDF (v1); Prop 4.6 items 6-8 are the PCP and hyperoval cases of Table 15; see U4, M7 |
| [80] proofxiv-b | 5 | Thm 1, Cor 2 | C | ProofXiv PDF (19 Nov 2026); Cor 2 covers order 343 for even λ |
| [81] schmidt-jaco | 1 | Lemma 4.2 | C | author preprint 5.6.1996, helper B |
| [82] schmidt-lnm | 3 | Thms 2.2.8, 2.3.2 | X | |
| [83] schmidt-smith | 1 | proof of Lemma 6.2 | C | author preprint 22 Aug 2012, helper A |
| [84] singer38 | table | none | X | bib data C |
| [85] tan | 16 | Result 2.3, 2.7, 2.12, 3.2, Def 2.10, 3.1, Lemma 3.3, Thm 3.4, 4.3, 4.6, 4.10, proof of 4.22, Table 4 | C | arXiv 1610.01914v4 |
| [86] tan26 | 2 | Lemma 2.5, Thm 4.3 | C | arXiv 2608.18468v2 |
| [87] mathlib | 2 | none | C | Crossref |
| [88] turyn | 15 | Lemma 3, 5, 8, Thm 2, 6, Cor 1, p. 334 | C (14), P (1) | journal PDF (msp.org), helper A; P: M8 |
| [89] wallis-whiteman | 2 | §2 | C | journal PDF, helper A (credit to Geramita-Geramita-Wallis as the paper says) |
| [90] whiteman62 | table | none | X | bib data C |
| [91] wilbrink | 1 | none | X | |

## Findings

Ranked as in ADRIAN.md. Page = PDF page.

### Wrong

None found.

### Overclaimed

**O1. A search technique attributed to Gordon §5 that §5 does not describe.** PDF p. 99; `sections/searches.tex`
lines 83-84 and 92-93. Line 92: "found by meeting in the middle as in Gordon's searches [40, §5]". Gordon's §5
(arXiv v1) describes the orbit array of Arasu, Gordon and Zhang's Algorithm 1 and the use of a multiplier group;
neither Gordon nor AGZ mentions meeting in the middle. Line 84 says the contraction-and-lift search with a pruning
bound and lexicographically least images "is the method of Gordon [40, §5], after Algorithm 1 of [9]"; the
pruning and the canonical images are not in either source. Algorithm 1 is in AGZ §5, not §2. Why it matters: Gordon
reads this page; a method should not be put in his paper that is not there. Fix (line 92): "found by meeting in the
middle, on the orbit array of Gordon's searches~\cite[\S5]{gordon}". Fix (line 84): "It extends the method of
Gordon~\cite[\S5]{gordon} and Algorithm~1 of Arasu, Gordon and Zhang~\cite[\S5]{agz}." (The journal version of
[40] was not seen; if its §5 differs, check there.)

**O2. "This splitting is due to Arasu".** PDF p. 21; `sections/characters.tex` lines 389-391. The paper says that for
circulant weighing matrices the splitting D = (1+[h])Z + (1-[h])T "is due to Arasu [5, Thm. 4]". Arasu's Theorem 4
(journal PDF, read by helper A) gives only the halved contraction, part (a); the decomposition with T appears in the
proof of Schmidt and Smith's Lemma 6.2 and in the proof of Tan's Theorem 4.22 (both checked). Fix: "For circulant
weighing matrices, part~(a) is Arasu's reduction theorem~\cite[Thm.~4]{arasu98}; the splitting is in the proofs
of~\cite[Lemma~6.2]{schmidt-smith} and~\cite[Thm.~4.22]{tan}."

### Unclear or unidiomatic

**U1. The AI-use remark names some sources and not others.** PDF p. 111; `sections/tables.tex` lines 82-84, and the
notes of `refs.bib` entries `gokanakonda`, `masselot`. The paper says "The ProofXiv notes, Johnson's dataset and his
preprints were generated with AI tools, as their deposits state", and the bib notes say so for those entries only.
Gokanakonda's note is headed "AI-assisted research note" and says that ChatGPT generated the mathematical derivations
and software; Masselot's repository has a file `AI_USE.md` saying that OpenAI Codex was used extensively for
strategies, code and drafts, with the human author responsible. 4ndrxxs's README says nothing. A reader (and
Gordon) will take the sentence to mean that only Johnson and the ProofXiv notes used AI; that is unequal treatment
of the sources. Fix: "The ProofXiv notes, Johnson's dataset and his preprints were generated with AI tools, as
their deposits state; Gokanakonda's note was produced with ChatGPT and Masselot's archive with OpenAI Codex as an
assistant, as they state." Add to the bib notes: `gokanakonda`: "AI-assisted research note (ChatGPT), as the
preprint states"; `masselot`: "produced with OpenAI Codex as an assistant, as the repository states".

**U2. Gordon 2022: the cited numbers are not those of the arXiv copy the bib points to.** PDF p. 46 (twice) and
p. 86; `sections/multipliers.tex` lines 469 and 503, `sections/technical.tex` line 586. The paper cites "[39,
Lemma 1]" and "[39, Thm. 2]"; the bib entry gives arXiv:2007.07292, whose only version (v1) numbers with one
counter: Theorem 1 (the (352,27,2) case), Lemma 2 (the orbits under m^s), Theorem 3 (the count). An earlier log
(`credit-checks-log.md`) says the journal version numbers them Lemma 1 and Theorem 2; I could not open the journal.
Content matches. Fix: add to the note of `gordon20`: "numbering of the journal version; Lemma~2 and Theorem~3 in
arXiv:2007.07292v1", as is done for `agz`.

**U3. "The sets of Feng, Momihara and Xiang ... not among the sets of this paper".** PDF p. 108;
`sections/tables.tex` lines 60-61. Section 9 (p. 62) says that the sets with parameters (127,109,90) and
(217,193,168) "of two sets of Table 14" (Table 14: "the sets of this paper") were first recorded by FMX [32, §4.3];
`data/cases.tsv` lists N3486 and N11650 with first public record "literature 2016". The sentence on p. 108 reads as if
no FMX set is among ours. Fix: "The sets of Feng, Momihara and Xiang's Table~1~\cite{fmx} that we verify are
published, and not among the sets of this paper (Section~\ref{sec:corrections}); the sets $(127,109,90)$ and
$(217,193,168)$ of Table~\ref{tab:triples} are of the kind of~\cite[\S4.3]{fmx} (Section~...)".

**U4. Support parity: the step in ProofXiv note A is not credited.** PDF p. 12; `sections/counting.tex` lines
34-35. The paper says the theorem and Corollary 3.2 "are also in [80, Thm. 1], and the case d = 2 is in [79, Prop.
5.1]". Note A's Lemma 2.2(3) ("Support parity") already states c_y ≡ λ (mod 2) for the support, from which the
covering statement follows in one line, and note B itself says "Support parity and a two-zero proof already appear
in Lemma 2.2 and Proposition 5.1" of note A. Fair credit to A needs the lemma named. Fix: "... are also
in~\cite[Thm.~1]{proofxiv-b}; the parity step is~\cite[Lemma~2.2(3)]{proofxiv-a}, and the case $d = 2$
is~\cite[Prop.~5.1]{proofxiv-a}." (Whether Table 16's first-public record for support parity should move is for
lane 4/5; R118 assigned it to B.)

**U5. Divisible design graphs: the group and "two graphs are known".** PDF p. 71; `sections/census.tex` lines
272-274. Goryainov-Shalaginov's table lists two Cayley-Deza graphs (32,15,7,6) on a group labelled "(C4xC4):C2", a
GAP-style label that fits more than one group of order 32, and it does not say that these are the two known divisible
design graphs (helper A, SEMR journal PDF). "(Z4 x Z4) ⋊ Z2" therefore says more than the source. Fix: "two graphs
are known, both Cayley graphs of a non-abelian group of order~$32$ (labelled $(C_4\times C_4):C_2$
in~\cite{goryainov-shalaginov})", and give the source of "two graphs are known" (Panasenko-Shalaginov do not say it
either).

**U6. "The second family of Leung, Ma and Schmidt".** PDF p. 70; `sections/census.tex` lines 258-259. For p = 2,
LMS Theorem 1.3 gives either (i) v ≡ λ ≡ 2 (mod 4) or (ii) the parameters (9·2^(2t-1)-2, 3·2^(2t-1), 2^(2t-1));
(i) is a condition, not a family, so "second family" is loose (helper B, preprint of 23 Feb 2009). Fix: "the case
$t = 5$ of the parameters in~\cite[Thm.~1.3(ii)]{lms10}".

### Minor

**M1. Eleven unused bib entries.** `refs.bib`: `almnr`, `bjl`, `dissett` (note "Title to verify"), `gordon-26`
("personal communication"), `hall47`, `jedwab-li`, `kohnert`, `mcfarland-ma90`, `mcfarland-rice`, `mcfarland89` (no
pages), `polhill08`. Not printed, but they carry stale notes the decisions (Cv7) said should go. Fix: delete them.

**M2. `ma-schmidt-jcta` title.** PDF p. 123, [69]. Crossref and the first page: "The structure of the abelian groups
containing McFarland difference sets". Fix: insert "the".

**M3. `panasenko-shalaginov` incomplete.** PDF p. 124, [76]: "J. Combin. Des. (2022), arXiv:2109.12805". Crossref:
J. Combin. Des. 30 (2022), no. 4, 205-219, doi:10.1002/jcd.21818. Fix: add volume, number, pages, DOI.

**M4. arXiv versions not named where the numbering was checked.** `he-wu` (pinpoints match v2, 20 Sept 2026),
`tan26` (v2), `miller` (v1), `huczynska-kalayci` (v1), `li-momihara` (v1). Preprint numbering can change. Fix: add
"numbering as in arXiv vN" to these notes, as for `agz`.

**M5. Zenodo concept DOI with a version label.** [33] gives doi:10.5281/zenodo.22741543 (the concept DOI) with
"Version 1.0.0", whose own DOI is 10.5281/zenodo.22741544; [71] gives 21901580 with "Version 1.0", whose DOI is
21901581. Johnson's entries use version DOIs. Fix: give the version DOIs (or say "all versions").

**M6. Johnson's dataset has moved on.** [56] cites versions 1.0 to 1.2; Zenodo lists 14 versions, the latest 1.12 of
13 December 2026 (1.3 on 7 December). The paper's counts use 1.2 (decision of 2026-12-06), which is legitimate, but
the entry does not say so. Fix: add to the note "version~1.2 is the version counted in this paper".

**M7. Result 2.1 (translates and -D).** PDF p. 8; `sections/preliminaries.tex` line 75: "see the proof of [47,
Thm. 4.4]". He and Wu's proof treats translates only; both translates and -D are ProofXiv A's Lemma 2.2(2). Fix:
"see the proof of~\cite[Thm.~4.4]{he-wu} and~\cite[Lemma~2.2(2)]{proofxiv-a}" (or no source: the fact is trivial).

**M8. "Part (a) with r = 1 is [47, Thm. 4.2], for difference sets [88, Thm. 2]".** PDF p. 25;
`sections/characters.tex` line 539. Both sources state only that n is a square; part (a) also has N | s + mT (here
trivial, since s^2 = n + λv). Fix: "The first clause of part~(a) with $r = 1$ is ...".

**M9. Calderbank-Kantor without a pinpoint.** PDF p. 58; `sections/constructions.tex` lines 132, 145. The two
partial difference sets used (sizes 18/45 and 102/153) are the examples FE1 (q = 2, l = 3) and CY1 of
Calderbank-Kantor (helper B). Fix: cite "\cite[FE1, CY1]{calderbank-kantor}".

**M10. Davis-Jedwab p. 24.** PDF p. 58; `sections/constructions.tex` line 103. In the author preprint the
divisibility "m divides |G| and m | a" is stated for h > 1; the citing sentence omits the condition. Journal page
not checked. Fix: check against the journal and add "for $h>1$" if it applies there too.

**M11. Gordon-Schmidt Thm 3.1 printed with a floor.** PDF p. 37; `sections/multipliers.tex` line 15. The paper writes
M(n(v,n1)/n1, ⌊k(v,n1)/n1⌋); the source (preprint of 30 Sept 2015) has k(v,n1)/n1 without a floor (helper B). Harmless
if M(m,b) only uses ⌊b⌋, but the quotation should match. Fix: match the source or say "(with $b$ rounded down)".

## Checks (5): "also in", "in part in", "first public in"

- "also in" for the slice congruences, Corollary 5.4 and Theorem 5.6 against 4ndrxxs: the bounds p < w and p^2 < 2n
  are in the README (as p < 2s with n = ps); fair. The case i = j of the slice congruences is in the Lean files,
  not read (not checked).
- "also in Johnson [55, Prop. 8.6] as its case t ≡ 1 (mod p)": Prop 8.6 asks t to be a square modulo p; the case
  t ≡ 1 is included; fair. "also in Johnson [55, Thm. 8.2]" (technical.tex:888), "a weaker form of Johnson's [55,
  Lemma 7.3, Thm. 7.4(a)]", "the case v_q(v) = 1 of his divisibility lemma [55, Lemma 7.2(L)]": the statements exist
  and have the stated scope; fair.
- "also in Johnson [58, Thm. 2.5, Cor. 2.6]" (transfer): Thm 2.5 is the block criterion, Cor 2.6 the transfer; fair.
- "the ProofXiv note [79, Prop. 4.6]" for the PCP and hyperoval sets: items 6-8 of Prop 4.6; fair. ProofXiv A
  also says it does not claim those eight cases as new, which matches the paper's "also".
- "also in" for support parity: see U4.
- "first public in his dataset [56]" (several places): needs the content of each dataset version; not checked here.
- "first recorded ... by Feng, Momihara and Xiang [32, §4.3 with Lemma 2.5]" (p. 62): fair (helper B: FMX give the
  parameters through three-valued Gauss periods; they call only (q, N) = (4, 7) a circulant weighing matrix and do
  not use the term signed difference set, which the paper does not claim).

## Not checked (could not open)

`adj95`, `ajmp`, `almnr06`, `ang-ma05`, `arasu-dillon`, `arasu-ma98`, `arasu-ma-jspi01`, `arasu-ma01` (13
citations), `arasu-wilbrink`, `arasu-xiang`, `baumert`, `bhatia-davis`, `bose-connor`, `bvls73`, `dillon85`,
`ding-helleseth98`, `hrs`, `iiams`, `ils`, `ipatov`, `lander`, `ma-thesis`, `ma94`, `mcfarland-thesis`, `mcfarland90`,
`paley33`, `polhill09`, `pott` (19 citations), `schmidt-lnm`, `singer38`, `whiteman62`, `wilbrink`. For all of them
with a DOI the bib data agree with Crossref. Paywalled publisher pages (ScienceDirect refused automated access;
Springer, Wiley, JSTOR paywalls) were not used. The content of `johnson-sds` and `masselot` (the datasets) was not
checked, only their records.

## Checked and found correct

- Every pinpoint of the 59 opened sources listed as C above, including all 29 citations of Johnson's P3, all 21 of
  Gordon 2023, all 16 of Tan 2018, all 15 of Turyn (one partly, M8), all 12 of He and Wu, all 11 of AGZ.
- Parameters behind citations recomputed: Gordon's Prop 2.3 at v = 419, 243, 343; the m = 2, 3, 4 sets of the
  relative-difference-set construction against Gordon's Table 1; HCG Prop 5.5(2) at q = 421 and Thm 4.1 at m = 2;
  He-Wu's PCP parameters (64,21,8,6) and (64,22,6); Gokanakonda's Thms 2.2, 2.4 at q = 4; Johnson's Thms 5.5, 6.1
  and Cor 6.8; He-Wu's counts 45,361 + 3 = 45,364 of 67,823; Gordon 2022 §4 "order up to 2^30" = t <= 15.
- Bibliography data of all cited DOIs (Crossref), of the Zenodo, GitHub and ProofXiv records, as listed above.
- No "[?]", no duplicate keys, every printed reference cited.

## Not covered

- The journal versions of preprint-read sources (Gordon 2022, FMX, FLSS, Schmidt-Smith, Leung-Ma-Schmidt 2010 and
  2014, Leung-Schmidt, Gordon-Schmidt, Hagita-Schmidt, Schmidt 1997, Davis-Jedwab): numbering was checked in the
  version named; journal numbering may differ.
- Whether each source's hypotheses carry over to signed difference sets where the paper says "the proof carries
  over" (lane 1).
- First-public-record claims per case (data in `cases.tsv`, lanes 4 and 5).
- The citation tuples in `overview.py` (not printed in the PDF).
