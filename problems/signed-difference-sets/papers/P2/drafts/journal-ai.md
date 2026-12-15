# Journal AI policies (research notes, 2026-11-29)

Raw pages saved (curl) in the session scratchpad `web/`. Quotes below are verbatim from the fetched HTML unless marked "summary".

## Electronic Journal of Combinatorics (EJC)

- URLs: https://www.combinatorics.org/ojs/index.php/eljc/about (AI Policy section),
  https://www.combinatorics.org/ojs/index.php/eljc/about/submissions (submission checklist). Both accessed OK.
- Policy (about page, "Artificial Intelligence Policy"):
  > E-JC acknowledges that artificial intelligence can be of assistance in researching and writing mathematics. However, authors remain fully responsible for what is submitted, including checking all proofs and details. If you use AI to assist in finding a proof or an argument, you must check it yourself and provide enough detail in your paper to allow another human to check it. You must also ensure that prior work is properly referenced, since AI often takes ideas from previous publications without attribution and sometimes suggests fictitious citations. Also, if you use AI to help to improve the writing, great care must be taken to ensure that each sentence conveys the intended meaning. [...] The acceptability of your paper for publication will always be decided by a human. However, once your paper has passed the refereeing process and is under consideration for publication, the editors may ask a large language model (LLM) for a final check.
- Submission checklist (verified, verbatim):
  > The authors have read the Artificial Intelligence Policy and have adhered to it. If you obtained any proof using AI, do not proceed unless you rewrote the proof in your own words and can vouch for every step. Papers mostly written by AI without thorough checking by humans will not be accepted. The authors agree that the editors may use AI for a final check before publication in accordance with the Artificial Intelligence Policy.
- Category: AI-assisted allowed only with human rewriting + vouching for every step. AI-written papers rejected.
- Formal verification: not mentioned. Lean does not substitute for "you must check it yourself".
- Non-mathematician author with AI content: not feasible (must rewrite proofs and vouch for every step).
- OA: "E-JC is free for both authors and readers." (diamond)
- Length: "There is no page limit, so include all relevant details."
- Also: no author may have submitted another EJC paper within the last 3 calendar months.

## Combinatorial Theory (eScholarship, diamond OA)

- URLs tried: https://combinatorial-theory.org/policies (301 -> eScholarship), https://escholarship.org/uc/combinatorial_theory/policies and .../authorGuidelines: COULD NOT ACCESS (JS app; curl gets CloudFront 403, WebFetch gets empty page).
- Read instead the policy PDFs linked from the policies page (eScholarship cms-assets): Conflict of Interest policy (1 p.) and Constitution (8 p.). Neither mentions AI, LLMs, computer proofs or length.
- Web search for a CT AI policy: none found. eScholarship (publisher) AI policy: none found by search.
- Status: NO SPECIFIC AI POLICY FOUND (with the caveat that the HTML guideline pages could not be read).
- OA: diamond, CC-BY, no fees (search summary of policies page; DOAJ-listed).
- Constitution: "a journal run for and by mathematicians"; scope incl. Algebraic, Enumerative ... Combinatorics. Double-anonymous review; arXiv allowed.
- Length: not found.

## Discrete Analysis (arXiv overlay, diamond)

- URLs: https://discreteanalysisjournal.com/for-authors , https://discreteanalysisjournal.com/pages/1044-policies , /about. Text read from the JSON embedded in the Scholastica pages (WebFetch sees an empty page).
- AI: NO AI POLICY of its own (no mention of AI/LLM anywhere on for-authors, policies, about). It requires posting on arXiv first, so arXiv's AI rules apply upstream.
- Authorship (policies, Duties of Authors): "Those named as authors of a paper should have made a substantial contribution to the paper, or to a more general project of which the paper is a part, and anybody who has made such a contribution should be offered authorship."
- Correctness: "publication in Discrete Analysis should not be considered an absolute guarantee of correctness"; editors "may be satisfied with indirect evidence that a paper is likely to be correct".
- Formal verification: not mentioned.
- OA: "there are no charges for authors (and obviously none for readers...)"; CC-BY; member of Free Journal Network; fair open access.
- Length: no limit stated.
- SCOPE: "articles that are analytical in flavour but that also have an impact on the study of discrete structures" (harmonic analysis, additive combinatorics, extremal/probabilistic ...). Algebraic design theory / difference sets census is a poor scope fit. Very selective (editorial-board-wide decision, "genuine interest to the editors").

## Algebraic Combinatorics (ALCO; Centre Mersenne, diamond, Free Journal Network)

- URLs: https://alco.centre-mersenne.org/page/journal-policy_en/ (AI section), https://alco.centre-mersenne.org/page/instructions-for-authors/ ("Authors should also be aware of the Journal Ethics and Editorial Policies, which include a policy on AI use."), https://alco.centre-mersenne.org/page/submit-a-paper/. All accessed OK.
- Policy (Journal Policy, "Artificial intelligence"), verbatim:
  > Algebraic Combinatorics acknowledges that artificial intelligence can be of assistance in researching and writing mathematics. However, authors remain fully responsible for what is submitted, including checking all proofs and details and properly referencing prior work. If you use AI to assist in finding a proof or an argument, you must check it yourself and provide enough detail in your paper to allow another human to check it. As AI may not reliably reference existing literature, you must also ensure that your arguments include appropriate attributions. If you use AI to help improve your writing, great care must be taken to ensure that each sentence conveys the intended meaning. In line with the Leiden Declaration on Artificial Intelligence and Mathematics, any AI use must be disclosed within the paper, unless it was only used for clerical tasks.
- Authorship: "It is expected that all authors listed on a submitted paper contributed substantially to its production, and have given their consent for its submission."
- Computer proofs: "Authors whose papers include results based on experimental data and/or computer-assisted proofs are encouraged to include relevant code or data allowing reproducibility. The journal allows authors to include auxiliary files for each article". No mention of formal verification/proof assistants.
- Submit page: "The journal does not typically publish new proofs of known results." "submissions from authors who have another paper under review are discouraged."
- Category: AI allowed with disclosure, but the author must check every AI proof personally ("you must check it yourself"). Same wording family as EJC, no "rewrite in own words" clause, no "mostly written by AI ... not accepted" clause.
- OA: "CC-BY 4.0. The journal charges no fees for authors nor for readers." Publisher: The Combinatorics Consortium (tccpublishing.org).
- Length: no limit found; "possibly more [review time] depending on the length of the article".

## Leiden Declaration on AI and Mathematics (2 June 2026, endorsed by IMU) - context

- URL: https://leidendeclaration.ai/ (DOI 10.5281/zenodo.20302944). Cited by ALCO's policy.
- "Retain the responsibility for correctness: When automated techniques are employed in published mathematical research, the responsibility for the correctness and adequacy of the arguments and results, as well as for the completeness and accuracy of citations to relevant prior work, remains exclusively with the human authors."
- "Affirm the humanity of authorship: Credit and responsibility continue to belong to humans ... should not be given to automated systems."
- "Disclose tool use: ... including large language models, machine learning systems, proof assistants, and other mathematical software. Include a 'Tool and computational resource disclosure' section in your papers".
- "Support the needs of reviewing: ... providing formal proofs where feasible and appropriate."
- To organizations, "Maintain standards of rigor: ... requiring human descriptions of central arguments obtained by automated tools, insisting on formal verification when appropriate, cross-checking theoretical and computational results, or external pre-submission review."
- "Welcome new contributors: ... researchers from other disciplines ... we ask those entering our field to approach it with respect for our values".
- Also warns: unreliable arguments "applies not only to informal arguments, but also to formalizations, where the difficulty lies in the translation between computer-encoded and human presentations of concepts" -> statement fidelity (Lean statements match the paper's theorems) is the point referees will press.

## Ars Mathematica Contemporanea (AMC; Univ. of Primorska, diamond)

- URLs: https://amc-journal.eu/index.php/amc/about , https://amc-journal.eu/index.php/amc/about/submissions , /announcement. All accessed OK.
- AI: NO AI POLICY. No occurrence of "intelligence", "AI", "LLM", "ChatGPT" on about, submissions, announcements. Publisher (University of Primorska) has no publishing AI policy found by search; only a university-wide AI guidance doc for teaching/research (https://www.ceresai.upr.si/wp-content/uploads/2025/05/Perspectives-of-the-University-of-Primorska-on-the-Use-of-Artificial-Intelligence-1.pdf, not a journal policy; not read in full).
- Authorship (about): "Authorship should be limited to those who have made significant contributions to the submission. All individuals who have made significant contributions should be listed as co-authors. [...] Authors are responsible for ensuring the accuracy and integrity of their work. All authors should agree to the submission of the manuscript and take responsibility for its content."
- Data: research-data-management notes (supports open data/code). No formal-verification mention.
- OA: "diamond (platinum) open access journal in which neither the authors nor the readers incur any costs"; CC-BY 4.0.
- Scope: "favors themes that combine at least two different fields of mathematics ... discrete mathematics with ... algebra, geometry ..." -> SDS (groups + designs + character theory) fits.
- Length: no limit stated; "extensions possible for longer articles" (referee time).

## The Art of Discrete and Applied Mathematics (ADAM; AMC's sister, diamond)

- URLs: https://adam-journal.eu/index.php/ADAM/about , /about/submissions , /announcement. Accessed OK.
- AI: NO AI POLICY (no mention). Same authorship policy text as AMC (verbatim same).
- OA: "platinum open access ... in which neither the authors nor the readers incur any costs".
- Length (about, verbatim): "publishing high-quality articles of arbitrary length ... Short notes are welcome, as well as extra long articles with numerous drawings, tables or long proofs. Articles may be accompanied by computer programs and data." -> best length/census fit of all.
- Reputation: young (2018), lower profile than AMC/EJC/ALCO.

## Australasian Journal of Combinatorics (AJC; diamond)

- URLs: https://ajc.maths.uq.edu.au/author-guidelines (AI Policy), https://ajc.maths.uq.edu.au/submissions-notice (Nov 2026 notice), /about. Accessed OK.
- Policy (Author Guidelines, "Artificial Intelligence (AI) Policy"), verbatim:
  > The Australasian Journal of Combinatorics recognises that AI tools can legitimately assist with aspects of mathematical research and writing, including copy-editing, proofreading, grammar checking, and general language improvement. However, any use of AI in preparing a submission must be disclosed in detail, generally in the Acknowledgements section. The overall direction and mathematical substance of a submission must be driven by the authors, not by AI. While AI may contribute useful steps in an argument, authors must not simply delegate mathematical work to an AI tool and present the results as their own. If AI has assisted in developing or checking any parts of a proof or argument, authors must verify every step themselves and ensure that the paper contains sufficient detail for another human to check it independently. Authors must also verify the accuracy of citations and attributions, since AI tools frequently misattribute ideas and sometimes generate fictitious references. The mathematical research literature is more than a record of known results. [...] Finally, authors remain fully responsible for all submitted content.
- Category: disclosure required AND substance must be human-driven AND every step verified by the authors. Most restrictive on substance ("must not simply delegate mathematical work to an AI tool").
- Notice "Rising Submissions and Editorial Practice", November 2026 (verbatim excerpts): "we are now rejecting about 80% of submissions without external refereeing"; "the paper that catalogues combinatorial values, or constructs combinatorial objects (graphs, designs, etc.) with particular properties. Unless the problem is very widely studied and the constructions are themselves new, these will almost certainly be rejected."
- OA: "Publication is free of charge for authors, and all published papers are freely available" (diamond, Fair OA, Free Journal Network).
- Length: no limit found. Formal verification: not mentioned.
- Verdict: does not fit (AI-driven substance banned; census-type content discouraged).

## Designs, Codes and Cryptography (DCC; Springer, hybrid)

- No DCC-specific AI policy; journal guidelines carry Springer's standard LLM paragraph and point to Springer-wide policy.
- URL journal: https://link.springer.com/journal/10623/submission-guidelines (accessed OK). Verbatim:
  > Large Language Models (LLMs), such as ChatGPT, do not currently satisfy our authorship criteria. Notably an attribution of authorship carries with it accountability for the work, which cannot be effectively applied to LLMs. Use of an LLM should be properly documented in the Methods section (and if a Methods section is not available, in a suitable alternative part) of the manuscript. The use of an LLM (or other AI-tool) for "AI assisted copy editing" purposes does not need to be declared. [...] In all cases, there must be human accountability for the final version of the text and agreement from the authors that the edits reflect their original work.
- URL publisher: https://www.springer.com/gp/editorial-policies/artificial-intelligence--ai-/25428500 (accessed OK; new "risk-assessment framework"). Verbatim excerpts:
  > AI is treated as a supporting technology. Scholarly judgement, accountability, and responsibility always remain human.
  > Human accountability is non-transferable. Accountability for scholarly content, evaluation, and editorial decisions cannot be delegated to AI systems. AI may support, but must not replace, scholarly judgement. AI can assist clarity, efficiency, and exploration, but must not determine conclusions, evaluations, or decisions.
  > Amber - Exercise caution: ... AI does introduce new intellectual content and requires verification and oversight ... Permitted with human oversight, verification, and transparency through disclosure.
  > Red - Not permitted: AI use that is opaque or replaces accountable human contribution, generates unverifiable outputs ... Author, reviewer or editorial responsibility has been delegated to AI ... Examples: Generating hypotheses, analyses or conclusions and presenting them as human-derived ... Using an LLM to generate core research reasoning without disclosure ...
  > Authors: Remain fully accountable for originality, accuracy, and integrity. Disclose AI use for trust and transparency.
- Category: AI-generated content allowed with disclosure + human accountability; ambiguous whether "AI did the mathematics" is Amber (disclosed, verified, human oversight) or Red ("replaces accountable human contribution"). Lean helps on "verifiable outputs". No formal verification mention.
- OA: hybrid; free to publish subscription; OA via APC ("Selecting the Open Access option will require an Article Processing Fee"). Not free to read by default (author can post arXiv preprint).
- Length: no page limit in guidelines (only "the length of your article" affects review time). DCC publishes long papers routinely.
- Peer review: single-blind.

## Journal of Combinatorial Designs (JCD; Wiley, hybrid)

- Journal author-guidelines page https://onlinelibrary.wiley.com/page/journal/15206610/homepage/forauthors.html: COULD NOT ACCESS (403 to WebFetch; curl got a 5.6 KB stub). Search found no JCD-specific AI text. => only Wiley publisher-wide policy known.
- Wiley publisher-wide, https://authorservices.wiley.com/ethics-guidelines/index.html (accessed OK), verbatim:
  > Authors remain fully accountable for their submissions and any tools or sources they use.
  > Disclosure: If an author has used AI Technology to substantially edit, develop, or translate any part of a manuscript, its use must be described transparently and integrated into the manuscript [...] Authors remain fully responsible for the accuracy of any information provided by the AI Technology [...] these tools cannot fulfil the role of an author and must not be listed as one on an article.
- Wiley "Using AI tools in your research", https://www.wiley.com/en-us/publish/article/ai-guidelines/ (accessed OK), verbatim:
  > Human oversight: Authors may only use AI Technology as a companion to their writing process, not a replacement. As always, authors must take full responsibility for the accuracy of all content, and verify that all claims, citations, references, and analyses are aligned with their expertise and research. Before including AI-generated content in their Material, authors must carefully review it to ensure the final work reflects their expertise, voice, and originality
  > Disclosure: Authors should maintain documentation of all AI Technology used, including its purpose, whether it impacted key arguments or conclusions, and how they personally reviewed and verified AI-generated content. Authors must disclose the use of AI Technologies when submitting
  > [copyright] Where AI Technologies are used, there must be sufficient human contribution of creative, express[ive ...]
- Category: disclosure allowed, but "companion ... not a replacement" and "aligned with their expertise" -> AI-produced mathematics by a non-expert sits badly.
- Formal verification: not mentioned. OA: hybrid (subscription; OnlineOpen APC) - from general knowledge, not verified on the blocked page. Length: not verified.

## arXiv

- URLs: https://info.arxiv.org/help/moderation/index.html (AI policy section, accessed OK), https://info.arxiv.org/help/endorsement.html (accessed OK).
- "Policy for authors' use of generative AI language tools" (moderation page), verbatim:
  > [...] we: continue to require authors to report in their work any significant use of sophisticated tools, such as instruments and software; we now include in particular text-to-text generative AI among those that should be reported consistent with subject standards for methodology. remind all colleagues that by signing their name as an author of a paper, they each individually take full responsibility for all its contents, irrespective of how the contents were generated. If generative AI language tools generate inappropriate language, plagiarized content, biased content, errors, mistakes, incorrect references, or misleading content, and that output is included in scientific works, it is the responsibility of the author(s). generative AI language tools should not be listed as an author
- Category: AI-generated content allowed with disclosure; human author takes full responsibility. No requirement that the human personally checked every step - but see the ban below.
- May 2026 "one-strike" rule (NOT found on info.arxiv.org pages I read; secondary sources only: CASRAI https://casrai.org/news/arxiv-one-year-ban-unchecked-ai-content , THE, 404 Media, TechCrunch 2026-05-16): authors whose submissions show "incontrovertible evidence" of unchecked AI-generated content (hallucinated references, leftover chatbot meta-commentary, unedited placeholder instructions) get a one-year ban, then subsequent submissions must first be accepted at a reputable peer-reviewed venue. Applies arXiv-wide per CASRAI; moderator flag + section-chair confirmation; appealable. "It is not a ban on using AI tools" (CASRAI).
- Scholarly interest (moderation page): may be declined if it "lacks originality, novelty, significance"; "Submissions in need of significant review and revision may also be declined." Appeals: "In some cases, we may require that a paper be accepted for publication in a conventional journal before" [it is posted].
- Rate: "Each author may submit up to two new submissions per calendar month with a limit of three active submissions."
- Endorsement (verbatim): "arXiv requires that users be endorsed before submitting their first paper to arXiv or a new category." Auto-endorsement possible with an institutional email + claimed papers; "Alternatively you can seek personal endorsement from an established arXiv author." Endorser duty: "You should not endorse the author if the author is unfamiliar with the basic facts of the field, or if the work is entirely disconnected with current work in the area." -> a non-affiliated non-mathematician needs a personal endorser in math (math.CO); a mathematician co-author who is an arXiv author can submit instead.
- Formal verification: not mentioned. Ancillary files (code) supported (https://info.arxiv.org/help/ancillary_files.html - not read).

## Annals of Formalized Mathematics (AFM; exists, founded 2024, first papers 2025; MathOA, Episciences overlay, diamond)

- URLs: https://afm.episciences.org/page/aims-and-scope , https://afm.episciences.org/page/instructions-for-authors , https://afm.episciences.org/page/publishing-policies . All accessed OK.
- Instructions for authors, verbatim:
  > Authors are responsible for the correctness and completeness of the arguments in the paper, and for a good-faith effort to cite the work on which theirs builds. All AFM submissions must correspond to a formal artifact and papers should discuss connnections between informal text and formal statements in the artifact. At least the main result(s) must explicitly link to specific code in the artifact.
  > Only human-authored manuscripts are accepted. All manuscripts must contain a disclosure discussing whether AI tools have been used while preparing the manuscript, the code, or both. If this is the case, we require authors to provide details of the tools and the tasks for which they were used. We require authors to disclose all funding sources related to the submitted work, including subsidized access to tools and/or software.
- Aims and scope, verbatim:
  > Papers published by the AFM contain mathematical novelty or new insight into the theory or use of proof assistants. Papers describing (manual or AI-assisted) formalizations of known results, without this insight, are not in scope. [...] Papers should be written for a mathematical audience and evaluated on their relevance to the field of mathematics. [...] We expect papers to be accompanied by formal proof artifacts. In the absence of formal proof artifacts, mathematical insight gained through the application of artificial intelligence tools is not considered within the scope of the AFM. Proof auditing, the act of checking that formal statements correspond correctly to their informal counterparts, is a difficult and inherently human part of reviewing formalized mathematics. We expect authors to make these correspondences clear, highlighting and explaining potential mismatches, and linking informal statements to formal statements as often as is appropriate.
- Reading: AI-generated mathematics/Lean code is explicitly in scope WHEN backed by formal artifacts ("Novelty of the mathematics: Is the subject of the formalization a new or recent result?" is a listed virtue). But the MANUSCRIPT must be human-authored. So: AI proofs OK (Lean is the guarantee), AI-written text not OK.
- Submission: deposit first on HAL, arXiv or Zenodo (Zenodo avoids arXiv endorsement!). Artifact open source; SWHID requested.
- OA: "There is no charge to publish in the journal or to access published papers." Diamond, CC-BY 4.0. Single-blind.
- Length: no limit stated. Code blocks in text discouraged ("not necessary to reproduce a substantial part of the code artifact").
- Reputation: new, small, but strong board (advisory board incl. leading formalization people per search summary); the venue where Lean is the central credential.

## Journal of Automated Reasoning (JAR; Springer, hybrid)

- URL: https://link.springer.com/journal/10817/submission-guidelines (accessed OK). Same Springer LLM paragraph as DCC (verbatim identical; see DCC) + Springer-wide risk framework. No JAR-specific AI policy. No formal-verification-specific AI rule.
- OA: hybrid (Open Choice APC). Length: no limit in guidelines. Scope: automated reasoning / formal methods; the combinatorics would be secondary - fits only a formalization-methods paper (how the census was certified in Lean), not the math paper.

## ITP (Interactive Theorem Proving; LIPIcs, Dagstuhl)

- ITP 2027 CFP not yet published (only a call for bids found). ITP 2026 CFP https://itp-conference-2026.github.io/cfp (accessed OK): topics include "sound methods for using AI in proof discovery"; "Regular papers must: be no more than 16 pages in length excluding bibliographic references, not include an appendix, and be in LIPIcs format"; short papers 6 pp.; "accompanied by anonymised supplementary material containing verifiable evidence ... such as the source files of a formalization"; lightweight double-blind.
- AI policy = Dagstuhl Publishing's (LIPIcs page https://www.dagstuhl.de/en/publishing/series/details/lipics -> https://drops.dagstuhl.de/docs/gen-ai, accessed OK), verbatim:
  > GenAI tools can support scientific and editorial work, but they cannot replace human judgement. Authors and editors retain full ethical, legal, and intellectual responsibility for all submitted and published content. GenAI systems cannot be credited as authors or co-authors.
  > General rule: All GenAI use must be critically reviewed and verified by humans, and authors remain responsible for the accuracy, traceability, and sourcing of all content. [...] Examples of GenAI uses that are not permitted include: generating references and citations, or generating substantial text without review.
  > Any substantive use of Generative AI -- such as for generating text, analyzing data, creating images, or interpreting scientific findings -- must be fully disclosed. [...] include: Type and purpose of use; Extent of human review and editorial control
- OA: LIPIcs is gold OA, CC-BY; APC 80 EUR per paper charged to the conference, "We do not charge individual authors."
- Length: 16 pp. -> a 45-60 pp. paper does not fit; only a companion paper on the formalization.

## CPP 2027 (Certified Programs and Proofs; ACM SIGPLAN, with POPL)

- URL: https://popl27.sigplan.org/home/CPP-2027 (accessed OK). Paper deadline was Sep 10, 2026 (passed); next is CPP 2028.
- AI POLICY (verbatim):
  > CPP will follow the ACM policy on the use of AI in preparing papers [...] authors can use AI tools in preparing their papers, with the conditions: - That these systems do not plagiarize, misrepresent, or falsify content in ACM submissions. - That the resulting work in its totality is an accurate representation of the authors' underlying work and novel intellectual contributions and is not primarily the result of the tool's generative capabilities. - That the authors accept responsibility for the veracity and correctness of all material in their Work, including any computer-generated material. Especially with the rapid growth in AI-assisted proofs and autoformalization, we expect that you, like us, are concerned about the volume and quality of papers submitted to CPP. We thus ask authors to strictly respect the above mentioned policies, as the PC is entitled to desk reject papers that fail them.
- ACM policy pages (https://www.acm.org/publications/policies/new-acm-policy-on-authorship and /frequently-asked-questions): COULD NOT ACCESS (403 / empty); relied on CPP's quotation of it.
- "not primarily the result of the tool's generative capabilities" -> our work (AI did the math) conflicts with this.
- Length: "should not exceed 12 pages, including tables and figures, but excluding bibliography and clearly marked appendices." OA: proceedings via SIGPLAN OpenTOC (free) + ACM DL (ACM is now fully OA).

## Summary verdicts (for this paper: AI-produced math + text, human non-mathematician, Lean-verified, 45-60 pp.)

| Venue | Verdict as is | With a vouching mathematician co-author |
| --- | --- | --- |
| EJC | does not fit ("rewrote the proof in your own words and can vouch for every step") | fits with conditions (co-author must rewrite AI proofs in own words; text must not be "mostly written by AI without thorough checking") |
| Combinatorial Theory | unknown (no AI policy found; pages blocked); ask editors | fits (likely) |
| Discrete Analysis | no AI policy, but out of scope (analytic flavour) | still poor scope |
| ALCO | does not fit ("you must check it yourself") | fits with disclosure in paper (Leiden-style) |
| AMC | no AI policy; possible with disclosure, editor's call | fits |
| ADAM | no AI policy; "arbitrary length", data/programs welcome; editor's call | fits |
| AJC | does not fit (substance must be author-driven; census papers "almost certainly be rejected") | still does not fit (AI-driven substance; census) |
| DCC (Springer) | fits with conditions on paper; red line "replaces accountable human contribution"; not free to read | fits; hybrid OA (APC) |
| JCD (Wiley) | weak ("companion ... not a replacement", "aligned with their expertise"); page blocked | fits; hybrid |
| AFM | fits with conditions: Lean artifact is the core; AI math in scope; BUT "Only human-authored manuscripts" -> human must write the text | fits (co-author can write) |
| JAR | Springer policy; scope = formalization methods only | companion paper |
| ITP/CPP | 16 / 12 pp. limits; CPP: "not primarily the result of the tool's generative capabilities" | companion short paper only |
| arXiv | allowed with disclosure + full responsibility; needs endorsement; one-strike ban for unchecked AI output | co-author (arXiv author) solves endorsement |
