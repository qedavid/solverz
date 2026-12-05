# Audit C: loose ends from the conversation and the status records (2026-12-03)

Read-only audit. Sources: the session log `cb000c5c-…jsonl` (extract and scripts in `scratch/audit-c/`, git-ignored),
`state.md`, `papers/P2/roadmap.md`, `drafts/open-items.md`, `drafts/handoff.md`, `drafts/handoff-2026-12-01.md`,
`drafts/fix/appA-carry.md`, `papers/_papers.md`, `journal.md` (2026-11-30 to 12-02), `solutions.md`, the writers'
reports (`drafts/fix/s02-preliminaries.md`, `s03`-`s11-report.md`, `appA1`, `appA2`, `appBC-report.md`).

Status words: DONE (where), RECORDED (open, and written in the plan: where), SUPERSEDED (by what), LOST (neither done
nor in the plan). "The plan" = the ten items of `drafts/handoff.md` plus `roadmap.md` plus the Lean/compute list of
`open-items.md`. The WP1-WP5 decisions (2026-11-30/12-01) and the structure-review decisions are listed here only as
blocks: their item-by-item check is audit B (`B-content.md`) and audit A.

## Coverage

- The log starts 2026-11-29 15:00 (a compaction summary); the conversation before that is in another transcript
  (`6f845d3f-…jsonl`, named in the first summary), not audited here. The first summary's pending list was read.
- Extracted and read in full: 352 user messages (about 40 of them are "[Request interrupted]", "continue" or repeats;
  6 are pasted drafts of the user's Zulip post), 208 dialog answers, 22 tool rejections with feedback, the 4 compaction
  summaries (their "Pending tasks"), and 161 assistant text blocks with promise phrases ("I'll", "later", "on the list",
  ...). Assistant texts were read in full around every open question found.
- The recurring "Heartbeat (P2)" prompt, task notifications and agent hand-backs were skipped.

## Part 1. The conversation (2026-11-29 15:00 to 2026-12-03 00:04)

### LOST (the point of this audit)

| # | When | What was decided, asked or promised | Why LOST | Where it belongs |
|---|---|---|---|---|
| L1 | 2026-11-30 19:53 | The user on a "how to attack a case" part of the Gordon-table section: "yes we need that". Recorded in `frame.md` l.331 and l.334 (a half page reading the sieve as a procedure, merged in as the closing of 9.2). The user's wider aim (19:44 and 2026-12-02 23:38): P2 as a guide for people who work on SDS. | The §10 writer removed it ("cheap to expensive ... a procedure": support audit U9, unmarked heuristic; `s10-report.md` part 3 G, "dropped"). No decision of the user dropped it. With it went the WP4.7 sentence "a rule's edge is a rich source" that was to close it (audit B: OPEN). Not in the plan. | Ask the user: a short paragraph at the end of §10.2 (heuristics marked as such), or in the Introduction's method part (item 7). |
| L2 | 2026-12-02 19:17, asked again 21:08 and 23:40 | The one-coefficient problem (`prob:oneminus`): the user decided it at "258 cases"; the true count is 97 not settled here, 25 open in every source. "Say so if that changes your mind." | No answer; the question is in no record (handoff item 3 only notes the 258 was stale). | `roadmap.md` "Open questions for the user". |
| L3 | 2026-12-02 20:24 | Whether "pause everything" includes the hourly heartbeat prompt ("say so and I'll remove it"). | No answer; the heartbeat still fires; nothing in `state.md` names it (only the old cron 21959921 of 2026-11-20 in the history part). | `state.md` "Needs the user" (one line), or ask. |
| L4 | 2026-12-02 19:17 / 19:46, 21:08 | The user's read of the changed pages of item 3 (pp. 56, 60, 62, 66 and 91 of that build), sent like item 1's. | Handoff records the user's read for item 1 only (`build/item1/...`). | Handoff item 3, one clause. |
| L5 | 2026-11-30 16:19-16:29 | The user wanted to write to Johnson now, to coordinate (is he doing research or a paper; cite him properly). A short email was drafted (16:27); no public address was found; options "ask Gordon" or "wait for the preprint". The assistant (15:52) also raised a joint paper / co-author option. | The user never chose. `roadmap.md` §4 lists Johnson only under "Contacts with the preprint", so the default became "after the preprint" without the user's word; the draft text exists only in the log. | Roadmap §4: the choice (now via Gordon, or with the preprint) and the draft (save it beside the other release notes). |
| L6 | 2026-11-29 22:39-22:43, 2026-11-30 17:31-17:33 | The cross-table results (difference sets, weighing matrices, about 8,500 hits by two programs): the user "might later make Lean for it"; the assistant: "the full DS and CW results become their own paper later, once Lean-certified". | §10.6 prints them as computational proofs (DONE), but the follow-up (Lean certification, a separate paper) is in no list; `roadmap.md` "Outside P2" names only SDS leads. | "Outside P2", follow-up candidates. |
| L7 | 2026-12-01 18:55 | The user accepted "recorded experiments may state their own per-case time limit within the machine rules" (from E34's 300 s). | Recorded only as a P2 decision line (`completeness-decisions.md` l.93). If it is a standing rule, it is not in any rules file (CLAUDE.md, the experiments template). | Maintenance on main (with the RAM watchdog and the refuter rule), if the user means it as a rule. |
| L8 | 2026-11-30 16:01-16:03; second summary's "later lists" | Preprint timing: "the field moves in days now, so a preprint sooner rather than later" (assistant, after the ProofXiv and Johnson postings); "preprint timing" stood on the later list. | Roadmap §4 has "Venue: arXiv first" but no decision on when, and no fresh literature sweep before posting (the last one: `drafts/literature-sweep-2026-11-30.md`). | Roadmap §4, a line for the user; a last sweep for new SDS work before posting. |

### PARTLY recorded

| When | What | Status |
|---|---|---|
| 2026-11-29 20:50 | Ask Gordon, or He and Wu, to write it up with the user once the paper exists; "dont overstate our paper". | `revision.md` decision 45 names "Gordon, or He and Wu"; `roadmap.md` §4 names only Gordon ("co-author question"). Add He and Wu to §4. |
| 2026-11-30 20:10 (promise) | "The paper's introduction must cite Gordon 2022 as the origin" (of signed difference sets), "I'll make sure it does". | The old Introduction does (`introduction.tex` l.10, `\cite{gordon}`); item 7 rewrites it and its list does not name this. Add to item 7's checklist. |
| 2026-12-02 18:55 (promise) | `prop:spike`: the period is t^{-1}d, "I'll fix it in the polish". | Only inside the text of handoff item 2; item 9 (proofreading) does not list it. |
| 2026-12-02 night (handoff item 1) | "Still to do at item 4: `prop:lehmer` and `rem:johnsonA` in the index." | `prop:lehmer` has its row (`appendix.tex` l.110); `rem:johnsonA` has none. Remarks appear in the index only when formalized, so this may be right; the handoff line was never closed. |

### RECORDED (open, in the plan)

| When | What | Where |
|---|---|---|
| 2026-11-29 21:12-21:14 | Send Gordon P2 itself (no separate write-up) and point him to the Gordon-table section. | Roadmap §4, contacts. |
| 2026-11-29 23:08 | Refuters section by section at the end. | Item 8. |
| 2026-11-30 15:01; 2026-11-30 23:43 | C112 (Z7 x Z49) in Lean, later, multi-night. | open-items Lean list, priority 2. |
| 2026-11-30 17:00-17:07; 2026-12-01 20:32 | Title: decide with the Introduction. | Item 7 (Cv1). |
| 2026-11-30 18:01 (D8) | Per-case data file and a Zenodo archive with DOI at release. | `data/cases.tsv` exists; Zenodo in roadmap §4. |
| 2026-11-30 22:56 | The Lander link test: "maybe" in an overnight session. | open-items "Lander side quest (maybe)"; roadmap "Outside P2". |
| 2026-12-01 00:06-00:08 | NL family for all m: keep as a remark; Lean later. | Roadmap "Outside P2" ("NL family in Lean"). |
| 2026-12-01 00:51-00:58 (WP4.1) | Gordon's stored sets: real v1.2 errors; only a confirmation in the note to Gordon. | Roadmap §4 ("the v1.2 stored-set confirmation"). |
| 2026-12-01 01:02 (WP4.10c, d) | RAM watchdog to main's tools later; release matters at the end. | Roadmap "Outside P2", §4. |
| 2026-12-01 01:49 | One clean full build and axiom scan on the final night. | Item 9. |
| 2026-12-01 04:06 | The 47 float cases: N now, exact re-run. | E34 ran (R128: 35 E labels stand); E34's 12 undecided in open-items. |
| 2026-12-01 18:38 | §9 (now §10) is a draft; unsure points can be finished during submission and review. | Roadmap §0 history. |
| 2026-12-01 18:52-18:54 | Four Solutions (ten cases) approved, pending a refuter pass. | Refuter pass DONE (R129 SURVIVES); recording is item 6. |
| 2026-12-01 18:55; 2026-12-02 18:25 | Johnson's Theorem A: remark now, Lean with high priority. | Remark DONE (`rem:johnsonA`); Lean: open-items priority 1. |
| 2026-12-01 19:31 (St11) | Figure of the open cases to the Introduction. | Item 7 (`fig:open`). |
| 2026-12-01 20:43 | The two model papers: "give me the doi" (the user fetches). | Handoff "Optional"; roadmap open questions. |
| 2026-12-01 20:43 | "Tell me once an agent is done and I review the rewritten section." | Handoff: the user's review of §3-§12 is open (optional). |
| 2026-12-02 18:22 | The three small paper-only claims: Lean list, low priority. | open-items priority (6). |
| 2026-12-02 18:29 | No slimming of the paper yet. | Handoff, trim proposal "NOT to apply yet". |
| 2026-12-02 21:09 | Item 5: DOIs given; the user fetches or accepts "see". | `drafts/item5-sources.md`; roadmap §0 (also "where Tan's 2026 paper is"). |
| 2026-12-02 23:40 (assistant's list) | §4's three blocks; `thm:lineblocks` formalize or print the formalized form. | Roadmap open questions; open-items priority (3). |

### DONE

| When | What | Where |
|---|---|---|
| 2026-11-29 15:00-16:27 | Dialogs 1-16: wording of the §3 statements against Lean, refuter now. | Applied in the frozen draft (R108 etc.); the fix pass carried the statements (item 2: equal to the frozen ones). |
| 2026-11-29 18:01 | Same Lean-match check for the other drafts; all three agents. | Done (results-lean files, 11-29/30). |
| 2026-11-29 19:12-20:36 | The frame: classical theory carried over to SDS, applied to Gordon's table, Lean-checked. | `frame.md`, title, the paper. |
| 2026-11-29 20:53-20:56 | Gaps 1-6: claims, Lean examples, refuters; C105/C106 into the root. | C108-C111, R109, R110 (journal 11-29). |
| 2026-11-29 21:28 | Keep P2, tag the old frame, plan in `frame.md`. | Tag `p2-old-frame`. |
| 2026-11-29 22:04 | Signed Johnsen condition on the "proved on paper" list, Lean if time. | In Lean (a6785bed, 2026-11-30). |
| 2026-11-29 22:54-23:08 | The fold "not in Lean" in §2. | In Lean (66ea309e); Lemma `rem:fold`. |
| 2026-11-29 23:26; 2026-11-30 15:33-17:28 | Contents table now; a clean first page; a compact contents box. | `main.tex` l.70-73 (25b7bfc6, 027a8f9c, c48568ab). |
| 2026-11-30 14:56-15:00 | Z110 approved; one small agent records it. | `solutions.md` Z110. |
| 2026-11-30 15:04-15:05 | No email to Polhill or Davis; NL goes into P2. | `rem:nl` (Corollary†). |
| 2026-11-30 15:08 | Lander leftovers: DS(4606,1536,512) with the cross tables; drop the solver work. | §10.6, E23. |
| 2026-11-30 15:35 | A check for recent SDS work. | `drafts/literature-sweep-2026-11-30.md` (found Johnson, ProofXiv). |
| 2026-11-30 15:47-16:14 | Johnson's work: cite it, use his census as a cross-check, credit both ways. | R119, credit fixes, `data/census/johnson-v1.1.tsv`. |
| 2026-11-30 16:26 (promise) | The 163 "new parameter triples" checked against ProofXiv A and Johnson. | 162 triples, "New here" column (item 4). |
| 2026-11-30 16:49 | Reach tables: one table. | Appendix C `tab:reach`. |
| 2026-11-30 17:31-17:42 | A subsection beyond SDS; code committed as experiments; no `_shared` folder. | E20, E21, `data/crosstables/`, §10.6. |
| 2026-11-30 17:32 | Johnson's 232 sets certified in Lean, cited, in the census. | Journal 2026-12-01 14:10. |
| 2026-11-30 17:54-18:14 | D1-D11 (§9 length, combined reach table, Johnson's sets in the flow, smallest open cases with "claimed by", no "Gordon v2.0" column, cases.tsv, D11 state table only). | §10, Appendix C, `data/cases.tsv`. |
| 2026-11-30 19:54-19:57 | (243,177,96) twins: cite as is. | E24, `prob:twins`. |
| 2026-11-30 20:06-20:13 | Push after a licence check; no rewrite of history. | Pushed (3a39ca8c); the third-party texts untracked and ignored. Note: they remain in the pushed history by this decision (relevant at the merge into main and the archive). |
| 2026-11-30 21:58 | A completeness check before any review. | `drafts/completeness*.md`, WP1-WP5 (audit B for the items). |
| 2026-12-01 00:57 | Leave the untracked Lean files; commit the generators. | 475b1685. |
| 2026-12-01 01:01 | The DDG side result: finish it, one sentence. | §10.6, R125. |
| 2026-12-01 01:16-01:18 | An audit of what P2 claims without Lean. | `drafts/support-audit.md`. |
| 2026-12-01 01:31-01:36 | E6's sets at 601, 1289, 4201 as objects and in Lean; the signed-Lehmer characterization. | O530-O532, C114, `prop:lehmer`. |
| 2026-12-01 01:37 | N28227 into Lean. | Approved; recording in item 6. |
| 2026-12-01 01:43-01:48 | Audit 1a-1d (E labels, "only this criterion" examples, the four Z110 sets, scripts as experiments). | `drafts/evidence-log.md`, E26-E33, E28. |
| 2026-12-01 01:49-01:50 | Stop process 14996; I8 stays alive. | `completeness-decisions.md` l.68; WP3. |
| 2026-12-01 01:52-02:02 | Root README on main: a Papers table, the title links to the paper. | Roadmap §4 ("done 2026-12-01"). |
| 2026-12-01 17:31 (promise) | CW(42,36) on Z3 x Z14: check against the literature. | Known (`completeness-decisions.md` l.94). |
| 2026-12-01 18:45-18:49 | A structure review by Fable. | `drafts/structure-review.md`, `review-decisions.md`. |
| 2026-12-01 19:20-19:27 | Ask Gordon about the length, or derive it from the literature. | `drafts/comparables.md`; decided 2026-12-02 (about 100 pages). |
| 2026-12-01 19:33 | Cv7: the user fetches Davis-Jedwab, Dillon, ALMNR. | On disk (`item5-sources.md`). Arasu-Dillon and Lander §4.4 unobtainable: decided in `handoff-2026-12-01.md`. |
| 2026-12-01 19:51; 19:54 | "Multiplier up to sign"; FMX 2016 first public record. | No "numerical multiplier" left; item 4. |
| 2026-12-01 19:55 | The writing guide: best practice, not rigid rules. | `drafts/writing-guide.md`. |
| 2026-12-01 23:29 | 4ndrxxs' 21 cases: theirs, compiled here, after a statement check. | R130; the census sub-class is item 6. |
| 2026-12-01 23:29 | Remove EJC's branding, keep its layout. | 1a29ce23. |
| 2026-12-02 05:43-06:23 | Apply the guide everywhere first; Fable first and last. | Fix pass done. |
| 2026-12-02 18:17-18:26 | The six decisions of the evening. | Item 1. |
| 2026-12-02 18:33-19:03 | Item 3's five sentences; the He-Wu agent. | Item 3; `scratch/hewu3/report.md`, R33. |
| 2026-12-02 21:09 | Item 4, then the DOIs of item 5. | Item 4; `item5-sources.md`. |

### SUPERSEDED

| When | What | Superseded by |
|---|---|---|
| 2026-11-29 17:09-17:11 | "Do 1-5": tables in §2/§3 and figures (lines, contraction sketch, open-cases plot). | Table 5 dropped (St11), contraction figure dropped (Cv21), criteria table in Appendix C, `fig:open` to the Introduction; the lines figure is in §8. |
| 2026-11-29 18:00-19:15 | §3's "idea" paragraphs, demotions to Appendix B, "most of §3 into the appendix". | The reframing (11-29) and the fix pass. |
| 2026-11-29 21:29-21:50 | The section-by-section frame (§2-§10). | Structure review (St3, St5, St7, St10 ...) and the fix pass. |
| 2026-11-30 16:37-16:45 | "Just figure 4 for now; maybe more later for the unfinished sections." | Fix pass; trim proposal (figures). |
| 2026-11-30 21:38-21:48 | §9's inner order. | `frame.md` l.334, then the fix pass (§10 as written). |
| 2026-11-29 17:44 (promise) | Inertia count 44 vs 45: "I'll find out why". | Counts now generated from data; the count sentences left the theory sections. |
| 2026-12-01 19:20 (promise) | Draft an email and a one-page overview to Gordon about the structure. | The user chose the literature comparison instead (19:22-19:27). |
| 2026-12-02 11:47 | "The slice congruence back and in Lean? The 3 paper-only claims into Lean, rather important." | Decisions 2 and 3 at 18:21-18:22 (one sentence, no Lean; Lean list, low priority). |

### Not project items

- 2026-12-01 22:00-22:38: the user's own Zulip introduction (the user writes it; the assistant only commented). The
  assistant's advice to ask the heavy-proof-file question "in its own thread later" is the user's matter.
- 2026-12-02 23:31-23:38: discussion (why the failure of Hall's theorems matters; whether P2 can be the field's
  reference). No decision; useful input for item 7 and for L1.

## Part 2. Open points in the status records and reports that are not in the plan

Only points that are open today and appear neither in the ten items of `handoff.md`, nor in `roadmap.md`, nor in the
Lean/compute list of `open-items.md`. Points that B covers (WP items, source check, evidence log) are left to B.

| # | Point | Source | Suggestion |
|---|---|---|---|
| R1 | Compile Johnson's 70 Lean proofs and run his 94 replay scripts ("on the list", the user's Cv15 decision 2026-12-01 20:19). The census class "formal proof elsewhere" (91 = 70 not compiled + 21 compiled) rests on them. | `review-decisions.md` l.23, `fix/items-global.md` l.14 | Lean/compute list (beside 4ndrxxs' 21), or an explicit "not done" for the census text. |
| R2 | arXiv needs an endorser: a first-time, unaffiliated author needs a personal endorser in math.CO, or a co-author who is an arXiv author submits. | `drafts/journal-ai.md` l.131 | Roadmap §4, before "Venue: arXiv first". |
| R3 | He and Wu as the alternative co-author (decision 45). | `revision.md` l.88, `frame.md` l.61 | Roadmap §4 (see Part 1, PARTLY). |
| R4 | `res:onezero` rests on two unread sources (Delsarte-Goethals-Seidel, AJMP). The §3 writer offers a self-contained proof (the Lean way, mu' mod 4) or moving `thm:pdsconverse` into §3.3; "the user's call". | `s03-report.md` part 5 point 2; `appA-carry.md` | Item 5 (decide it with the unread sources). |
| R5 | §6's credit paragraph keeps unchecked claims on Lander's conjecture and Leung-Schmidt; a checked citation is ready ("... proved for n a power of a prime p > 3; see [lms10, Result 1.2]"), "not written, since it changes the credit". | `s06-report.md` point 9 | Item 5. |
| R6 | `ma-schmidt` in `refs.bib` is the DCC 1995 paper; the support audit's record names the JCTA paper (`ma-schmidt-jcta`). Which one has "Thm. 3.2" (§8) is unchecked. | `s08-report.md` point 7 | Item 5. |
| R7 | `prob:lander`: replace the question by R94's cleaner H0 ("does every SDS with lambda > 0 in Z2 x V, \|V\| odd, n even and prime to \|V\|, have fibres of even weight?"), "if the user agrees". | `s11-report.md` point 8 | Open questions for the user. |
| R8 | Key-check sentence in §11.4 ("every case in a non-cyclic group" after the group is replaced): the writer's reading of `keycheck.json`, "revert if unwanted"; carried "for the user". | `s11-report.md` point 1; `appA-carry.md` | Item 8 (refuter checks the number against `keycheck.py`). |
| R9 | The problem README says "a fresh build compiles about 360 modules, about 12 hours"; `size.json` has 2,948 root modules and 92 h over 2,510 timed modules. | `s11-report.md` part 4 edit 7; `README.md` l.12 | Item 9 (final night) or now. |
| R10 | Refuter pass on the written-out proof of Wilbrink's theorem (WP1.21) "still open". Item 8 names statements, numbers and credits, not this proof. | `s05-report.md` point 12 | Name it in item 8. |
| R11 | Appendices B and C (Opus) have no recorded line-by-line read by the main session (handoff: §2-§9, Appendix A, §10-§12 only). The appBC writer asks the main session to check B.2's new paragraph on the cyclotomic case analysis (not in the frozen text). | `appBC-report.md` part 5 point 2; `handoff.md` | Item 8, or the main session before it. |
| R12 | Claims in running text that are not formalized and carry no dagger (the dagger convention covers numbered statements only): p \| lambda for a cyclic Sylow subgroup after `prop:maedge`; the delta(C) bound after `rem:defect`; the M' paragraph (§7); the Bose family's existence sentence (§9); the local/global sentence of §10.5 (its argument cut). | `s04` points 5, 14; `s07` point 9; `s09` point 3; `s10` point 5 | One decision for the user (allowed as prose, or `corollaryd` / cut); item 8. |
| R13 | E26: the pool was stopped (not ended) with two Q2 cases left (N839, N851); its README still reports the 2026-12-01 16:29 end; roadmap §2 waits for "when it ends". | `experiments/E26/README.md` l.68; `state.md` | A decision: finish the two cases or close E26 as is, then the README. |
| R14 | Optional for 4ndrxxs (R130 F5): restate the 21 as `¬ HasSDS` with a copy of our definitions and a bridge lemma; an independent kernel replay. | `open-items.md` "Running" | Lean list (optional) or drop. |
| R15 | Small text choices left by writers, not decided: `ex:doubling` does not print its two sets ("needs the sets or goes"); `thm:descent` keeps k', lambda' as hypotheses (the mathematician's form needs a small Lean lemma); WP2.13's clause on the mod-q split in §11.5 "not applied"; `tab:reach`'s columns (Settled, Credited, Reach, Only it) differ from `tab:overlap`'s (Credited, Settles, Earlier, Alone), and "Alone" is an upper bound the text does not state. | `s09` point 8; `s04` point 3; `s11` point 11; `appBC` point 4; `s10` point 4 | Item 9 (polish), with one question to the user for each content choice. |
| R16 | Bibliography gaps: `panasenko-shalaginov` lacks volume, pages, DOI ("to be filled from the journal"); the DDG sentence relies on Goryainov-Shalaginov's completeness though only its abstract and database were read ("drop that sentence" if not wanted). | `s10-report.md` part 4, point 6; `refs.bib` l.831 | Item 5 / item 9. |
| R17 | Seen in passing (audit A's area): Cv4 decided "MSC with 11R18 added; keywords 'circulant weighing matrix', 'multiplier theorem' added"; `main.tex` l.53-54 has neither. | `review-decisions.md` l.26 | Item 4 leftover or item 9. |

## Part 3. Stale record entries (they still describe as open or running what is done or stopped)

| File | Entry | Why stale |
|---|---|---|
| `state.md` l.5 | "Now (2026-12-02 19:30)": six decisions "NOT yet applied". | Item 1 done. |
| `state.md` l.7, 9-17 | "Now (2026-12-02 00:30)", the "Done" lines of waves 1-3 with "Next: ... the main session's line-by-line check of Appendix A ... the script edits"; "The heavy Lean lane and E26's pool run as before". | Superseded by l.21-23; items 2 and 4 done; the jobs are stopped. |
| `state.md` l.23 | "Item 3 decisions so far ... the He-Wu difference: find the three cases first (the agent)". | Item 3 done; the agent finished (same line, earlier). |
| `state.md` l.25 | "Needs the user (2026-12-02 19:30)": "the first: apply the six decisions"; "whether the two jobs waiting for memory keep waiting". | Item 1 done; the jobs were stopped by the user (2026-12-02 about 21:00). |
| `state.md` "Needs the user" (l.284-295) | Gordon's stored sets "kept out of P2 until Gordon answers"; 4ndrxxs "a Lean bump or our own re-proof"; the untracked Lean files "clean up or keep"; E20's Gordon 2021 fetch and E21's review; the RAM watchdog. | Decided 2026-12-01: real v1.2 errors fixed in v2.0 (WP4.1); compiled in their environment, R130 (WP4.8); leave them, generators committed (WP4.9); skip both (WP4.10a, b); later on main (WP4.10c, in roadmap). |
| `state.md` l.298-300 | "Long list (2026-11-23)" and "TODO after compaction (2026-11-23)". | History; the heavy builds are in open-items. |
| `open-items.md` "Running" | 4ndrxxs compile "~350/498", heavy lane "runs since 23:59", line tomography "last list computations", "Structure review (Fable xhigh)", "Refuter pass on the 11 new cases". | Compile done (498/498); lane stopped; E38 reported; structure review done; R129 SURVIVES (ten cases). |
| `open-items.md` "Compute" | "E26's pool ... still appends (37,018 runs at 21:28)". | Stopped 2026-12-02 (R13). |
| `open-items.md` "Paper" | Appendix reorder; B2 main-text edits; structure review findings; bibliography list (lehmer53, miller, Huczynska-Kalayci, Li-Momihara, Panasenko-Shalaginov, Goryainov-Shalaginov, Christian-Shader; Tan Result 2.3 vs 2.6). | Done (appendix order, fix pass, item 4; entries in `refs.bib`; Tan's numbering settled in `s04-report.md` point 2). Left: `huczynska-johnson` and `kabanov-shalaginov` (B: not needed or a nit). |
| `open-items.md` "Decisions for the user" | "4ndrxxs: ... confirm when the result is in"; "Sources to fetch (optional): FLSS 2014, Davis-Jedwab 1997, Dillon 1985, Arasu-Dillon 1999, Gordon 2022 JACO, Lander §4.4, Pott". | Confirmed 2026-12-01 23:29; most are on disk, the rest are in `item5-sources.md`. |
| `open-items.md` "Evidence leftovers" | "Q2 on N785 (9 GB retry queued, decides ex:ruleP's replacement)". | N785 decided by Q2 (same file, 2026-12-02 06:40); no text depends on it. |
| `roadmap.md` §1 | Unticked: "The length: decide before wave 3"; "Appendix A ... being written"; "Then measure the whole paper (target about 80 pages)"; "Assembly ..."; "Not yet checked line by line by the main session: Appendix A ... need the check first". | Decided 2026-12-02 (about 100 pages); written; measured (baseline paragraph); item 4; item 2. |
| `roadmap.md` §0 "Earlier entry" and the 2026-12-01 history | "Open decision: the 47 float cases"; "Next, tomorrow: ... B2"; "For the user to review" with old page ranges. | Decided (E34); B2 replaced by the fix pass; pages changed. Marked as history, but they read as open. |
| `roadmap.md` "Open questions for the user" | The Johnson remark, the credits, the slice figure are listed below the line "Still open ... §4's three blocks, the model papers" without marks. | Decided 2026-12-02; mark them or remove. |
| `roadmap.md` §2 | "Heavy Lean builds (... waiting for memory)". | Stopped by the user; restart only on the user's word. |
| `handoff.md` item 2 | "IN PROGRESS (2026-12-02 night)" inside an item marked DONE. | Done. |
| `handoff.md` item 3 | "STILL TO WRITE: 'what doubling does not reach' ... counts ... must be re-derived" and the "Original entry". | Written (Appendix B.3, macros). |
| `handoff.md` "Where the paper stands" | "111 pages"; "NOT checked line by line: Appendix A". | 112 pages (roadmap §0); item 2 done. |
| `handoff-2026-12-01.md` | "Running (detached) at handoff", "Results waiting to be recorded" with N341's rerun command. | History; superseded by `handoff.md` (it says so). |
| `papers/_papers.md` P2 row | Baseline `p2-baseline-3`; "Presents ... Z1-Z109"; status text of 2026-11-26/29 only. | `numbers.py` uses `p2-baseline-4`; Z110 exists; the fix pass and tag `P2-pre-fix` are not mentioned. |
| `journal.md` 2026-12-01 20:10 | "approved ... as four Solutions (pending a refuter pass)". | R129 SURVIVES (`reviews/_reviews.md` l.135); no journal line records it. |
| `experiments/E26/README.md` l.68 | "Completion run, final (2026-12-01 16:29, pool ended)". | The pool ran again and was stopped 2026-12-02 with two cases left (R13). |
| `drafts/fix/appBC-report.md` point 6 | The "none of the 650 cases" check "open until the rerun". | E28 ran it on the four Z110 sets (`evidence-log.md` §1c). |
| `drafts/fix/appA-carry.md` | "OPEN, the user's call: the remark on Johnson's Theorem A"; "For the user: Gokanakonda ... signed-Lehmer ... doubling ... RDS(469) ... 258". | Decided and written in items 1 and 3 (the 258 question: L2). |

## Part 4. Counts

- Conversation read: 352 user messages, 208 dialog answers, 22 rejections, 4 compaction summaries, 161 assistant
  promise blocks (log from 2026-11-29 15:00; earlier transcript not audited).
- Part 1 entries: 8 LOST, 4 PARTLY recorded, 21 RECORDED, 41 DONE, 8 SUPERSEDED, 2 not project items.
- Part 2: 17 open points not in the plan (R1-R17).
- Part 3: 24 stale record entries.
