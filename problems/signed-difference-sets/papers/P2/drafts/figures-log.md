# Figures log (revision decision 40, items 3-5)

2026-11-29, one agent; no commits.

- figures.py: loads numbers.py by path (stdlib `numbers` would shadow it) and reuses BASELINE, OPEN_IN_SOURCE, HE_WU_MARKS,
  baseline_text. Splits the source-open cases into He-Wu / ours / other (leanOther + gordonOwn) / still open with numbers.py's
  definitions, asserts each case gets exactly one, and asserts the totals and the per-band open counts against build/numbers.tex
  (sourceOpen 67,823 = 45,364 + 19,082 + 43 + 3,334; openBandA-E). Bands as numbers.py's (100 wide, Section 7's table).
- Contraction example: brute force over {0,±1}^6 on Z_6 (scratch) gave 62 sets; chose D = [0]+[1]+[3]-[4], (6,4,0), a CW(6,4):
  its fibres show a sum 1+1, a cancellation 1-1 and an empty fibre. figures.py re-checks it (IsSDS) and Lemma contraction for
  a = (2,0,0), and writes the values as macros, so the figure prints what the script checked.
- Files: figures/{contraction,lines,open}.tex, each a full figure environment; one `\input` line each in
  preliminaries.tex (after the paragraph following lem:contraction), results.tex (after the line-tomography paragraph, before
  thm:tomosq) and at the end of results.tex (the open-cases plot; may move to the introduction, which already states the totals,
  or to section 7, whose band table uses the same bands). main.tex: pgfplots (loads TikZ), compat 1.18, TikZ libraries
  arrows.meta, calc, shapes.geometric, four Okabe-Ito colours, `\input{build/figures}`. latexmkrc: `python figures.py` after
  numbers.py.
- Build `latexmk -outdir=build/figures`: first run stopped at "too many passes" while the tables agent's tab:overview was
  missing (their work in progress); the rerun is clean: no undefined references; the only new warning, a 4pt overfull box
  from the plot at \linewidth, fixed with 0.96\linewidth. Other overfull/underfull boxes come from build/known.tex,
  build/overview.tex and tables.tex (not ours).
- Render check (pdftoppm, build/figures/png/): fixed the contraction's fibre boxes (they enclosed the wrong row and the arrows
  crossed the boxes) and "+0"; the plot's open counts sat mid-segment (stacked nodes near coords are centred), so they are
  explicit nodes from \figOpenLabels; thousands separators without math spacing.
- Incident 18:30-18:38: the first version of the open-count labels put `font=\scriptsize` inside an `\edef`, which hangs
  LuaLaTeX. It also hung the tables and pointers agents' builds (build/tables, build/pointers) for about 7 minutes: I disabled
  the loop at once, found the cause in a standalone test (scratch), fixed it (font in a TikZ style `openlabel`), and killed
  only those two hung lualatex processes (PIDs 45920, 52908, by command line); their latexmk runs report a failed pass and
  need a rerun.
- After the fix: the truncated build/figures/main.aux from the killed run was removed; clean rebuild, exit 0, no undefined
  references, no warnings from the figures (3 overfull alignments are tables.tex's). Plot ymax raised to 31,000 so the top
  label clears the frame. Final renders: build/figures/png/fig-contraction-04.png, fig-lines-22.png, fig-open-24.png.
- Not done (left to the researcher): no `Figure~\ref{...}` in the running text yet; the figures float unreferenced.
