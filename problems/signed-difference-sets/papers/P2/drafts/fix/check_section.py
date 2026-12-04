"""Compiles one rewritten section alone, away from the shared build.

`python drafts/fix/check_section.py sections/new/counting.tex 3` builds build/fix-counting/section.pdf: main.tex's
preamble, the section counter set to 3, the one section. References to other sections and citations stay undefined;
a LaTeX error stops the run and is printed. It also prints the section's word count and what the writing guide's
mechanical rules find (Iverson brackets, Lean names, count sentences, 'is ours'). Run from papers/P2; needs a full
`latexmk` to have run once (the macros in build/).
"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BS = chr(92)
CHECKS = [
    ("Iverson bracket (Cv30)", re.compile(r"\[\s*[a-zA-Z](?:\s*[+-]\s*[a-zA-Z0-9]+)?\s*=\s*[0-9a-zA-Z]+\s*\]")),
    ("Lean name in the text (Cv12, Ap4)", re.compile(BS * 2 + r"lean\{")),
    ("count sentence (Cv14)", re.compile(BS * 2 + r"zrows|" + BS * 2 + r"lrows|settles? (?:\$|" + BS * 2 + r"|\d)")),
    ("'ours' as a credit marker (Cv25)", re.compile(r"\b(?:is|are) ours\b|\bOurs (?:is|are)\b")),
    ("'proved on paper' / 'not in Lean' (En2)", re.compile(r"proved on paper|not in Lean|This is not in Lean")),
    ("'rule X' label (En8)", re.compile(r"\brule [A-Z]\b")),
    ("'numerical multiplier' (Cv28)", re.compile(r"numerical multiplier")),
    ("working word (Cv31)", re.compile(r"\bdies\b|\bdie\b|\bthe box\b|\bbite[s]?\b|at its edge")),
]


def main() -> None:
    src, number = Path(sys.argv[1]), int(sys.argv[2])
    text = (ROOT / src).read_text(encoding="utf-8")
    main_tex = (ROOT / "main.tex").read_text(encoding="utf-8")
    pre = main_tex[:main_tex.index(BS + "begin{document}")]
    out = ROOT / "build" / f"fix-{src.stem}"
    out.mkdir(parents=True, exist_ok=True)
    wrapper = (pre + BS + "begin{document}\n" + BS + f"setcounter{{section}}{{{number - 1}}}\n"
               + BS + f"input{{{src.as_posix()}}}\n" + BS + "end{document}\n")
    (out / "section.tex").write_text(wrapper, encoding="utf-8", newline="\n")
    cmd = ["lualatex", "-interaction=nonstopmode", "-halt-on-error", "-file-line-error",
           f"-output-directory={out.relative_to(ROOT).as_posix()}", (out / "section.tex").relative_to(ROOT).as_posix()]
    ok = True
    for _ in range(2):  # twice, for the references inside the section
        run = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, encoding="utf-8", errors="replace")
        if run.returncode != 0:
            ok = False
            lines = run.stdout.splitlines()
            bad = [i for i, l in enumerate(lines) if l.startswith("!") or ": error" in l.lower() or re.match(r"^\S+\.tex:\d+:", l)]
            for i in bad[:5]:
                print("\n".join(lines[i:i + 6]))
            break
    log = (out / "section.log").read_text(encoding="utf-8", errors="replace") if (out / "section.log").exists() else ""
    pages = re.search(r"Output written on .*\((\d+) pages?", log)
    over = len(re.findall(r"Overfull \\hbox", log))
    print(("built" if ok else "FAILED") + f": {out.relative_to(ROOT).as_posix()}/section.pdf, "
          f"{pages.group(1) if pages else '?'} pages, {len(text.split())} words, {over} overfull lines")
    body = "\n".join(l.split("%")[0] for l in text.splitlines())  # comments do not count
    for name, pat in CHECKS:
        hits = [body[:m.start()].count("\n") + 1 for m in pat.finditer(body)]
        if hits:
            print(f"  {name}: {len(hits)} (lines {', '.join(map(str, hits[:12]))}{' …' if len(hits) > 12 else ''})")
    labels = re.findall(BS * 2 + r"label\{([^}]+)\}", body)
    dup = sorted({l for l in labels if labels.count(l) > 1})
    if dup:
        print("  duplicate labels:", ", ".join(dup))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
