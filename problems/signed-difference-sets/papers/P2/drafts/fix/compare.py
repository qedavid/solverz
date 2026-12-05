"""Compares a rewritten section with the frozen draft, statement by statement.

`python drafts/fix/compare.py sections/new/counting.tex s03` prints, for every row of drafts/fix-map.tsv with that
destination, whether its label is in the new file and in which environment, the labels the map drops that are still
there, and the new labels the map does not know. It writes build/fix-<name>/compare.md: each statement's frozen text
beside its new text, for the check that the mathematical content is unchanged. Run from papers/P2.
"""
import csv
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
FROZEN = "signed-difference-sets/P2-pre-fix"
BS = chr(92)
ENVS = "theorem|proposition|lemma|corollary|result|definition|example|remark"
BLOCK = re.compile(BS * 2 + r"begin\{((?:" + ENVS + r")d?)\}(.*?)" + BS * 2 + r"end\{\1\}", re.S)


def blocks(text: str) -> dict[str, tuple[str, str]]:
    """label -> (environment, statement text) of every labelled statement."""
    out = {}
    for m in BLOCK.finditer(text):
        lab = re.search(BS * 2 + r"label\{([^}]+)\}", m.group(2))
        if lab:
            out[lab.group(1)] = (m.group(1), m.group(2).strip())
    return out


def frozen(name: str) -> str:
    run = subprocess.run(["git", "show", f"{FROZEN}:problems/signed-difference-sets/papers/P2/sections/{name}.tex"],
                         capture_output=True, cwd=ROOT)
    return run.stdout.decode("utf-8")


def main() -> None:
    src, key = Path(sys.argv[1]), sys.argv[2]
    new = blocks((ROOT / src).read_text(encoding="utf-8"))
    rows = list(csv.DictReader(open(ROOT / "drafts" / "fix-map.tsv", encoding="utf-8"), delimiter="\t"))
    old = {}
    for name in sorted({r["file"] for r in rows}):
        old.update(blocks(frozen(name)))
    mine = [r for r in rows if r["destination"] == key and r["kind"] != "table"]
    known = {r["label"] for r in rows}
    out = [f"# {src.as_posix()} against the frozen draft ({key})\n"]
    missing = 0
    for r in mine:
        env, text = new.get(r["label"], ("", ""))
        state = f"{r['kind']} {r['old number']} -> {env}" if env else "MISSING"
        missing += not env
        print(f"{r['label']:22} {state}{'   [' + r['note'] + ']' if r['note'] else ''}")
        out.append(f"## {r['label']} ({state})\n\nFrozen:\n\n```\n{old.get(r['label'], ('', '?'))[1]}\n```\n\nNew:\n\n```\n{text or '—'}\n```\n")
    still = [r["label"] for r in rows if r["destination"] == "dropped" and r["label"] in new]
    extra = [l for l in new if l not in known]
    elsewhere = [f"{l} (map: {r['destination']})" for l in new for r in rows if r["label"] == l and r["destination"] not in (key, "dropped")]
    print(f"{len(mine) - missing} of {len(mine)} statements present; dropped but present: {still or 'none'}; "
          f"new labels: {extra or 'none'}; from other destinations: {elsewhere or 'none'}")
    for l in extra:
        out.append(f"## {l} (new: {new[l][0]})\n\n```\n{new[l][1]}\n```\n")
    dest = ROOT / "build" / f"fix-{src.stem}"
    dest.mkdir(parents=True, exist_ok=True)
    (dest / "compare.md").write_text("\n".join(out), encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
