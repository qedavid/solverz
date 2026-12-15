"""R147: every Lean name printed in Appendix D (and Section 11) against the library root's import closure at the
baseline tag and at HEAD (text level, namespaces as appendix.py reads them). Writes Names.lean (#print axioms on every
name, importing the root) for the kernel-level check.

Run from the problem folder: python reviews/R147/names.py > reviews/R147/names.out
"""
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "papers" / "P2" / "data" / "method"))
import stats  # noqa: E402

TEX = HERE.parents[1] / "papers" / "P2" / "sections"
NAMESPACE = re.compile(r"^\s*namespace\s+(\S+)")
SECTION = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:public|private|noncomputable)\s+)*section\b")
END = re.compile(r"^\s*end\b")
DECL_LINE = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|public)\s+)*"
                       r"(?:theorem|lemma|def|abbrev|structure|class|inductive|instance)\s+([^\s(:{\[]+)")


def qualified(rev: str) -> tuple[set[str], set[str]]:
    """(full names declared in the root's closure, full names declared anywhere under lean/) at `rev`."""
    files, by_sha = stats.imports_of(rev)
    imports, decls = {}, {}
    for sha, raw in stats.blobs(list(by_sha)):
        text = re.sub(r"/-.*?-/", "", raw, flags=re.S)
        out, stack = set(), []
        for line in text.splitlines():
            line = line.split("--")[0]
            if m := NAMESPACE.match(line):
                stack.append(m.group(1).split("."))
            elif SECTION.match(line):
                stack.append([])
            elif END.match(line):
                if stack:
                    stack.pop()
            elif m := DECL_LINE.match(line):
                n = m.group(1)
                out.add(n.removeprefix("_root_.") if n.startswith("_root_.") else ".".join([c for s in stack for c in s] + [n]))
        for mod in by_sha[sha]:
            imports[mod] = [i for i in stats.IMPORT.findall(raw) if i.startswith(stats.ROOT)]
            decls[mod] = out
    clo = stats.closure(imports)
    return {n for m in clo for n in decls[m]}, {n for m in decls for n in decls[m]}


def printed(path: Path) -> list[str]:
    names = []
    for raw in re.findall(r"\\lean\{([^}]*)\}", path.read_text(encoding="utf-8")):
        n = re.sub(r"\\allowbreak\s*", "", raw).replace(r"\_", "_").replace(r"\#", "#").strip()
        if re.fullmatch(r"[A-Za-z_][\w.']*[\w']", n) and n not in (
                "SignedDifferenceSets", "SignType", "sorry", "native_decide", "propext", "Classical.choice", "Quot.sound"):
            names.append(n)
    return list(dict.fromkeys(names))


def main() -> None:
    names = printed(TEX / "appendix.tex")
    method = printed(TEX / "method.tex")
    print(len(names), "distinct names in appendix.tex;", "method.tex:", method)
    base_root, base_all = qualified(stats.git("rev-parse", "signed-difference-sets/p2-baseline-6^{commit}").strip())
    head_root, head_all = qualified(stats.git("rev-parse", "HEAD").strip())
    for label, root, alls in (("p2-baseline-6", base_root, base_all), ("HEAD", head_root, head_all)):
        miss = [n for n in names + method if "SignedDifferenceSets." + n not in root]
        print(f"\n== {label}: printed names not declared in the root's closure: {len(miss)}")
        for n in miss:
            print("  ", n, "(declared outside the root)" if "SignedDifferenceSets." + n in alls else "")
    lines = ["import SignedDifferenceSets", "", "/-! R147: #print axioms on every Lean name of Appendix D. -/", "",
             "open SignedDifferenceSets", ""]
    lines += [f"#print axioms SignedDifferenceSets.{n}" for n in names]
    (HERE / "Names.lean").write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
