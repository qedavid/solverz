"""R157: print macros from papers/P2/build/*.tex matching a regex (argv[2]); argv[1] = P2 folder."""
import re, sys
from pathlib import Path
B = Path(sys.argv[1]) / "build"
pat = re.compile(sys.argv[2])
BS = chr(92)
out = []
def all_macros():
    d = {}
    for f in ["census.tex", "numbers.tex", "sieve.tex", "numbers_open.tex", "existence.tex", "figures.tex", "method.tex", "numbers_method.tex"]:
        p = B / f
        if not p.exists(): continue
        for line in p.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            pre = BS + "newcommand{" + BS
            if line.startswith(pre):
                rest = line[len(pre):]
                name, _, val = rest.partition("}{")
                d[name] = val[:-1] if val.endswith("}") else val
    return d
if __name__ == "__main__":
    print("; ".join(f"{k}={v}" for k, v in all_macros().items() if pat.search(k)))
