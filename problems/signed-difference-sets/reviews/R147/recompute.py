"""R147: reruns size.py and keycheck.py at the baseline tag with their outputs redirected here (the committed
data/method/*.json are not touched), then compares with the committed files.

Run from the problem folder: python reviews/R147/recompute.py > reviews/R147/recompute.out
"""
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
METHOD = HERE.parents[1] / "papers" / "P2" / "data" / "method"
sys.path.insert(0, str(METHOD))
import keycheck  # noqa: E402
import size  # noqa: E402

keycheck.OUT = HERE / "keycheck.json"
size.OUT = HERE / "size.json"
sys.argv = [sys.argv[0], "signed-difference-sets/p2-baseline-6"]
keycheck.main()
size.main()
for name in ("keycheck.json", "size.json"):
    mine = json.loads((HERE / name).read_text(encoding="utf-8"))
    theirs = json.loads((METHOD / name).read_text(encoding="utf-8"))
    print(name, "IDENTICAL" if mine == theirs else f"DIFFERS: {mine} vs {theirs}")
