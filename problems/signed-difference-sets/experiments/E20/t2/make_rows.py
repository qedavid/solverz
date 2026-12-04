"""Gordon's CW table (cwm.json, main folder stage 0 clone a0b0e52) -> rows.tsv: CW(n, s) = SDS(n, s^2, 0, [n]).
Status: Yes/All exists; No exists too when CW(d, s) is Yes/All for a proper divisor d of n (an improper CW, so an
SDS on Z_n exists: the table lists proper CWs only); Open open; other No none."""
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "..", "data", "cwm.json")  # E20 copy: the committed copy of the clone the scan used (README, Data)
EXIST = {"Yes", "All"}

data = json.load(open(SRC, encoding="utf-8"))
st = {}
for key, val in data.items():
    m = re.fullmatch(r"CW\((\d+),(\d+)\)", key)
    st[(int(m[1]), int(m[2]))] = val["status"]
out = {"exists": [], "open": [], "none": []}
improper = 0
for (n, s), status in sorted(st.items()):
    if status in EXIST:
        c = "exists"
    elif status == "Open":
        c = "open"
    elif status == "No":
        if any(st.get((d, s)) in EXIST for d in range(1, n) if n % d == 0):
            c = "exists"
            improper += 1
        else:
            c = "none"
    else:
        raise ValueError(status)
    out[c].append((f"CW({n},{s})", f"SDS({n},{s * s},0,[{n}])", c, status))
with open(os.path.join(HERE, "rows.tsv"), "w", encoding="utf-8") as f:
    f.write("id\tkey\tstatus\tgordon\n")
    for c in ("exists", "open", "none"):
        for r in out[c]:
            f.write("\t".join(r) + "\n")
print({c: len(v) for c, v in out.items()}, "improper No counted as exists:", improper)
