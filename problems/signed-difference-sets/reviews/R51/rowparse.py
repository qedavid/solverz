"""Parse the C46 row modules (MaCosetCountRows/Part*.lean) into dicts. Read-only."""
import re, os, glob

PROB = r"problems/signed-difference-sets"
ROWDIR = PROB + "/lean/SignedDifferenceSets/MaCosetCountRows"

def ilist(s):
    s = s.strip()
    return [int(x) for x in re.findall(r"-?\d+", s)]

def parse_block(nid, body, fname):
    d = {"id": nid, "file": os.path.basename(fname)}
    m = re.search(r"theorem not_hasSDS : ¬ HasSDS \((.*?)\) (-?\d+) (-?\d+) :=", body)
    assert m, nid
    d["stmt_group"] = [int(x) for x in re.findall(r"ZMod (\d+)", m.group(1))]
    assert m.group(1).count("ZMod") == len(d["stmt_group"]) and set(re.sub(r"ZMod \d+|×| ", "", m.group(1))) == set(), m.group(1)
    d["stmt_k"], d["stmt_lam"] = int(m.group(2)), int(m.group(3))
    m = re.search(r"\(w := ⟨(\d+), \[([\d, ]*)\], (-?\d+), (-?\d+)⟩\)", body)
    d["w_id"], d["w_ms"], d["w_k"], d["w_lam"] = int(m.group(1)), ilist(m.group(2)), int(m.group(3)), int(m.group(4))
    m = re.search(r"\(c := ⟨(\d+), (\d+), (\d+), (\d+), (\d+), \[([\d, ]*)\],\s*(\[\[.*?\]\]),\s*(\[\[.*?\]\]),\s*(-?\d+), ⟨([-\d, ]+)⟩⟩\)", body, re.S)
    assert m, nid
    d["p"], d["r"], d["i"], d["e"], d["b"] = map(int, m.groups()[:5])
    d["ks"] = ilist(m.group(6))
    d["A"] = [ilist(x) for x in re.findall(r"\[([\d, ]*)\]", m.group(7)[1:-1])]
    d["P"] = [ilist(x) for x in re.findall(r"\[([\d, ]*)\]", m.group(8)[1:-1])]
    d["s"] = int(m.group(9))
    d["wt"] = ilist(m.group(10))
    assert len(d["wt"]) == 6
    d["by"] = "(by decide +kernel) _" in body
    d["n_theorems"] = len(re.findall(r"\btheorem\b", body))
    d["n_defs"] = len(re.findall(r"^\s*(def|instance|axiom|lemma|abbrev|opaque)\b", body, re.M))
    return d

def parse_all():
    rows = []
    for f in sorted(glob.glob(ROWDIR + "/Part*.lean")):
        txt = open(f, encoding="utf-8").read()
        parts = re.split(r"^namespace SignedDifferenceSets\.MaCosetCountRows\.N(\d+)\s*$", txt, flags=re.M)
        for j in range(1, len(parts), 2):
            nid = int(parts[j]); body = parts[j + 1]
            end = body.find("end SignedDifferenceSets.MaCosetCountRows.N%d" % nid)
            assert end > 0
            rows.append(parse_block(nid, body[:end], f))
    return rows

if __name__ == "__main__":
    rs = parse_all()
    print(len(rs), "rows")
    print(rs[0])
