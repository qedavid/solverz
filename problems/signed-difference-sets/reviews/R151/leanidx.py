"""Own Lean reader: comment stripping, namespaces, theorem statements, list defs; case check of a theorem."""
import re, io, tarfile, subprocess
PROB = "problems/signed-difference-sets"
TOP = "F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets"

def git(*a, b=False):
    r = subprocess.run(["git", *a], capture_output=True, cwd=TOP)
    return r.stdout if b else r.stdout.decode("utf-8", "replace")

def strip(t):
    out, i, n, depth = [], 0, len(t), 0
    while i < n:
        if t.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and t.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth:
            if t[i] == "\n": out.append("\n")
            i += 1; continue
        if t.startswith("--", i):
            j = t.find("\n", i); i = n if j < 0 else j; continue
        if t[i] == '"':
            j = i + 1
            while j < n and t[j] != '"':
                j += 2 if t[j] == "\\" else 1
            out.append(t[i:j + 1]); i = j + 1; continue
        out.append(t[i]); i += 1
    return "".join(out)

MOD = r"(?:(?:private|protected|public|noncomputable|nonrec|unsafe|partial)\s+)*"
DECL = re.compile(r"^[ \t]*(?:@\[[^\]]*\]\s*)*" + MOD + r"(theorem|lemma|def|abbrev)\s+([^\s:({\[]+)", re.M)
NS = re.compile(r"^[ \t]*namespace\s+(\S+)", re.M)
SEC = re.compile(r"^[ \t]*(?:@\[[^\]]*\]\s*)*" + MOD + r"section\b[ \t]*(\S*)", re.M)
END = re.compile(r"^[ \t]*end\b[ \t]*(\S*)", re.M)

def index(files):
    thms, defs = {}, {}
    for path, text in files.items():
        s = strip(text)
        evs = sorted([(m.start(), "ns", m.group(1)) for m in NS.finditer(s)] +
                     [(m.start(), "sec", m.group(1)) for m in SEC.finditer(s)] +
                     [(m.start(), "end", m.group(1)) for m in END.finditer(s)] +
                     [(m.start(), m.group(1), m.group(2), m.end()) for m in DECL.finditer(s)])
        stack = []
        decl_starts = [e[0] for e in evs if e[1] in ("theorem", "lemma", "def", "abbrev", "ns", "sec", "end")]
        for e in evs:
            kind = e[1]
            if kind == "ns":
                stack.append(("ns", e[2]))
            elif kind == "sec":
                stack.append(("sec", e[2]))
            elif kind == "end":
                if stack:
                    stack.pop()
            else:
                name = e[2]
                ns = ".".join(x[1] for x in stack if x[0] == "ns")
                full = name[7:] if name.startswith("_root_.") else (ns + "." + name if ns else name)
                nxt = min([p for p in decl_starts if p > e[0]] + [len(s)])
                chunk = s[e[3]:nxt]
                k = chunk.find(":=")
                if kind in ("theorem", "lemma"):
                    thms.setdefault(full, []).append((path, " ".join(chunk[:k if k >= 0 else len(chunk)].split())))
                else:
                    defs.setdefault(full, []).append((path, chunk[k + 2:] if k >= 0 else chunk))
    return thms, defs

def lean_files(commit):
    path = f"{PROB}/lean"
    data = git("archive", "--format=tar", commit, "--", path, b=True)
    out = {}
    if not data:
        return out
    with tarfile.open(fileobj=io.BytesIO(data)) as t:
        for m in t.getmembers():
            if m.isfile() and m.name.endswith(".lean"):
                out[m.name] = t.extractfile(m).read().decode("utf-8", "replace")
    return out

def primary(ms):
    out = []
    for m in ms:
        p = 2
        while m > 1:
            if m % p == 0:
                q = 1
                while m % p == 0:
                    m //= p; q *= p
                out.append(q)
            p += 1
    return sorted(out)

ENTRY = re.compile(r"⟨\s*(\d+)\s*,\s*\[([\d,\s]*)\]\s*,\s*(\d+)\s*,\s*(-?\d+)\s*⟩")

_CACHE = {}

def list_entries(defs, full, depth=0):
    key = (id(defs), full)
    if key not in _CACHE:
        _CACHE[key] = _list_entries(defs, full, depth)
    return _CACHE[key]

def _list_entries(defs, full, depth=0):
    if full not in defs or depth > 3:
        return []
    body = defs[full][0][1]
    ents = [(int(a), [int(x) for x in b.split(",") if x.strip()], int(c), int(d)) for a, b, c, d in ENTRY.findall(body)]
    if not ents:
        ns = full.rsplit(".", 1)[0]
        for ident in set(re.findall(r"[A-Za-z_][\w.']*", body)):
            for cand in (ns + "." + ident, ident):
                if cand in defs and cand != full:
                    ents += list_entries(defs, cand, depth + 1)
                    break
    return ents

def resolve(table, ns, ident):
    parts = ns.split(".")
    for i in range(len(parts), -1, -1):
        c = ".".join(parts[:i] + [ident]) if i else ident
        if c in table:
            return c
    return None

def parse_single(st):
    """(negated, group ms, k, lam) from a statement with one HasSDS, or a string why not."""
    if st.count("HasSDS") != 1:
        return f"HasSDS x{st.count('HasSDS')}"
    i = st.index("HasSDS")
    neg = "¬" in st[max(0, i - 4):i]
    rest = st[i + 6:].lstrip()
    if not rest.startswith("("):
        return "no group paren"
    d, j = 0, 0
    for j, ch in enumerate(rest):
        d += ch == "("; d -= ch == ")"
        if d == 0:
            break
    grp, tail = rest[1:j], rest[j + 1:]
    g = re.search(r"Grp\s*\[([\d,\s]*)\]", grp)
    ms = [int(x) for x in g.group(1).split(",")] if g else [int(x) for x in re.findall(r"ZMod\s*\(?\s*(\d+)", grp)]
    if not ms:
        return "group?"
    tail = re.sub(r"^\s*_\s+\S+", "", tail)
    nums = re.findall(r"-?\d+", tail)
    if len(nums) < 2:
        return "k lam?"
    return neg, ms, int(nums[0]), int(nums[1])

def states(thms, defs, name, ms, k, lam, answer):
    """'' if theorem `name` states the case; else why not; None if the name is absent."""
    if name not in thms:
        return None
    if len(thms[name]) > 1:
        return "duplicate"
    st = thms[name][0][1]
    want_neg = answer == "none"
    if "∈" in st:
        m = re.search(r"∈\s+([A-Za-z_][\w.']*)", st)
        ns = name.rsplit(".", 1)[0]
        lst = resolve(defs, ns, m.group(1)) if m else None
        if not lst:
            return "list unresolved"
        if want_neg != ("¬" in st):
            return "negation"
        ents = list_entries(defs, lst)
        hit = [e for e in ents if e[2] == k and e[3] == lam and primary(e[1]) == primary(ms)]
        return "" if hit else f"not in list {lst} ({len(ents)} entries)"
    p = parse_single(st)
    if isinstance(p, str):
        return p
    neg, gms, gk, gl = p
    if neg != want_neg:
        return "negation"
    if primary(gms) != primary(ms) or (gk, gl) != (k, lam):
        return f"states {gms} {gk} {gl}"
    return ""
