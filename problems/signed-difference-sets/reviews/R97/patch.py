p = "scratch/refuter/solutions-review/check_lean.py"
s = open(p, encoding="utf-8").read()
a = s.index("        body = stmt.split")
b = s.index("        Gn = ")
new = r'''        st2 = re.sub(r"^theorem\s+\S+\s*", "", stmt)
        binder = None
        mb = re.match(r"\(inst : Fintype \(Grp \[([\d, ]+)\]\)\)\s*", st2)
        if mb:
            binder = mb.group(1); st2 = st2[mb.end():]
        if not st2.startswith(":"):
            problems[n].append((i, "UNPARSED", stmt[:160])); continue
        body = st2[1:].strip()
        neg = body.startswith("\u00ac")
        b2 = body.lstrip("\u00ac ").strip()
        b2 = re.sub(r"\((-?\d+)\s*:\s*\u2124\)", r"\1", b2)
        mm = re.match(r"HasSDS\s+\((.*)\)\s+(\d+)\s+(\(?-?\d+\)?)$", b2)
        m2 = re.match(r"@HasSDS\s+\(Grp \[([\d, ]+)\]\)\s+_\s+inst\s+(\d+)\s+(\(?-?\d+\)?)$", b2)
        if m2 and binder == m2.group(1):
            G = " \u00d7 ".join("ZMod " + x.strip() for x in m2.group(1).split(",")); kk = m2.group(2); ll = m2.group(3).strip("()")
            forms["Grp"] += 1
        elif mm and binder is None:
            G, kk, ll = mm.group(1), mm.group(2), mm.group(3).strip("()")
        else:
            problems[n].append((i, "UNPARSED", stmt[:160])); continue
'''
s = s[:a] + new + s[b:]
s = s.replace('return " × ".join', 'return " \u00d7 ".join')
open(p, "w", encoding="utf-8").write(s)
