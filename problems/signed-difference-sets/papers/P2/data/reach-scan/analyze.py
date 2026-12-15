"""reach.tsv from matrix/*.tsv: per criterion its reach over `none` rows, own rows reproduced, `exists` hits.

python analyze.py   (criteria whose matrix files are missing or unfinished are listed as such)
"""
import csv
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import own  # noqa: E402

# criterion, claims, class, rule files (union), own-row rules (union of OWN patterns), choices
CRITERIA = [
    ("Support parity", "C8", "A", ["C8"], ["C8"], "none"),
    ("Complement positivity", "C48", "A", ["C48"], ["C48"], "every r <= 2-rank, a few coset parameters a (as comprows.cert)"),
    ("H2 on 2-rank >= 4", "C49", "A", ["C49"], ["C49"], "none"),
    ("Planar zeros", "C60", "A", ["C60"], ["C60"], "every x -> 2^j x (as wilbrinkrows.pzrow)"),
    ("Self-conjugacy on a quotient", "C5", "A", ["C5"], ["C5"], "all quotients, p, j (as selfconj.cert); own rows shared with C13"),
    ("Moments", "C13", "A", ["C13"], ["C13"], "as C5; own rows shared with C5"),
    ("C5 or C13 (their shared module)", "C5, C13", "A", ["C5", "C13"], ["C5"], "union of the two rows above"),
    ("Box bound", "C14", "A", ["C14"], ["C14"], "as C5"),
    ("Several self-conjugate primes (CRT)", "C23", "A", ["C23"], ["C23"], "all quotients and prime sets, q <= 5000"),
    ("Marked counts, LP form", "C7", "B", ["C7"], ["C7"], "all quotients, p, j (markedcounts.cert)"),
    ("Real characters on C2^r", "C17", "A", ["C17"], ["C17"], "none"),
    ("Gaussian characters", "C19", "B", ["C19"], ["C19"], "every exponent-4 quotient, |H| <= 64"),
    ("Eisenstein characters", "C20", "B", ["C20"], ["C20"], "every Z3^a quotient"),
    ("Sylow divisibility (odd p; p = 2)", "C22", "A", ["C22", "C22two"], ["C22", "C22two"], "none (t from the group)"),
    ("Ma's lemma", "C21", "A", ["C21"], ["C21"], "all quotients C_{p^j} x K"),
    ("Ma with extra self-conjugate modulus", "C29", "A", ["C29"], ["C29"], "all quotients and q sets"),
    ("Ma at its edge", "C33", "A", ["C33"], ["C33"], "all quotients"),
    ("Halving at Ma's edge, descent form", "C26", "A", ["C26"], ["C26"], "all quotients"),
    ("Field descent without ramification", "C27", "A", ["C27"], ["C27"], "all cyclic quotients m and F"),
    ("Schmidt field descent, one step", "C32", "A", ["C32"], ["C32"], "all cyclic quotients and witnesses"),
    ("Schmidt field descent, chains", "C35", "A", ["C35"], ["C35"], "all cyclic quotients and chains"),
    ("Inertia rule", "C56", "A", ["C56"], ["C56"], "none"),
    ("Confinement (incl. p = 2 form)", "C72", "A", ["C72", "C72two"], ["C72", "C72two"], "all cyclic quotients p^2 w"),
    ("Integer channels", "C76", "A", ["C76"], ["C76"], "all cyclic quotients p w"),
    ("Tomography at n = p^2", "C44", "A", ["C44"], ["C44"], "the Z_p^2 quotient"),
    ("Wilbrink at 2", "C59", "A", ["C59"], ["C59"], "none"),
    ("Slice lemma, rule P", "C69", "A", ["C69"], ["C69"], "none"),
    ("Line blocks S8", "C64", "B", ["C64"], ["C64"], "none (forced quotient)"),
    ("Z3 x Z3 coset counts S8'", "C70", "B", ["C70"], ["C70"], "none (forced quotient)"),
    # new scans
    ("Cube rule", "C96", "A", ["C96"], ["C96"], "quotient Z3^r, r = number of factors divisible by 3 (as cuberule.cert)"),
    ("Rule E", "C89", "B", ["C89"], ["C89"], "first map onto Z4 x Z8 x V found (as ruleerows.cert)"),
    ("Rule Q, plain bound L0", "C91", "B", ["C91L0"], ["C91L0"],
     "every <g> of odd prime order; us = C9's M (gcd(v,n) = 1) or C73's for every p || n, p || v"),
    ("Rule Q with signs, L1/L2", "C91", "B", ["C91S"], ["C91S"],
     "every cyclic P of prime-power order (R88 tried the same orders); C9's M or C73's"),
    ("Value counts of the divided vector", "C39", "B", ["C39"], ["C39"],
     "every Ma quotient ZMod(p^j) x K and level l <= min(b, j) (x_ma_iterated's loop), MaCountCert.Kills"),
    ("Coset-type counts on a Ma quotient", "C46", "B", ["C46"], ["C46"],
     "every maximal Ma quotient, level 0, both signs of s; LP then exact MaCosetCert.Kills"),
    ("SC2 (2-groups, n = 4^e)", "C93", "B", ["C93"], ["C93"], "none beyond the group (sc2rows.params)"),
    ("Rule T (C79, C83, C86)", "C79, C83, C86", "B", ["RuleT"], ["RuleT"],
     "every prime pair p != r with p r | last factor, p | n, r does not divide n (tanjrows' setting; generators: hand lists); "
     "Tan's group as tanjrows (and exemptrows' on Z_p x Z_pr); q = p when p self-conjugate mod r, p^2 | n, (p, 1) a Ma "
     "pair; search = mirror of RuleT.ruleTSearch, 2M-node cap (capped rows counted as errors)"),
    ("Rule T on Z_p x Z_pr only (C79, C86)", "C79, C86", "B", ["RuleT79"], ["RuleT79"],
     "as the row above, restricted to G = Z_p x Z_pr (c = p), all v"),
    ("C26 via the halved row (halved row by C21/C26/C7)", "C26", "A + a second rule", ["C26half"], ["C26half"],
     "c = 1 setting as halfrows; halved row killed by marows/descentrows/markedcounts"),
    ("C26 via the halved row, also orbit-searched halved rows", "C26 (+C9/C15)", "A + C", ["C26halfOrb"],
     ["C26halfOrb"], "as above, plus the halved row's orbit search (<= 1500 leaves, 2M nodes)"),
]


def load(rule):
    """One rule's matrix file, or its shards `<rule>.s<i>of<N>.tsv` merged (runtime = the shards' sum)."""
    import glob
    path = os.path.join(HERE, "matrix", f"{rule}.tsv")
    paths = [path] if os.path.exists(path) else sorted(glob.glob(os.path.join(HERE, "matrix", f"{rule}.s*of*.tsv")))
    if not paths:
        return None
    nshards = int(paths[0].rsplit("of", 1)[1][:-4]) if paths[0] != path else 1
    kills, ex, to, err, secs, ndone = set(), set(), set(), set(), 0, 0
    lines = [ln for p in paths for ln in open(p, encoding="utf-8")]
    lasts = []  # per unfinished shard: the last row id it recorded (it finished every row of its own before that)
    for p in paths:
        ls = [ln.split("	")[0] for ln in open(p, encoding="utf-8") if ln.strip()]
        if not ls or not ls[-1].startswith("#done"):
            lasts.append(ls[-1] if ls else None)
    for ln in lines:
        ln = ln.rstrip("\n")
        if ln.startswith("#done"):
            ndone += 1
            secs += int(ln.split()[1]) if len(ln.split()) > 1 else 0
            continue
        f = ln.split("\t")
        if len(f) < 3:
            continue
        if f[2] == "KILL":
            (kills if f[1] == "none" else ex).add(f[0])
        elif f[2] == "TIMEOUT":
            to.add(f[0])
        else:
            err.add(f[0])
    return dict(kills=kills, ex=ex, to=to, err=err, secs=secs, done=ndone == nshards == len(paths), shards=nshards, lasts=lasts, paths=paths)


def main():
    rows = own.table()
    out = ["criterion\tclaims\tclass\tsettled\treach_none\treproduces_own\texists_hits\tchoices\truntime"]
    for name, claims, cls, rfiles, orules, choices in CRITERIA:
        data = [load(r) for r in rfiles]
        mine = set().union(*[own.own_ids(r, rows) for r in orules])
        if any(d is None for d in data):
            out.append(f"{name}\t{claims}\t{cls}\t{len(mine)}\tnot run\t-\t-\t{choices}\t-")
            continue
        kills = set().union(*[d["kills"] for d in data])
        ex = set().union(*[d["ex"] for d in data])
        to = set().union(*[d["to"] for d in data])
        err = set().union(*[d["err"] for d in data])
        done = all(d["done"] for d in data)
        secs = sum(d["secs"] or 0 for d in data)
        sub = ""
        if not done:
            # a complete prefix of the table (rows are ordered by v): v <= V where every shard got past v = V
            import run
            R = run.rows()
            pos = {r[0]: i for i, r in enumerate(R)}
            lasts = [x for d in data for x in d["lasts"]]
            end = min(pos.get(x, -1) for x in lasts) if lasts and None not in lasts else -1
            V = R[end + 1][3] - 1 if end + 1 < len(R) else R[-1][3]
            subset = {r[0] for r in R if r[3] <= V}
            nn = sum(1 for r in R if r[3] <= V and r[1] == "none")
            kills = {x for x in kills if x in subset}
            ex = {x for x in ex if x in subset}
            mine = {x for x in mine if x in subset}
            to, err = to & subset, err & subset
            secs = max(int(os.path.getmtime(p) - os.path.getctime(p)) for d in data for p in d["paths"])
            sub = f" on v <= {V} only ({nn} none rows; stopped)"
        reach = f"{len(kills)}" + sub + (f" (+{len(to)} timeouts)" if to else "") + \
            (f" ({len(err)} node-capped or errors)" if err else "")
        sh = sum(d["shards"] for d in data)
        rt = f"{secs} s" + (" (1 core)" if sh == 1 else f" (core-seconds over {sh} processes)")
        if not done:
            rt = f"stopped after {secs} s wall on {sh} processes"
        out.append(f"{name}\t{claims}\t{cls}\t{len(mine)}\t{reach}\t{len(mine & kills)} of {len(mine)}\t"
                   f"{len(ex)}{(' ' + ','.join(sorted(ex))) if ex else ''}\t{choices}\t{rt}")
    open(os.path.join(HERE, "reach.tsv"), "w", encoding="utf-8").write("\n".join(out) + "\n")
    print("\n".join(out))


if __name__ == "__main__":
    main()
