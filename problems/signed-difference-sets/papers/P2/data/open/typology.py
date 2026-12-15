"""A9 deliverable 1: why each open case is open. python typology.py -> typology.tsv, typology.md (seconds).

Per open case (common.open_rows: the sieve's data/census/open.tsv): its structural type (which hypothesis of our verified tools fails) and the stage where the
pipeline stops (a verified rule fires but no Lean row file; a Lean row file outside the root; a search rules it out but no
Lean certificate; nothing decides it). Inputs are re-read on every run, so the counts follow the census.
"""
import collections
import glob
import os
import re
import statistics

import common as c

RULES_OPEN = os.path.join(c.HERE, "rules_open")
UNBUILT = os.path.join(c.PROB, "scratch", "unbuilt", "inventory.tsv")
DECIDED = os.path.join(c.MAIN, "scratch", "ideator", "merge", "decided.tsv")
COST = os.path.join(c.PROB, "scratch", "kernel-cost", "cost.tsv")
ROUND4 = os.path.join(c.MAIN, "scratch", "parallel", "round4", "kills-union.tsv")
ROOT_MODULE = "SignedDifferenceSets"
IMPORT = re.compile(r"^(?:public\s+)?import\s+(SignedDifferenceSets[A-Za-z0-9_.]*)", re.M)
CERT_SMALL_HOURS = 1.0  # kernel-cost estimate at or below which a certificate is "small"

# Structural types (code -> the hypothesis our verified tools miss)
L_TRIVIAL_M = "L1-trivial-multiplier"
L_NO_CONGRUENCE = "L2-no-self-conjugate-prime"
L_SC_EVEN = "L3-self-conjugate-even"
G_TWO_PRIMES = "G1-two-primes-in-gcd"
G_P_SIMPLE = "G2-p-simple"
G_P2_CYCLIC = "G3-p2-cyclic-sylow"
G_P2_RANK2 = "G4-p2-sylow-rank2"
G_P_EVEN_HIGH = "G5-p2b-b>=2"
G_P_ODD_HIGH = "G6-p-odd-power>=3"
STRUCT_TEXT = {
    L_TRIVIAL_M: "gcd(v,n)=1 but C9's multiplier group M is trivial: no orbit reduction; searches run on all v coordinates",
    L_NO_CONGRUENCE: "gcd(v,n)=1, M nontrivial, no prime of n self-conjugate mod any w>2 dividing exp G: no congruence "
                     "(C5/C14/C23/C54 silent); only the M-orbit searches remain",
    L_SC_EVEN: "gcd(v,n)=1, M nontrivial, self-conjugate primes only with even exponent: the congruence holds, so the "
               "image on the self-conjugate quotient exists (C14/C54 pass); the lift to G is the search",
    G_TWO_PRIMES: "two primes divide gcd(v,n): no multiplier theorem on G (C9 needs gcd 1); the p-local rules are silent",
    G_P_SIMPLE: "p ∥ n for the prime p ∣ gcd(v,n): Ma-type modulus p^floor(e/2) = 1; no multiplier theorem on G",
    G_P2_CYCLIC: "p^2 ∥ n, Sylow p cyclic (Ma's edge: modulus p); no multiplier theorem on G",
    G_P2_RANK2: "p^2 ∥ n, Sylow p of rank >= 2 (modulus p); no multiplier theorem on G",
    G_P_EVEN_HIGH: "p^2b ∥ n, b >= 2: the p-local rules (modulus p^b) are silent; no multiplier theorem on G",
    G_P_ODD_HIGH: "p^e ∥ n, e odd >= 3: the p-local rules (modulus p^((e-1)/2)) are silent; no multiplier theorem on G",
}

# Stages where the pipeline stops
ST_RULE = "verified-rule-fires"
ST_LEAN = "lean-row-outside-root"
ST_SEARCH_SMALL = "search-none-cert-small"
ST_SEARCH_LARGE = "search-none-cert-large"
ST_SEARCH_UNMEASURED = "search-none-cert-unmeasured"
ST_ROUND4 = "exploration-rule-kill"
ST_UNDECIDED = "undecided"
STAGE_TEXT = {
    ST_RULE: "a verified rule's validated mirror kills it; no Lean row theorem in the root (only the row file is missing)",
    ST_LEAN: "a Lean row theorem exists outside the library root (unbuilt, failed, or not imported; A1)",
    ST_SEARCH_SMALL: f"a search rules it out; estimated kernel cost <= {CERT_SMALL_HOURS:g} h, certificate not built",
    ST_SEARCH_LARGE: f"a search rules it out; estimated kernel cost > {CERT_SMALL_HOURS:g} h (certificate too large)",
    ST_SEARCH_UNMEASURED: "a search rules it out; kernel cost not measured",
    ST_ROUND4: "only an exploration rule of round 4 kills it (not mirrored among the verified rules)",
    ST_UNDECIDED: "no rule or search decides it",
}
STAGE_ORDER = [ST_RULE, ST_LEAN, ST_SEARCH_SMALL, ST_SEARCH_LARGE, ST_SEARCH_UNMEASURED, ST_ROUND4, ST_UNDECIDED]


def structural_type(r):
    if r["g"] == 1:
        if r["Mord"] == 1:
            return L_TRIVIAL_M
        return L_SC_EVEN if r["sc"] else L_NO_CONGRUENCE
    if len(r["P"]) > 1:
        return G_TWO_PRIMES
    p = r["P"][0]
    e, rank = r["pn"][p], len(r["U"][p])
    if e == 1:
        return G_P_SIMPLE
    if e == 2:
        return G_P2_CYCLIC if rank == 1 else G_P2_RANK2
    return G_P_EVEN_HIGH if e % 2 == 0 else G_P_ODD_HIGH


def rule_kills():
    out = collections.defaultdict(list)
    done = set()
    for p in glob.glob(os.path.join(RULES_OPEN, "*.tsv")):
        rule = os.path.basename(p)[:-4]
        for line in open(p, encoding="utf-8"):
            f = line.rstrip("\n").split("\t")
            if f[0].startswith("#done"):
                done.add(rule)
            elif len(f) > 1 and f[1] == "KILL":
                out[f[0]].append(rule)
    return out, done


def partial_rules(R, done):
    order = {r["id"]: i for i, r in enumerate(R)}
    out = []
    for p in sorted(glob.glob(os.path.join(RULES_OPEN, "*.tsv"))):
        rule = os.path.basename(p)[:-4]
        if rule in done:
            continue
        last = [l.split("	")[0] for l in open(p, encoding="utf-8") if l.strip()]
        out.append(f"{rule} {order.get(last[-1], 0) + 1 if last else 0} of {len(R)} rows")
    return out


def root_closure():
    """The modules the library root imports, directly or not (the root build checks exactly these)."""
    lean = os.path.join(c.PROB, "lean")
    seen, stack = set(), [ROOT_MODULE]
    while stack:
        m = stack.pop()
        f = os.path.join(lean, *m.split(".")) + ".lean"
        if m in seen or not os.path.exists(f):
            continue
        seen.add(m)
        stack += IMPORT.findall(open(f, encoding="utf-8").read())
    return seen


def unbuilt_rows(open_ids):
    """Open case -> the modules of the 2026-11-28 inventory with its row theorem, minus those the root now imports."""
    out = collections.defaultdict(set)
    in_root = root_closure()
    for r in c.read_tsv(UNBUILT):
        if r["module"] in in_root:
            continue
        for i in r["row_cases"].split(","):
            if i.strip() in open_ids:
                out[i.strip()].add(r["module"].replace("SignedDifferenceSets.", ""))
    return out


def main():
    R = [c.params(r) for r in c.open_rows()]
    ids = {r["id"] for r in R}
    kills, rules_done = rule_kills()
    unbuilt = unbuilt_rows(ids)
    dec = {r["id"]: r for r in c.read_tsv(DECIDED) if r["id"] in ids and r["outcome"] == "none"}
    cost = {r["id"]: r for r in c.read_tsv(COST)}
    r4 = {r["id"]: r["agents"] for r in c.read_tsv(ROUND4) if r["id"] in ids}
    for r in R:
        i = r["id"]
        r["type"] = structural_type(r)
        h = cost.get(i, {}).get("est_hours", "")
        r["est_hours"] = h
        if kills.get(i):
            st = ST_RULE
        elif i in unbuilt:
            st = ST_LEAN
        elif i in dec:
            st = ST_SEARCH_UNMEASURED if h == "" else (ST_SEARCH_SMALL if float(h) <= CERT_SMALL_HOURS else ST_SEARCH_LARGE)
        elif i in r4:
            st = ST_ROUND4
        else:
            st = ST_UNDECIDED
        r["stage"] = st
        r["primary"] = r["type"] if st in (ST_UNDECIDED, ST_ROUND4) or st.startswith("search") else st
        r["detail"] = "; ".join(x for x in [
            "rules " + ",".join(sorted(kills[i])) if kills.get(i) else "",
            "lean " + ",".join(sorted(unbuilt[i])) if i in unbuilt else "",
            "search " + dec[i]["basis"] if i in dec else "",
            "round4 " + r4[i] if i in r4 else ""] if x)
    write_tsv(R)
    write_md(R, rules_done)


def group(r):
    return "x".join(f"Z{m}" for m in r["ms"])


def write_tsv(R):
    cols = ["id", "key", "v", "k", "lam", "n", "group", "gcd", "type", "M_order", "M_orbits", "sc_primes", "P", "e",
            "sylow_P", "MV_order", "stage", "est_hours", "primary", "detail"]
    with open(os.path.join(c.HERE, "typology.tsv"), "w", encoding="utf-8", newline="") as f:
        f.write("\t".join(cols) + "\n")
        for r in R:
            P = r.get("P", [])
            row = [r["id"], r["key"], r["v"], r["k"], r["lam"], r["n"], group(r), r["g"], r["type"], r.get("Mord", ""),
                   r.get("orbits", ""), ",".join(f"{p}:w{w}" for p, w in sorted(r["sc"].items())),
                   ",".join(map(str, P)), ",".join(str(r["pn"][p]) for p in P),
                   ";".join(f"{p}^{r['U'][p]}" for p in P), r.get("MVord", ""), r["stage"], r["est_hours"], r["primary"],
                   r["detail"]]
            f.write("\t".join(map(str, row)) + "\n")


def table(header, body):
    out = ["| " + " | ".join(header) + " |", "|" + "---|" * len(header)]
    out += ["| " + " | ".join(map(str, b)) + " |" for b in body]
    return "\n".join(out)


def write_md(R, rules_done):
    L = [r for r in R if r["g"] == 1]
    G = [r for r in R if r["g"] > 1]
    stc = collections.Counter(r["stage"] for r in R)
    types = list(STRUCT_TEXT)
    md = [f"# Open cases: why they are open (A9, generated by `typology.py`; do not edit)", "",
          f"Open cases (`data/census/open.tsv`): **{len(R)}**; gcd(v, n) = 1: **{len(L)}**, gcd(v, n) > 1: **{len(G)}**. "
          "Per row: `typology.tsv`. Every structural fact below is recomputed from the key; stages from the files named.", "",
          "## Where the pipeline stops", "",
          table(["stage", "rows", "meaning"], [[s, stc[s], STAGE_TEXT[s]] for s in STAGE_ORDER]), "",
          f"Verified-rule mirrors run on the open rows (`rules_open.py`, 30 s per row, `rules_open/`): {len(rules_done)} "
          "complete; partial (rows in file order up to the last line): " + (", ".join(partial_rules(R, rules_done)) or "none") + ". "
          "Kills by rule: " + ", ".join(f"{k} {v}" for k, v in collections.Counter(
              x for r in R for x in r["detail"].split("; ")[0].replace("rules ", "").split(",")
              if r["stage"] == ST_RULE).most_common()) + f". Of the {stc[ST_RULE]} rule rows, "
          f"{sum(r['stage'] == ST_RULE and 'lean ' in r['detail'] for r in R)} also have a Lean row theorem outside the root "
          "(mostly IndexQRows/IndexQSignRows, whose criterion has no claim yet), so C91/C72 give them a claimed route.", "",
          "## Structural type x stage", "",
          table(["type", "rows"] + STAGE_ORDER, [[t, sum(r["type"] == t for r in R)] +
                                                 [sum(r["type"] == t and r["stage"] == s for r in R) for s in STAGE_ORDER]
                                                 for t in types]), "",
          "## Primary reason (stage when a rule or a Lean row exists, else the structural type)", "",
          table(["primary reason", "rows", "what stops"],
                [[k, v, STRUCT_TEXT.get(k, STAGE_TEXT.get(k, ""))]
                 for k, v in collections.Counter(r["primary"] for r in R).most_common()]), ""]
    # gcd = 1 in detail
    triv = [r for r in L if r["type"] == L_TRIVIAL_M]
    q1 = [r for r in triv if any((p - 1) % r["expG"] == 0 for p in r["pn"])]
    md += ["## The gcd(v, n) = 1 cases", "",
           f"C9 (Lean) makes every t in M = ∩_(q ∣ n) <q> mod exp G a multiplier fixing a translate of D; the verified "
           "orbit tools (C10, C55, C62, C91) and the self-conjugacy tools (C5, C14, C23, C54) need M or a self-conjugate "
           f"prime. Of the {len(L)} rows:", "",
           table(["type", "rows", "n square", "cyclic G", "order of M (top)", "M-orbits r: median", "max"],
                 [[t, len(S), sum(r["nsq"] for r in S), sum(r["cyclic"] for r in S),
                   ", ".join(f"{a}:{b}" for a, b in collections.Counter(r["Mord"] for r in S).most_common(5)),
                   statistics.median(r["orbits"] for r in S), max(r["orbits"] for r in S)]
                  for t in (L_TRIVIAL_M, L_NO_CONGRUENCE, L_SC_EVEN) for S in [[r for r in L if r["type"] == t]]]), "",
           f"Trivial M ({len(triv)} rows): in {len(q1)} some prime q ∣ n has q ≡ 1 mod exp G, so <q> is trivial "
           f"(e.g. {smallest(q1)}); in the other {len(triv) - len(q1)} the cyclic groups <q> meet only in 1 "
           f"(e.g. {smallest([r for r in triv if r not in q1])}). Then the orbit vector has v coordinates and every lattice "
           "or orbit search works on G itself. Self-conjugate primes with an odd exponent: "
           f"{sum(bool(r['sc_odd']) for r in R)} rows (C5 would kill them; a consistency check).", "",
           "Smallest rows per type: " + "; ".join(f"{t}: {smallest([r for r in L if r['type'] == t], 3)}"
                                                   for t in (L_TRIVIAL_M, L_NO_CONGRUENCE, L_SC_EVEN)) + ".", "",
           "## The gcd(v, n) > 1 cases", "",
           "C9 needs gcd(v, n) = 1, so G has no multiplier theorem; the p-local rules (Ma C21/C33/C26, Sylow C22, field "
           "descent C27/C32/C35, inertia C56, confinement C72) need a large p-part of n against the Sylow p-subgroup.", "",
           table(["type", "rows", "cyclic G", "n_V square", "M_V nontrivial", "p (top)", "smallest"],
                 [[t, len(S), sum(r["cyclic"] for r in S), sum(c_sq(r["nV"]) for r in S), sum(r["MVord"] > 1 for r in S),
                   ", ".join(f"{a}:{b}" for a, b in collections.Counter(r["P"][0] for r in S).most_common(4)),
                   smallest(S, 2)]
                  for t in types[3:] for S in [[r for r in G if r["type"] == t]] if S]), ""]
    open(os.path.join(c.HERE, "typology.md"), "w", encoding="utf-8").write("\n".join(md) + "\n")


def c_sq(x):
    return int(x ** 0.5 + 0.5) ** 2 == x


def smallest(S, k=1):
    S = sorted(S, key=lambda r: (r["v"], int(r["id"][1:])))[:k]
    return ", ".join(f"{r['id']} ({r['v']},{r['k']},{r['lam']}) on {group(r)}, n = {r['n']}" for r in S) or "-"


if __name__ == "__main__":
    main()
