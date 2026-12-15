"""Own Lean-built rows per rule: rows of instances.csv whose `lean` names the rule's row module(s).

python own.py <rule> [limit]: runs the rule on its own rows, prints hits and time per row (a quick check before a scan).
"""
import csv
import os
import re
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", "..", ".."))
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")

# rule -> regexes on the `lean` column (after the SignedDifferenceSets. prefix); from analyze.py's MODULE and the table
OWN = {
    "C8": [r"ParityRows\b"], "C48": [r"ComplementRows\b"], "C49": [r"TwoTorsionRows\b"],
    "C60": [r"PlanarZerosRows\b"], "C5": [r"SelfConjugacyRows\b"], "C13": [r"SelfConjugacyRows\b"],
    "C14": [r"BoxRows\b"], "C23": [r"compositeModulusRows\d"], "C7": [r"MarkedCountsRows\b"],
    "C17": [r"realCharsRows"], "C19": [r"gaussCharsRows\d"], "C20": [r"eisensteinCharsRows\d"],
    "C22": [r"sylowRows\d"], "C22two": [r"sylowTwoRows\d"], "C21": [r"MaRows\b"], "C29": [r"MaCombRows\b"],
    "C33": [r"MaEdgeRows\b"], "C26": [r"descentRows\d"], "C27": [r"unramifiedRows\d"],
    "C32": [r"fieldDescentRows_"], "C35": [r"fieldDescentChainRows_"], "C56": [r"InertiaRows\b"],
    "C72": [r"ConfinementRows\b"], "C72two": [r"ConfinementRows\b"], "C76": [r"IntegerChannelRows\b"],
    "C44": [r"TomographySquareRows\b"], "C59": [r"WilbrinkTwoRows\b"], "C69": [r"G3Rows\b"],
    "C64": [r"LineBlockRows\b"], "C70": [r"LineBudgetRows\b"],
    "C96": [r"CubeRuleRows\b"], "C89": [r"RuleERows\b"], "C91L0": [r"RuleQRows\b", r"RuleQRamRows\b"],
    "C91S": [r"RuleQSignRows\b"], "C39": [r"MaCountRows\b"], "C46": [r"MaCosetCountRows\b"],
    "C93": [r"TwoPowerSlicesRows\b"], "C26half": [r"HalfRows\b"], "C26halfOrb": [r"HalfRows\b"],
    "RuleT": [r"RuleTRows\b", r"TanJoinRows\b", r"ExemptRows\b"], "RuleT79": [r"RuleTRows\b", r"ExemptRows\b"],
}


def table():
    return list(csv.DictReader(open(os.path.join(ROOT, "instances.csv"), encoding="utf-8")))


def own_ids(rule, rows=None):
    pats = [re.compile(p) for p in OWN.get(rule, [])]
    out = set()
    for r in rows or table():
        L = r["lean"].replace("SignedDifferenceSets.", "")
        if r["status"] == "none" and L and any(p.match(L) for p in pats):
            out.add(r["id"])
    return out


def main():
    sys.path.insert(0, HERE)
    import registry
    rule = sys.argv[1]
    lim = int(sys.argv[2]) if len(sys.argv) > 2 else 10 ** 9
    rows = table()
    ids = own_ids(rule, rows)
    fn = registry.FN[rule]
    hit, miss, worst = 0, [], (0, "")
    for r in rows:
        if r["id"] not in ids:
            continue
        if hit + len(miss) >= lim:
            break
        m = KEY.fullmatch(r["key"])
        v, k, lam, ms = int(m[1]), int(m[2]), int(m[3]), [int(x) for x in m[4].split(",")]
        t0 = time.time()
        c = fn(v, k, lam, ms, r["key"])
        dt = time.time() - t0
        worst = max(worst, (dt, r["id"]))
        if c:
            hit += 1
        else:
            miss.append(r["id"])
    print(rule, f"own {hit}/{hit + len(miss)} of {len(ids)}", "missed:", " ".join(miss[:40]),
          f"slowest {worst[0]:.2f}s {worst[1]}")


if __name__ == "__main__":
    main()
