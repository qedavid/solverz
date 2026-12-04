"""Search the cyclic subgroup P = <g> whose Rule Q sign DP (`RuleQSign.lean`) kills a row with the fewest DP bits.

`ruleqsignbest.py <ids> <out.tsv> [max bits]`: per row, every cyclic subgroup of prime order dividing v (one generator per
subgroup), the DP of `ruleqsignrows.certificate`; writes id, m, generator coordinates, bits for the smallest kill
(a `dp-sign96.tsv`-style line the `write` command reads). Standard library only.
"""
import itertools
import math
import sys

from indexqrows import is_prime, parse, table
from ruleqsignrows import certificate


def candidates(ms):
    elems = list(itertools.product(*[range(d) for d in ms]))
    seen = set()
    for x in elems[1:]:
        order = math.lcm(*[d // math.gcd(a, d) for a, d in zip(x, ms)])
        if not is_prime(order):
            continue
        P = frozenset(tuple(i * a % d for a, d in zip(x, ms)) for i in range(order))
        if P in seen:
            continue
        seen.add(P)
        yield order, x


def est_bits(key, m):
    v, k, lam, ms = parse(key)
    s = math.isqrt(k + lam * (v - 1))
    A, B, T = (k + s) // 2, (k - s) // 2, k - lam + m * lam
    return (2 * A + 1) * (2 * B + 2) * (2 * T + 2)


def main():
    rows = table()
    ids = sys.argv[1].split(",")
    cap = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 12
    out = open(sys.argv[2], "a", encoding="utf-8", newline="\n")
    for nid in ids:
        key = rows[nid]["key"]
        cands = sorted(candidates(parse(key)[3]), key=lambda c: est_bits(key, c[0]))
        best = None
        for m, x in cands:
            if est_bits(key, m) > cap or (best and est_bits(key, m) >= best[2]):
                break
            c = certificate(key, m, x, nid)
            if not c[13]:
                best = (m, list(x), c[14])
                break
        line = f"{nid}\t{key}\topen\t1\tG\t({best[0]}, {best[1]}, 0, 0, 0, 0, True, None)\t{best[2]}" if best \
            else f"{nid}\t{key}\topen\t1\tG\tNone"
        out.write(line + "\n")
        out.flush()
        print(line, flush=True)


if __name__ == "__main__":
    main()
