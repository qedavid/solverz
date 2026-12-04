"""Rows killed by I24's Ma tower (value lists, `MaTower.lean`), written as Lean.

`matowerrows.py check <id>...`: for each row, every maximal Ma quotient H = ZMod (p^j) × K (|K| > 1, p ∤ |K|, (p, p^m)
in `maPairs` for m < j) and every top j' ≤ j: the value lists V_0 (root counts with C5's congruence mod p^b), V_1, …
(every split of a value into p values of [−c_m, c_m] congruent mod p^b with defect ≤ (p − 1) n), and an end: `flat`
(every split at the top has defect 0) or weights on the top list (C7's marking bound). Prints the certificate and the
node counts of a mirror of the Lean checks (`rootOk`, `splitsOk`). `matowerrows.py controls`: the same search on every
`exists` row of `instances.csv` (both signs of s): none may be killed. `matowerrows.py write <id>...`: writes
`lean/SignedDifferenceSets/MaTowerRows/Part01.lean` (one namespace per row) and the settle lines
`scratch/w19/settle-ma.tsv`. Standard library only; nothing is written on import.
"""
import csv
import math
import re
import sys
import textwrap
from pathlib import Path

from macombrows import ma_pairs
from macosetcountrows import cert as c46_cert, class_vals, ma_quotients, max_marked, parse_key
from marows import is_prime_td, lst, map_ok, surj_cert, vp

ROOT = Path(__file__).resolve().parent.parent
TSV = ROOT / "scratch" / "w19" / "settle-ma.tsv"
PREFIX = "SignedDifferenceSets.MaTowerRows"
CLAIM = "I24's Ma tower (value lists on a Ma quotient)"


# --- Mirror of MaTower.lean -------------------------------------------------------------------

class Count:
    nodes = 0


def split_go(W, flat, v, dmax, vs, m, j, S, T, ok):
    """Lean's `splitGo`."""
    Count.nodes += 1
    if dmax < j * T - S * S:
        return True
    if m == 0:
        return S != v or ((j * T - S * S == 0) if flat else ok)
    return all(split_go(W, flat, v, dmax, vs, m - 1, j + 1, S + y, T + y * y, ok and y in W) for y in vs)


def splits_ok(p, q, c, dmax, V, W, flat):
    """Lean's `splitsOk`."""
    return all(split_go(W, flat, v, dmax, class_vals(q, y0, c), p - 1, 1, y0, y0 * y0, y0 in W)
               for v in V for y0 in class_vals(1, 0, c))


def root_go(V, ys, N, S, T, ok):
    """Lean's `rootGo`."""
    Count.nodes += 1
    if not ys:
        return N != 0 or S != 0 or T != 0 or ok
    y = ys[0]
    for n in range(N + 1):
        if T < n * y * y or (N - n) * (T - n * y * y) < (S - n * y) ** 2:
            continue
        if not root_go(V, ys[1:], N - n, S - n * y, T - n * y * y, ok and (n == 0 or y in V)):
            return False
    return True


def root_ok(q, C, N, s, Q, V):
    """Lean's `rootOk`."""
    return all(root_go(V, class_vals(q, r, C), N, s, Q, True) for r in range(q))


def eval_w(w, c, y):
    return w[0] + w[1] * y + w[2] * y * y + w[3] * abs(y) - w[4] * max_marked(c, y)


def weights_ok(w, c, N, s, Q, k, V):
    """Lean's `TopWeights.Ok`."""
    return (all(eval_w(w, c, y) >= 0 for y in V) and w[3] >= 0 and w[4] >= 0
            and w[0] * N + w[1] * s + w[2] * Q + (w[3] - w[4]) * k < 0)


# --- The lists ---------------------------------------------------------------------------------

def root_values(q, C, N, s, Q):
    """Every value with a positive count in some count vector of `root_go` (the least V passing `root_ok`)."""
    out = set()

    def go(ys, N, S, T, used):
        if not ys:
            if N == 0 and S == 0 and T == 0:
                out.update(used)
            return
        y = ys[0]
        for n in range(N + 1):
            if T < n * y * y or (N - n) * (T - n * y * y) < (S - n * y) ** 2:
                continue
            go(ys[1:], N - n, S - n * y, T - n * y * y, used + ([y] if n else []))
    for r in range(q):
        go(class_vals(q, r, C), N, s, Q, [])
    return sorted(out)


def split_values(p, q, c, dmax, V):
    """The values of every split of a v ∈ V (the least W passing `splits_ok`) and whether one has defect > 0."""
    out, nonflat = set(), False

    def go(vs, m, j, S, T, used, v):
        nonlocal nonflat
        if dmax < j * T - S * S:
            return
        if m == 0:
            if S == v:
                out.update(used)
                nonflat |= j * T - S * S != 0
            return
        for y in vs:
            go(vs, m - 1, j + 1, S + y, T + y * y, used + [y], v)
    for v in V:
        for y0 in class_vals(1, 0, c):
            go(class_vals(q, y0, c), p - 1, 1, y0, y0 * y0, [y0], v)
    return sorted(out), nonflat


def find_weights(c, N, s, Q, k, V):
    """Simple weights: all marks ≤ the largest maxMarked, or all |y| ≥ the least |y|."""
    mm = max(max_marked(c, y) for y in V)
    for w in ([mm, 0, 0, 0, 1], [-min(abs(y) for y in V), 0, 0, 1, 0]):
        if weights_ok(w, c, N, s, Q, k, V):
            return w
    return None


def tower(ms, k, lam, p, j, nK, s):
    """(V, end) for the quotient ZMod (p^j) × K, or (V, None)."""
    n, v = k - lam, math.prod(ms)
    e = vp(n, p)
    b = e // 2
    q = p ** b
    c = v // (p ** j * nK)
    dmax = (p - 1) * n
    V = [root_values(q, c * p ** j, nK, s, k + lam * (c * p ** j - 1))]
    for m in range(j):
        W, nonflat = split_values(p, q, c * p ** (j - m - 1), dmax, V[-1])
        if not nonflat and n != 0:
            return V, ("flat", m + 1)
        V.append(W)
    w = find_weights(c, p ** j * nK, s, k + lam * (c - 1), k, V[-1])
    return V, (("marks", w) if w else None)


def lean_check(ms, k, lam, x, pairs):
    """Mirror of `MaTowerCert.Kills`; returns (ok, nodes)."""
    Count.nodes = 0
    p, j, ks, V, w = x["p"], x["j"], x["ks"], x["V"], x["w"]
    v, nK = math.prod(ms), math.prod(ks)
    c = v // (p ** j * nK)
    top = len(V) - 1
    valid = (is_prime_td(p) and x["i"] > 0 and ks != [] and all((p ** x["i"] + 1) % d == 0 for d in ks)
             and nK % p != 0 and nK > 1 and map_ok(ms, [p ** j] + ks, x["A"])
             and surj_cert(ms, [p ** j] + ks, x["A"], x["P"]) and v % (p ** j * nK) == 0
             and (k - lam) % p ** x["e"] == 0 and 2 * x["b"] <= x["e"]
             and all((p, p ** m) in pairs for m in range(j)) and x["s"] ** 2 == k + lam * (v - 1) and k != lam)
    if not valid:
        return False, 0
    q, dmax = p ** x["b"], (p - 1) * (k - lam)
    ok = root_ok(q, c * p ** j, nK, x["s"], k + lam * (c * p ** j - 1), V[0])
    ok = ok and all(splits_ok(p, q, c * p ** (j - m - 1), dmax, V[m], V[m + 1], False) for m in range(top))
    if w is None:
        ok = ok and top + 1 == j and splits_ok(p, q, c, dmax, V[top], [], True)
    else:
        ok = ok and top == j and weights_ok(w, c, p ** j * nK, x["s"], k + lam * (c - 1), k, V[top])
    return ok, Count.nodes


def certs(ms, k, lam, pairs, sign=1):
    """Every killing certificate over the maximal Ma quotients and tops j' ≤ j (both kinds of end)."""
    n, v = k - lam, math.prod(ms)
    if n <= 0 or math.isqrt(k + lam * (v - 1)) ** 2 != k + lam * (v - 1):
        return
    s = sign * math.isqrt(k + lam * (v - 1))
    for p in sorted({t for t in range(2, n + 1) if n % t == 0 and is_prime_td(t)}):
        if v % p or vp(n, p) < 2:
            continue
        for si, jmax, d in ma_quotients(ms, p):
            nK = math.prod(d)
            if nK == 1 or nK % p == 0:
                continue
            for j in range(1, jmax + 1):
                if any((p, p ** m) not in pairs for m in range(j)):
                    continue
                V, end = tower(ms, k, lam, p, j, nK, s)
                if end is None or (end[0] == "flat" and end[1] != j):
                    continue
                x = c46_cert(ms, k, lam, p, j, d, si, [0] * 6)
                x.update(j=j, s=s, V=V, w=end[1] if end[0] == "marks" else None)
                del x["r"]
                yield x


# --- Lean -------------------------------------------------------------------------------------

def ilst(xs):
    return "[" + ", ".join(map(str, xs)) + "]"


def row_block(rid, ms, k, lam, x, key):
    v = math.prod(ms)
    group = " × ".join(f"ZMod {m}" for m in ms)
    lam_l = f"({lam})" if lam < 0 else str(lam)
    p, j, nK = x["p"], x["j"], math.prod(x["ks"])
    c = v // (p ** j * nK)
    nl = "\n"
    vs = "[" + ", ".join(ilst(V) for V in x["V"]) + "]"
    wl = "none" if x["w"] is None else f"some ⟨{', '.join(map(str, x['w']))}⟩"
    certt = (f"⟨{p}, {j}, {x['i']}, {x['e']}, {x['b']}, {lst(x['ks'])},{nl}"
             f"      {lst([lst(a) for a in x['A']])},{nl}"
             f"      {lst([lst(a) for a in x['P']])},{nl}"
             f"      {x['s']}, {vs},{nl}      {wl}⟩")
    levels = "; ".join(f"`V_{m} = {ilst(V)}`" for m, V in enumerate(x["V"]))
    if x["w"] is None:
        end = (f"every split at the top (`[−{c}, {c}]`) has defect `0`, but the defects add up to "
               f"`(p − 1) n = {(p - 1) * (k - lam)}`")
    else:
        end = f"the weights `({', '.join(map(str, x['w']))})` on the top list contradict C7's marking bound"
    # no break inside a code span: wrap on spaces outside backticks only
    words, cur, inside = [], "", False
    for ch in (f"Open in Gordon's table (`{key}`). I24's Ma tower on `ZMod {p ** j} × Grp {lst(x['ks'])}` "
               f"(`p = {p}`, `b = {x['b']}`, fibres `c = {c}`, `s = {x['s']}`): {levels}; {end}."):
        if ch == "`":
            inside = not inside
        if ch == " " and not inside:
            words.append(cur)
            cur = ""
        else:
            cur += ch
    words.append(cur)
    doc = textwrap.fill(" ".join(w.replace(" ", " ") for w in words), 100).replace(" ", " ")
    ns = f"{PREFIX}.N{rid}"
    return f"""namespace {ns}

/-! ### N{rid}: no ({v}, {k}, {lam}) SDS in {group}

{doc}
-/

set_option maxRecDepth 100000 in
/-- N{rid}: no SDS ({v}, {k}, {lam}) in `{group}`. -/
theorem not_hasSDS : ¬ HasSDS ({group}) {k} {lam_l} :=
  MaTowerCert.not_hasSDS (w := ⟨{rid}, {lst(ms)}, {k}, {lam_l}⟩)
    (c := {certt}) (by decide +kernel) _

end {ns}
"""


def write_part(i, chunk):
    ids = textwrap.fill(f"No SDS for {', '.join(rid for rid, *_ in chunk)}: I24's Ma tower on a Ma quotient, one "
                        "certificate (`MaTowerCert`) per row, checked by `decide +kernel`. Generated by "
                        "`solver/matowerrows.py`.", 100)
    blocks = "\n".join(row_block(rid[1:], ms, k, lam, x, key) for rid, ms, k, lam, x, key in chunk)
    out = ROOT / "lean" / PREFIX.replace(".", "/")
    out.mkdir(parents=True, exist_ok=True)
    (out / f"Part{i:02d}.lean").write_text(f"""module

public import SignedDifferenceSets.MaTower

/-!
# Ma tower kills, part {i}

{ids}
-/

@[expose] public section

{blocks}""", encoding="utf-8", newline="\n")


def best(ms, k, lam, pairs):
    """The cheapest killing certificate (mirror nodes), or None."""
    found = []
    for x in certs(ms, k, lam, pairs):
        ok, nodes = lean_check(ms, k, lam, x, pairs)
        assert ok, x
        found.append((nodes, x))
    return min(found, key=lambda t: t[0]) if found else None


def main(cmd, ids):
    pairs = ma_pairs()
    inst = {r["id"]: r for r in csv.DictReader(open(ROOT / "instances.csv", encoding="utf-8"))}
    if cmd == "controls":
        tried = 0
        for r in inst.values():
            if r["status"] != "exists":
                continue
            v, k, lam, ms = parse_key(r["key"])
            for sign in (1, -1):
                for x in certs(ms, k, lam, pairs, sign):
                    raise AssertionError(("exists row killed", r["id"], x))
                tried += 1
        print(f"controls: {tried} (exists row, sign) searched, none killed")
        return
    rows = []
    for rid in ids:
        v, k, lam, ms = parse_key(inst[rid]["key"])
        b = best(ms, k, lam, pairs)
        if b is None:
            print(rid, inst[rid]["key"], "no certificate")
            continue
        nodes, x = b
        print(rid, inst[rid]["key"], inst[rid]["status"], f"p={x['p']} j={x['j']} ks={x['ks']} s={x['s']}",
              "V=" + str(x["V"]), "end=" + ("flat" if x["w"] is None else str(x["w"])), f"mirror nodes={nodes}")
        rows.append((rid, ms, k, lam, x, inst[rid]["key"]))
    if cmd == "write":
        write_part(1, rows)
        # settle lines only for rows still open (a row already `none` keeps its evidence)
        def evidence(x):
            end = "flat at the top" if x["w"] is None else "weights on the top list (C7)"
            quot = " × ".join(f"ZMod {d}" for d in [x["p"] ** x["j"]] + x["ks"])
            return (f"{CLAIM} on {quot} (p = {x['p']}, b = {x['b']}): "
                    f"lists {x['V']}, {end}; MaTowerRows Part01")
        TSV.write_text("".join(f"{rid}\tnone\t{evidence(x)}\t{PREFIX}.{rid}.not_hasSDS\n"
                               for rid, ms, k, lam, x, key in rows if inst[rid]["status"] == "open"),
                       encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2:])
