"""Independent check of scratch/nl/member_m*_S.txt and member_m7_sds.txt. Own code only (rgf.py)."""
import ast, sys, numpy as np
from rgf import Field, fwht, pds_params_direct, nl_params

NL = "../nl/"

def read_S(m):
    head, els = [], []
    for l in open(NL + "member_m%d_S.txt" % m):
        if l.startswith("#"):
            head.append(l)
        elif l.strip():
            els.append(int(l))
    return head, els

for m in (3, 4, 5, 6, 7):
    e = m - 2; q = 1 << e; n = 1 << m; r = n // 2 - 2; order = n * n
    head, els = read_S(m)
    assert len(els) == len(set(els)) and min(els) > 0 and max(els) < order
    v, k, lam, mu = nl_params(n, r)
    # 1. direct difference counts on every nonzero shift
    kk, inside, outside = pds_params_direct(els, order)
    # 2. Walsh spectrum, and the difference counts again from it (inverse transform of the squared spectrum)
    ind = np.zeros(order, dtype=np.int64); ind[els] = 1
    W = fwht(ind)
    auto = fwht(W * W)
    assert np.all(auto % order == 0)
    auto //= order
    cnt_in = set(auto[1:][ind[1:] == 1].tolist()); cnt_out = set(auto[1:][ind[1:] == 0].tolist())
    # 3. is the file the set the header describes? rebuild with own arithmetic and the stated moduli
    mod_big = int(head[1].split("modulus 0x")[1].split(")")[0], 16)
    mod16 = int(head[1].split("modulus 0x")[2].split(")")[0], 16)
    first = ast.literal_eval(head[2].split("):", 1)[1].strip())
    second = ast.literal_eval(head[3].split("):", 1)[1].strip())
    F = Field(2 * e, mod_big); K = Field(4, mod16)
    rebuilt = set()
    for x in range(1, F.size):
        i = F.dlog[x] % (q + 1)
        for y in range(16):
            j = None if y == 0 else K.dlog[y] % 3
            if i in first:
                ok = (y == 0) or (j == first[i])
            else:
                ok = (y != 0) and (j != second[i])
            if ok:
                rebuilt.add(x | (y << (2 * e)))
    nfirst, nsecond = len(first), len(second)
    bal = all(sum(1 for c in first.values() if c == j) == 1 + sum(1 for o in second.values() if o == j) for j in range(3))
    # label-free structure: closed under GF(q)* on x and under the order-5 subgroup on y
    gq = F.powtab[(F.size - 1) // (q - 1)] if q > 2 else 1
    u5 = K.powtab[3]
    S = set(els)
    closed = all(((F.mul(v_ & (F.size - 1), gq)) | ((v_ >> (2 * e)) << (2 * e))) in S for v_ in els) and \
             all(((v_ & (F.size - 1)) | (K.mul(v_ >> (2 * e), u5) << (2 * e))) in S for v_ in els)
    print("m=%d: |S|=%d (want %d); direct counts in S %s (want %d), off S %s (want %d); Walsh off 0 %s (want [%d, %d]); "
          "counts from Walsh^2: %s / %s; file == rebuilt from header: %s; first/second = %d/%d (want %d/%d); balanced: %s; cell-closed: %s"
          % (m, kk, k, sorted(inside), lam, sorted(outside), mu, sorted(set(W[1:].tolist())), r - n, r,
             sorted(cnt_in), sorted(cnt_out), rebuilt == S, nfirst, nsecond, q // 2 + 2, q // 2 - 1, bal, closed))
    sys.stdout.flush()
    assert kk == k and inside == {lam} and outside == {mu} and rebuilt == S and bal and closed

# ---- the signed set file
order = 1 << 14
lines = open(NL + "member_m7_sds.txt").read().split("\n")
header = lines[0]
rows = [l.split() for l in lines[1:] if l.strip()]
D = np.zeros(order, dtype=np.int64)
seen = set()
for t in rows:
    assert len(t) == 15 and all(b in "01" for b in t[:14]) and t[14] in "+-"
    v = 0
    for b in t[:14]:
        v = 2 * v + int(b)
    assert v not in seen
    seen.add(v)
    D[v] = 1 if t[14] == "+" else -1
plus = np.nonzero(D == 1)[0]; minus = np.nonzero(D == -1)[0]
_, S7 = read_S(7)
comp = sorted(set(range(1, order)) - set(S7))
print("SDS file header:", header)
print("rows %d, plus %d, minus %d (minus set = %s); plus set == V - 0 - S(file): %s"
      % (len(rows), len(plus), len(minus), minus.tolist(), plus.tolist() == comp))
# P as a PDS
kP, inP, outP = pds_params_direct(plus.tolist(), order)
print("P: |P|=%d, counts in P %s, off P %s; NL_128(65) = %s" % (kP, sorted(inP), sorted(outP), nl_params(128, 65)))
# autocorrelation of the signed map on every nonzero shift, from the definition, split by sign classes
ip = np.zeros(order, dtype=np.int64); ip[plus] = 1
im = np.zeros(order, dtype=np.int64); im[minus] = 1
vals = {}
for g in range(1, order):
    a = int(ip[plus ^ g].sum()) + int(im[minus ^ g].sum()) - int(im[plus ^ g].sum()) - int(ip[minus ^ g].sum())
    vals[a] = vals.get(a, 0) + 1
print("autocorrelation by definition, value -> number of shifts:", vals)
W = fwht(D)
auto = fwht(W * W); assert np.all(auto % order == 0); auto //= order
print("autocorrelation via Walsh: at 0 = %d, off 0 values %s; Walsh of D: at 0 = %d, |.| off 0 = %s"
      % (auto[0], sorted(set(auto[1:].tolist())), W[0], sorted(set(np.abs(W[1:]).tolist()))))
