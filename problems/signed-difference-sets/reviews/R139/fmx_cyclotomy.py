"""Section 9.4, 'Sets from cyclotomy': the element I_1 - I_3 of Feng-Momihara-Xiang (Sec. 4.3 with Lemma 2.5)
in Z_N, N = (q^2+q+1)/3, for q = 4, 7, 13, 16, 19, 25: is it a signed difference set with parameters
(N, (q-1)^2/3 + 1, (q-1)(q-4)/3)?"""
import random
import numpy as np
random.seed(139)

def powers_of_x(p, k, f):
    q = p ** k; seq = []; cur = [1] + [0] * (k - 1)
    for e in range(q - 1):
        code = 0
        for c in reversed(cur): code = code * p + c
        if e > 0 and code == 1: return []
        seq.append(code)
        top = cur[-1]; cur = [0] + cur[:-1]
        if top:
            for i in range(k): cur[i] = (cur[i] - top * f[i]) % p
    code = 0
    for c in reversed(cur): code = code * p + c
    return seq if code == 1 else []

def field(p, k):
    while True:
        f = [random.randrange(p) for _ in range(k)]
        if f[0] == 0: continue
        seq = powers_of_x(p, k, f)
        if len(seq) == p ** k - 1: return seq

for p, e in [(2, 2), (7, 1), (13, 1), (2, 4), (19, 1), (5, 2)]:
    q = p ** e
    N = (q * q + q + 1) // 3
    seq = np.array(field(p, 3 * e), dtype=np.int64)        # seq[i] = gamma^i in GF(q^3)
    L = seq % p                                            # an F_p-linear functional (digit 0)
    cls = np.arange(len(seq)) % N                          # C_a = gamma^a <gamma^N>
    cnt = np.zeros((N, p), dtype=np.int64)
    np.add.at(cnt, (cls, L), 1)
    assert all(len(set(row[1:])) == 1 for row in cnt), "periods not rational"
    eta = cnt[:, 0] - cnt[:, 1]
    vals = sorted(set(int(v) for v in eta))
    D = np.zeros(N, dtype=np.int64)
    D[eta == vals[0]] = 1; D[eta == vals[-1]] = -1
    F = np.fft.fft(D); ac = np.rint(np.fft.ifft(F * np.conj(F)).real).astype(np.int64)
    lam = sorted(set(int(v) for v in ac[1:]))
    print(f"q={q}: N={N}, Gauss periods {vals} (expected {[-3, -3 + q, -3 + 2 * q]}), |I1|={int((D == 1).sum())}, |I3|={int((D == -1).sum())}, "
          f"k={int(ac[0])} (stated {(q - 1) ** 2 // 3 + 1}), autocorrelation off 0: {lam} (stated {(q - 1) * (q - 4) // 3})")
