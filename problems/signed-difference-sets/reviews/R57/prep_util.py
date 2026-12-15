def inv(ns):
    powers = {}
    for n in ns:
        p = 2
        while n > 1:
            if n % p == 0:
                q = 1
                while n % p == 0:
                    n //= p; q *= p
                powers.setdefault(p, []).append(q)
            p += 1
    ln = max((len(v) for v in powers.values()), default=0)
    out = [1] * ln
    for v in powers.values():
        v.sort(reverse=True)
        for i, q in enumerate(v):
            out[ln - 1 - i] *= q
    return out
