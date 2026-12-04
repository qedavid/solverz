"""D14x kill test: how much could a non-cyclic Ma lemma gain at all?

Per row and prime p with b = floor(v_p(n)/2) >= 1, on the quotient S_p x K' (K' the largest quotient of the
p'-part with p self-conjugate mod exp K', or exp K' <= 2):
  marg_cyc  = p^b / (2 c_cyc),  c_cyc  = v / (exp(S_p) |K'|)   (C21 on the best cyclic quotient C_exp x K')
  marg_full = p^b / (2 c_full), c_full = v / (|S_p| |K'|)      (a hypothetical lemma that does not pay |S|/exp)
A "no-loss" non-cyclic Ma rule would kill iff marg_full > 1. It is refuted by any `exists` row it fires on.
Output: d14x_rows.tsv (all rows), summary on stdout.
"""
import csv, math, re, sys, collections

ROOT = sys.argv[1] if len(sys.argv) > 1 else '../..'
KEY = re.compile(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]*)\]\)')


def factor(n):
    out, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1; n //= d
        d += 1
    if n > 1: out[n] = out.get(n, 0) + 1
    return out


def ppart(d, p):
    a = 1
    while d % p == 0: d //= p; a *= p
    return a


def self_conj(p, m):
    """p^i = -1 mod m for some i (m coprime to p); m <= 2 counts as self-conjugate."""
    if m <= 2: return True
    x = p % m
    for _ in range(m):
        if x == m - 1: return True
        x = x * p % m
        if x == p % m: break
    return False


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def best_kprime(kinv, p):
    """max |K / mK| over m | exp K with p self-conjugate mod m."""
    if not kinv: return 1
    e = math.lcm(*kinv)
    return max(math.prod(math.gcd(k, m) for k in kinv) for m in divisors(e) if self_conj(p, m))


def analyse(v, k, lam, f):
    n = k - lam
    rec = []
    for p, a in factor(n).items():
        b = a // 2
        if b < 1 or v % p: continue
        sp = [ppart(d, p) for d in f if ppart(d, p) > 1]
        S, ex = math.prod(sp), max(sp)
        kinv = [d // ppart(d, p) for d in f if d // ppart(d, p) > 1]
        kp = best_kprime(kinv, p)
        c_cyc = v // (ex * kp); c_full = v // (S * kp)
        rec.append((p, b, S, ex, len(sp), kp, p ** b / (2 * c_cyc), p ** b / (2 * c_full)))
    return rec


def main():
    rows = list(csv.DictReader(open(f'{ROOT}/instances.csv', encoding='utf-8')))
    cls = dict(l.split() for l in open(f'{ROOT}/scratch/ideator/none/core_class.tsv'))
    kset = set(l.strip() for l in open(f'{ROOT}/scratch/ideator/none/core_K.txt'))
    out = open('d14x_rows.tsv', 'w')
    out.write('id\tstatus\tgroup\tv\tk\tlam\tf\tp\tb\tS\texpS\trankS\tKp\tmarg_cyc\tmarg_full\n')
    summ = collections.Counter(); fire_exists = []
    for r in rows:
        v, k, lam = map(int, KEY.match(r['key']).group(1, 2, 3))
        f = list(map(int, KEY.match(r['key']).group(4).split(',')))
        i = r['id']
        grp = ('Karith' if cls.get(i) in ('C', 'D2', 'D3') else 'Ksym') if i in kset else (cls.get(i, '-'))
        rec = analyse(v, k, lam, f)
        best_c = max((x[6] for x in rec), default=0.0)
        best_f = max((x[7] for x in rec), default=0.0)
        nc = any(x[4] > 1 for x in rec)  # some p | gcd(v, n) with b >= 1 has non-cyclic Sylow
        for x in rec:
            out.write(f"{i}\t{r['status']}\t{grp}\t{v}\t{k}\t{lam}\t{','.join(map(str, f))}\t" +
                      '\t'.join(str(y) if not isinstance(y, float) else f'{y:.4f}' for y in x) + '\n')
        if r['status'] == 'exists' and best_f > 1 and best_c <= 1:
            fire_exists.append((i, r['key'], round(best_c, 3), round(best_f, 3)))
        st = r['status'] if r['status'] != 'open' else 'open:' + grp
        summ[(st, 'cyc>1' if best_c > 1 else ('full>1' if best_f > 1 else ('nc' if nc else 'cyc/none')))] += 1
    for kk in sorted(summ): print(kk, summ[kk])
    print('exists rows where only the no-loss rule fires:', len(fire_exists))
    for x in fire_exists[:40]: print('  ', x)


if __name__ == '__main__':
    main()
