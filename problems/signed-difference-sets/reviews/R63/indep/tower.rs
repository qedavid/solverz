// H99 refuter: independent level-by-level search on a Ma quotient H = C_{p^j} x K (own code, no shared code).
// Necessary conditions used, each re-derived in notes.md:
//  (C3) on every H_t = C_{p^(j-t)} x K (fibre c_t = p^t c): sum = s, sum of squares = k + lam(c_t - 1),
//       autocorrelation lam*c_t at every g != 0;
//  (Ma) on every u_t-coset (t < j) the p values are pairwise = mod p^b;  |Y_t| <= c_t;  p^min(t,b) | Y_t;
//  (M)  at every level: sum|Y_t| <= k, k - sum|Y_t| even, sum maxmark(Y_t(h), c_t) >= k.
// Usage: tower v k lam p j kshape(e.g. 2,4 or 1) max_nodes [both]   (both: s and -s)
// Output: KILL nodes | FOUND <Y_0> | CUT
use std::env;

struct P {
    p: i64, j: u32, pb: i64, b: u32, c: i64, k: i64, lam: i64, ko: usize,
    addt: Vec<Vec<Vec<usize>>>, // addt[t][a][g]
    nodes: u64, max_nodes: u64, cut: bool, found: Option<Vec<i64>>, c3calls: u64,
}

fn ipow(p: i64, e: u32) -> i64 { let mut r = 1; for _ in 0..e { r *= p; } r }

type Tup = (Vec<i64>, i64, i64);

impl P {
    fn ct(&self, t: u32) -> i64 { ipow(self.p, t) * self.c }
    fn dt(&self, t: u32) -> i64 { ipow(self.p, t.min(self.b)) }
    fn c3(&mut self, t: u32, y: &[i64], s: i64) -> bool {
        self.c3calls += 1;
        let ct = self.ct(t);
        if y.iter().sum::<i64>() != s { return false; }
        if y.iter().map(|v| v * v).sum::<i64>() != self.k + self.lam * (ct - 1) { return false; }
        let tbl = &self.addt[t as usize];
        let n = y.len();
        for g in 1..n {
            let mut acc = 0i64;
            for h in 0..n { acc += y[h] * y[tbl[h][g]]; }
            if acc != self.lam * ct { return false; }
        }
        true
    }
    fn mark(&self, t: u32, y: &[i64]) -> bool {
        let ct = self.ct(t);
        let a: i64 = y.iter().map(|v| v.abs()).sum();
        let top: i64 = y.iter().map(|&v| if (ct - v).rem_euclid(2) == 0 { ct } else { ct - 1 }).sum();
        a <= self.k && (self.k - a).rem_euclid(2) == 0 && top >= self.k
    }
    // all p-tuples for one coset of H_{t+1} with the given sum
    fn tuples(&self, t: u32, sum: i64) -> Vec<Tup> {
        let (ct, d, p) = (self.ct(t), self.dt(t), self.p as usize);
        let vals: Vec<i64> = (-ct..=ct).filter(|y| y.rem_euclid(d) == 0).collect();
        let mut out = Vec::new();
        fn rec(cls: &[i64], cur: &mut Vec<i64>, p: usize, left: i64, out: &mut Vec<Tup>, ct: i64) {
            if cur.len() == p {
                if left == 0 {
                    let sq = cur.iter().map(|v| v * v).sum();
                    let ab = cur.iter().map(|v| v.abs()).sum();
                    out.push((cur.clone(), sq, ab));
                }
                return;
            }
            let rem = (p - cur.len()) as i64;
            if left.abs() > rem * ct { return; }
            for &y in cls { cur.push(y); rec(cls, cur, p, left - y, out, ct); cur.pop(); }
        }
        for &y0 in &vals {
            let cls: Vec<i64> = vals.iter().cloned().filter(|y| (y - y0).rem_euclid(self.pb) == 0).collect();
            let mut cur = vec![y0];
            rec(&cls, &mut cur, p, sum - y0, &mut out, ct);
        }
        out.sort_by_key(|x| x.1);
        out
    }
    // build Y_t from Y_{t+1} = yup; true = stop (found or cut)
    fn level(&mut self, t: u32, yup: &[i64], s: i64) -> bool {
        let m = ipow(self.p, self.j - t - 1) as usize;
        let ko = self.ko;
        let nup = yup.len();
        let mut tl: Vec<Vec<Tup>> = Vec::with_capacity(nup);
        for q in 0..nup {
            let x = self.tuples(t, yup[q]);
            if x.is_empty() { return false; }
            tl.push(x);
        }
        let mut order: Vec<usize> = (0..nup).collect();
        order.sort_by_key(|&q| tl[q].len());
        let mut minsq = vec![0i64; nup + 1];
        let mut maxsq = vec![0i64; nup + 1];
        let mut minab = vec![0i64; nup + 1];
        for i in (0..nup).rev() {
            let q = order[i];
            minsq[i] = minsq[i + 1] + tl[q].iter().map(|x| x.1).min().unwrap();
            maxsq[i] = maxsq[i + 1] + tl[q].iter().map(|x| x.1).max().unwrap();
            minab[i] = minab[i + 1] + tl[q].iter().map(|x| x.2).min().unwrap();
        }
        let target = self.k + self.lam * (self.ct(t) - 1);
        let mut y = vec![0i64; nup * self.p as usize];
        let ctx = (target, m, ko);
        self.assign(t, s, &tl, &order, &minsq, &maxsq, &minab, ctx, 0, 0, 0, &mut y)
    }
    #[allow(clippy::too_many_arguments)]
    fn assign(&mut self, t: u32, s: i64, tl: &[Vec<Tup>], order: &[usize], minsq: &[i64], maxsq: &[i64],
              minab: &[i64], ctx: (i64, usize, usize), i: usize, sq: i64, ab: i64, y: &mut Vec<i64>) -> bool {
        let (target, m, ko) = ctx;
        self.nodes += 1;
        if self.nodes > self.max_nodes { self.cut = true; return true; }
        if sq + minsq[i] > target || sq + maxsq[i] < target || ab + minab[i] > self.k { return false; }
        if i == order.len() {
            if !self.c3(t, y, s) || !self.mark(t, y) { return false; }
            if t == 0 { self.found = Some(y.clone()); return true; }
            let snap = y.clone();
            return self.level(t - 1, &snap, s);
        }
        let q = order[i];
        let (xq, kq) = (q / ko, q % ko);
        for ti in 0..tl[q].len() {
            let (tsq, tab) = (tl[q][ti].1, tl[q][ti].2);
            for ii in 0..tl[q][ti].0.len() { y[(xq + ii * m) * ko + kq] = tl[q][ti].0[ii]; }
            if self.assign(t, s, tl, order, minsq, maxsq, minab, ctx, i + 1, sq + tsq, ab + tab, y) { return true; }
        }
        false
    }
    // Y_j on K: C3 with fibre p^j c, entries = 0 mod p^min(j,b), |.| <= p^j c
    fn roots(&mut self, s: i64) -> bool {
        let f = self.ct(self.j);
        let d = self.dt(self.j);
        let q = self.k + self.lam * (f - 1);
        let mut a = vec![0i64; self.ko];
        self.root_rec(0, 0, 0, (f, d, q), s, &mut a)
    }
    fn root_rec(&mut self, i: usize, sum: i64, sq: i64, fdq: (i64, i64, i64), s: i64, a: &mut Vec<i64>) -> bool {
        let (f, d, q) = fdq;
        self.nodes += 1;
        if self.nodes > self.max_nodes { self.cut = true; return true; }
        let n = self.ko;
        if i == n {
            if sum != s || sq != q { return false; }
            let jj = self.j;
            if !self.c3(jj, a, s) || !self.mark(jj, a) { return false; }
            let snap = a.clone();
            return self.level(jj - 1, &snap, s);
        }
        let rem = (n - i) as i64;
        let (ls, lq) = (s - sum, q - sq);
        if lq < 0 || ls * ls > rem * lq || ls.abs() > rem * f { return false; }
        let mut x = -(f / d) * d;
        while x <= f {
            if x * x <= lq {
                a[i] = x;
                if self.root_rec(i + 1, sum + x, sq + x * x, fdq, s, a) { return true; }
            }
            x += d;
        }
        a[i] = 0;
        false
    }
}

fn main() {
    let a: Vec<String> = env::args().skip(1).collect();
    let v: i64 = a[0].parse().unwrap();
    let k: i64 = a[1].parse().unwrap();
    let lam: i64 = a[2].parse().unwrap();
    let p: i64 = a[3].parse().unwrap();
    let j: u32 = a[4].parse().unwrap();
    let kshape: Vec<usize> = a[5].split(',').map(|x| x.parse::<usize>().unwrap()).filter(|&x| x > 1).collect();
    let max_nodes: u64 = a[6].parse().unwrap();
    let both = a.get(7).map(|x| x == "both").unwrap_or(false);
    let ko: usize = kshape.iter().product();
    let n = k - lam;
    let mut e = 0; let mut nn = n; while nn % p == 0 { nn /= p; e += 1; }
    let b = e / 2;
    assert!(b >= 1, "b = 0");
    assert!(ko as i64 % p != 0, "p divides |K|");
    let h = ipow(p, j) * ko as i64;
    assert!(v % h == 0, "|H| does not divide v");
    let c = v / h;
    let tot = k + lam * (v - 1);
    let s = (tot as f64).sqrt().round() as i64;
    assert!(s * s == tot, "k + lam(v-1) not a square");
    let kl = kshape.len();
    let coords = |x0: usize| -> Vec<usize> {
        let mut r = vec![0; kl];
        let mut x = x0;
        for i in (0..kl).rev() { r[i] = x % kshape[i]; x /= kshape[i]; }
        r
    };
    let mut kadd = vec![vec![0usize; ko]; ko];
    for x in 0..ko { for g in 0..ko {
        let (cx, cg) = (coords(x), coords(g));
        let mut idx = 0; for i in 0..kl { idx = idx * kshape[i] + (cx[i] + cg[i]) % kshape[i]; }
        kadd[x][g] = idx;
    } }
    let mut addt = Vec::new();
    for t in 0..=j {
        let pm = ipow(p, j - t) as usize; let nt = pm * ko;
        let mut tb = vec![vec![0usize; nt]; nt];
        for x in 0..nt { for g in 0..nt { tb[x][g] = ((x / ko + g / ko) % pm) * ko + kadd[x % ko][g % ko]; } }
        addt.push(tb);
    }
    let pb = ipow(p, b);
    let mut pr = P { p, j, pb, b, c, k, lam, ko, addt, nodes: 0, max_nodes, cut: false, found: None, c3calls: 0 };
    let signs: Vec<i64> = if both && s != 0 { vec![s, -s] } else { vec![s] };
    eprintln!("v={} k={} lam={} n={} p={} b={} nprime={} j={} K={:?} c={} s={}", v, k, lam, n, p, b, n / (pb * pb), j, kshape, c, s);
    for sg in signs {
        if pr.roots(sg) {
            if pr.cut { println!("CUT nodes={} c3={}", pr.nodes, pr.c3calls); return; }
            println!("FOUND s={} nodes={} Y0={:?}", sg, pr.nodes, pr.found.as_ref().unwrap());
            return;
        }
    }
    println!("KILL nodes={} c3={}", pr.nodes, pr.c3calls);
}
