// Independent engine for brief 3 (own code; shares nothing with join.py / enumk.rs / kernel3.rs).
// SDS(v, k, lam) on G = prod Z_a  =  U x V  (U = Sylow parts for the primes of gcd(v, n), V the rest).
// 1. Contraction c on V: C10 (Lean) -> some V-translate has c fixed by M = {t : t in <q> mod expV for all q | n}.
// 2. Channel X = chi(D) in Z[zeta_u][V] per Galois class of nontrivial chi on U: X X^(-1) = n; Tan 2018 Thm 3.4
//    with t = 1 mod u admissible -> X^(t) = g X (unit 1). Lists: every translate of every normal form solution.
//    All cyclotomic arithmetic is exact (integer vectors in the power basis of Z[zeta_u]).
// 3. Join BY COLUMNS of V (not by classes): F_s = every fibre f in {0,+-1}^U with sum s whose value at every class
//    lies in that class's list values (built by lifting images through a chain of subgroups of U); then a DFS over
//    the columns h of V picks f_h in F_{c(h)} and keeps, per class, the list entries consistent with the columns.
//    A leaf is a D whose contraction and every channel are in the lists; it is checked exactly as an SDS.
// Usage: ind <k> <lam> <a1,a2,...> [--nosym] [--all] [--nothm] [--levels] [--sec S] [--fcap N] [--verbose]
use std::collections::{HashMap, HashSet};
use std::time::Instant;

fn gcd(a: i64, b: i64) -> i64 { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t; } a }
fn lcm(a: i64, b: i64) -> i64 { a / gcd(a, b) * b }
fn primes_of(mut n: i64) -> Vec<i64> {
    let mut out = vec![]; let mut d = 2;
    while d * d <= n { if n % d == 0 { out.push(d); while n % d == 0 { n /= d; } } d += 1; }
    if n > 1 { out.push(n); } out
}
fn mobius(n: i64) -> i64 {
    let mut r = 1; let mut m = n; let mut d = 2;
    while d * d <= m { if m % d == 0 { m /= d; if m % d == 0 { return 0; } r = -r; } d += 1; }
    if m > 1 { r = -r; } r
}
fn totient(n: i64) -> i64 { let mut r = n; for p in primes_of(n) { r = r / p * (p - 1); } r }
fn pw(b: i64, e: i64, m: i64) -> i64 { let mut r = 1 % m; for _ in 0..e { r = r * b % m; } r }

// ---------------------------------------------------------------- Z[zeta_u], exact
struct Cyc { u: usize, d: usize, red: Vec<Vec<i64>>, tr: Vec<i64> }
fn poly_div_exact(num: &[i64], den: &[i64]) -> Vec<i64> {
    // den monic; returns quotient, asserts zero remainder
    let mut r = num.to_vec(); let dn = den.len() - 1; let nq = r.len() - dn;
    let mut q = vec![0i64; nq];
    for i in (0..nq).rev() {
        let c = r[i + dn]; q[i] = c;
        for j in 0..=dn { r[i + j] -= c * den[j]; }
    }
    assert!(r.iter().all(|&x| x == 0), "cyclotomic division not exact");
    q
}
fn cyclo(u: usize, memo: &mut HashMap<usize, Vec<i64>>) -> Vec<i64> {
    if let Some(p) = memo.get(&u) { return p.clone(); }
    let mut num = vec![0i64; u + 1]; num[0] = -1; num[u] = 1;
    for dd in 1..u { if u % dd == 0 { let den = cyclo(dd, memo); num = poly_div_exact(&num, &den); } }
    memo.insert(u, num.clone()); num
}
impl Cyc {
    fn new(u: usize) -> Cyc {
        let mut memo = HashMap::new();
        let ph = cyclo(u, &mut memo); let d = ph.len() - 1;
        assert_eq!(d as i64, totient(u as i64));
        let mut red = vec![]; let mut cur = vec![0i64; d]; cur[0] = 1;
        for _ in 0..u {
            red.push(cur.clone());
            let top = cur[d - 1]; let mut nx = vec![0i64; d];
            for i in (1..d).rev() { nx[i] = cur[i - 1]; }
            for i in 0..d { nx[i] -= top * ph[i]; }
            cur = nx;
        }
        // red[u % u] must be 1: x^u = 1 mod Phi_u
        assert!(cur[0] == 1 && cur[1..].iter().all(|&x| x == 0), "x^u != 1 mod Phi_u");
        let tr = (0..d).map(|j| ramanujan(u as i64, j as i64)).collect();
        Cyc { u, d, red, tr }
    }
    fn reduce(&self, raw: &[i64]) -> Vec<i64> {
        let mut out = vec![0i64; self.d];
        for (j, &a) in raw.iter().enumerate() { if a != 0 { for (o, &r) in out.iter_mut().zip(&self.red[j % self.u]) { *o += a * r; } } }
        out
    }
    fn mul(&self, a: &[i64], b: &[i64]) -> Vec<i64> {
        let mut raw = vec![0i64; self.u];
        for (i, &x) in a.iter().enumerate() { if x != 0 { for (j, &y) in b.iter().enumerate() { raw[(i + j) % self.u] += x * y; } } }
        self.reduce(&raw)
    }
    fn conj(&self, a: &[i64]) -> Vec<i64> {
        let mut raw = vec![0i64; self.u];
        for (i, &x) in a.iter().enumerate() { raw[(self.u - i) % self.u] += x; }
        self.reduce(&raw)
    }
    fn trace(&self, a: &[i64]) -> i64 { a.iter().zip(&self.tr).map(|(x, t)| x * t).sum() }
    fn tform(&self, a: &[i64]) -> i64 { self.trace(&self.mul(a, &self.conj(a))) }
}
fn ramanujan(u: i64, j: i64) -> i64 {
    let g = if j % u == 0 { u } else { gcd(u, j) };
    let mut s = 0; for dd in 1..=g { if g % dd == 0 { s += mobius(u / dd) * dd; } } s
}

// ---------------------------------------------------------------- finite abelian groups (mixed radix, first coord most significant)
struct Grp { dims: Vec<usize>, size: usize, co: Vec<Vec<usize>> }
impl Grp {
    fn new(dims: Vec<usize>) -> Grp {
        let size = dims.iter().product::<usize>();
        let mut co = Vec::with_capacity(size);
        for i in 0..size { let mut r = i; let mut c = vec![0; dims.len()]; for j in (0..dims.len()).rev() { c[j] = r % dims[j]; r /= dims[j]; } co.push(c); }
        Grp { dims, size, co }
    }
    fn idx(&self, c: &[usize]) -> usize { let mut r = 0; for (j, &x) in c.iter().enumerate() { r = r * self.dims[j] + x % self.dims[j]; } r }
    fn add(&self, a: usize, b: usize) -> usize { let c: Vec<usize> = (0..self.dims.len()).map(|j| (self.co[a][j] + self.co[b][j]) % self.dims[j]).collect(); self.idx(&c) }
    fn neg(&self, a: usize) -> usize { let c: Vec<usize> = (0..self.dims.len()).map(|j| (self.dims[j] - self.co[a][j]) % self.dims[j]).collect(); self.idx(&c) }
    fn mulby(&self, t: i64, a: usize) -> usize { let c: Vec<usize> = (0..self.dims.len()).map(|j| ((self.co[a][j] as i64 * t).rem_euclid(self.dims[j] as i64)) as usize).collect(); self.idx(&c) }
    fn exp(&self) -> i64 { self.dims.iter().fold(1i64, |a, &b| lcm(a, b as i64)) }
}
fn orbits(n: usize, maps: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut seen = vec![false; n]; let mut out = vec![];
    for h in 0..n {
        if seen[h] { continue; }
        let mut o = vec![h]; seen[h] = true; let mut st = vec![h];
        while let Some(y) = st.pop() { for m in maps { let z = m[y]; if !seen[z] { seen[z] = true; o.push(z); st.push(z); } } }
        o.sort(); out.push(o);
    }
    out.sort_by(|a, b| b.len().cmp(&a.len()).then(a.cmp(b)));
    out
}

struct Ctx { k: i64, lam: i64, n: i64, v: i64, ug: Grp, vg: Grp, inv: Vec<usize>, udim_of: Vec<usize>, vdim_of: Vec<usize>,
    start: Instant, sec: f64, verbose: bool, nothm: bool }
impl Ctx {
    fn timeout(&self) -> bool { self.start.elapsed().as_secs_f64() > self.sec }
    fn units_v(&self) -> Vec<i64> { let e = self.vg.exp(); (1..=e).filter(|&t| gcd(t, e) == 1).map(|t| t % e).collect() }
    fn powers_mod(q: i64, m: i64) -> HashSet<i64> { let mut s = HashSet::new(); let mut x = 1 % m; while s.insert(x) { x = x * q % m; } s }
    /// M of C10: units t mod expV with t = q^f mod expV for every prime q | n.
    fn mult_m(&self) -> Vec<i64> {
        let e = self.vg.exp();
        let mut m: Vec<i64> = self.units_v();
        for q in primes_of(self.n) { let s = Ctx::powers_mod(q, e); m.retain(|t| s.contains(t)); }
        m
    }
    /// T_u: t mod expV such that the integer t~ = 1 mod u, t~ = t mod expV fixes every prime above n in Q(zeta_{u expV}):
    /// for each prime q | n, t~ is a power of q modulo the q-free part of u*expV.
    fn admissible(&self, u: i64) -> Vec<i64> {
        let e = self.vg.exp();
        let mut out = vec![];
        'outer: for t in self.units_v() {
            for q in primes_of(self.n) {
                let mut uq = u; while uq % q == 0 { uq /= q; }
                let modq = uq * e;                         // q-free part of lcm(u, expV) (gcd(u, e) = 1, q does not divide e)
                // find j with q^j = 1 mod uq and q^j = t mod e
                let mut x = 1 % modq; let mut ok = false;
                for _ in 0..modq + 1 {
                    if x % uq == 1 % uq && x % e == t % e { ok = true; break; }
                    x = x * q % modq;
                }
                if !ok { continue 'outer; }
            }
            out.push(t);
        }
        out
    }
}

// ---------------------------------------------------------------- 1. contraction
fn contraction(cx: &Ctx, both_signs: bool) -> (bool, Vec<Vec<i64>>) {
    let (n, lam, nu, nv) = (cx.n, cx.lam, cx.ug.size as i64, cx.vg.size);
    let s2 = n + lam * cx.v;
    if s2 < 0 { return (true, vec![]); }
    let s = (s2 as f64).sqrt().round() as i64;
    if s * s != s2 { return (true, vec![]); }
    let m = cx.mult_m();
    let maps: Vec<Vec<usize>> = m.iter().map(|&t| (0..nv).map(|h| cx.vg.mulby(t, h)).collect()).collect();
    let orbs = orbits(nv, &maps);
    let l: Vec<i64> = orbs.iter().map(|o| o.len() as i64).collect();
    let q = n + lam * nu;                    // sum c^2
    if q < 0 { return (true, vec![]); }
    let no = orbs.len();
    let mut tail = vec![0i64; no + 1]; for i in (0..no).rev() { tail[i] = tail[i + 1] + l[i]; }
    let mut out = vec![]; let mut a = vec![0i64; no];
    let targets: Vec<i64> = if both_signs { vec![s, -s] } else { vec![s] };
    fn rec(i: usize, rq: i64, sum: i64, supp: i64, a: &mut Vec<i64>, l: &[i64], tail: &[i64], nu: i64, targets: &[i64], leaves: &mut Vec<Vec<i64>>) {
        if rq == 0 { if targets.contains(&sum) { leaves.push(a.clone()); } return; }
        if i == l.len() { return; }
        // Cauchy-Schwarz: |target - sum| <= sqrt(tail * rq)
        if !targets.iter().any(|&t| (t - sum) * (t - sum) <= tail[i] * rq) { return; }
        for x in -nu..=nu {
            if l[i] * x * x > rq || l[i] * x.abs() > supp { continue; }
            a[i] = x; rec(i + 1, rq - l[i] * x * x, sum + l[i] * x, supp - l[i] * x.abs(), a, l, tail, nu, targets, leaves);
        }
        a[i] = 0;
    }
    let mut leaves = vec![];
    rec(0, q, 0, cx.k, &mut a, &l, &tail, nu, &targets, &mut leaves);
    for lf in leaves {
        let mut c = vec![0i64; nv];
        for (oi, o) in orbs.iter().enumerate() { for &h in o { c[h] = lf[oi]; } }
        // exact: c c^(-1) = n + lam |U| V
        let mut ok = true;
        for d in 0..nv {
            let mut acc = 0i64; for h in 0..nv { acc += c[h] * c[cx.vg.add(h, d)]; }
            let want = lam * nu + if d == 0 { n } else { 0 };
            if acc != want { ok = false; break; }
        }
        if ok { out.push(c); }
    }
    (true, out)
}

// ---------------------------------------------------------------- 2. value sets and channel lists
struct Val { r: Vec<i64>, t: i64, ms: i64 }
/// Every nonzero r = sum_j a_j zeta^j with |a_j| <= m (a fibre value), trace form T(r) <= b; minimal support sum |a_j|.
fn value_set(cy: &Cyc, m: i64, b: i64, cap: usize) -> Option<Vec<Val>> {
    let u = cy.u;
    let raw_count = (2 * m + 1) as f64;
    if raw_count.powi(u as i32) <= 2.0e8 {
        let mut best: HashMap<Vec<i64>, i64> = HashMap::new();
        let mut a = vec![-m; u];
        let mut r = cy.reduce(&a); let mut supp: i64 = a.iter().map(|x| x.abs()).sum();
        loop {
            if r.iter().any(|&x| x != 0) {
                let e = best.entry(r.clone()).or_insert(i64::MAX); if supp < *e { *e = supp; }
            }
            // odometer
            let mut j = 0;
            loop {
                if j == u { break; }
                if a[j] < m { a[j] += 1; supp += if a[j] > 0 { 1 } else { -1 }; for (x, y) in r.iter_mut().zip(&cy.red[j]) { *x += y; } break; }
                // wrap a[j] from m to -m
                for (x, y) in r.iter_mut().zip(&cy.red[j]) { *x -= 2 * m * y; }
                a[j] = -m; j += 1;
            }
            if j == u { break; }
        }
        let mut out = vec![];
        for (r, ms) in best { let t = cy.tform(&r); if t <= b { out.push(Val { r, t, ms }); } }
        if out.len() > cap { return None; }
        out.sort_by(|x, y| x.t.cmp(&y.t).then(x.r.cmp(&y.r)));
        return Some(out);
    }
    // prime power u = p^e: the power basis splits into p^(e-1) orthogonal blocks (indices r + i p^(e-1), i < p-1)
    let ps = primes_of(u as i64);
    if ps.len() != 1 { return None; }
    let p = ps[0] as usize; let blk = u / p;
    // per block: b_i = a_i - a_{p-1}; T_block = blk * (p sum b^2 - (sum b)^2); minimal support
    let mut comp: HashMap<Vec<i64>, i64> = HashMap::new();
    let mut a = vec![-m; p];
    loop {
        let bvec: Vec<i64> = (0..p - 1).map(|i| a[i] - a[p - 1]).collect();
        let s: i64 = a.iter().map(|x| x.abs()).sum();
        let e = comp.entry(bvec).or_insert(i64::MAX); if s < *e { *e = s; }
        let mut j = 0; while j < p && a[j] == m { a[j] = -m; j += 1; } if j == p { break; } a[j] += 1;
    }
    let mut comps: Vec<(Vec<i64>, i64, i64)> = comp.into_iter().map(|(bv, ms)| {
        let s1: i64 = bv.iter().sum(); let s2: i64 = bv.iter().map(|x| x * x).sum();
        let t = blk as i64 * (p as i64 * s2 - s1 * s1); (bv, t, ms) }).collect();
    comps.sort_by(|x, y| x.1.cmp(&y.1).then(x.0.cmp(&y.0)));
    let mut out = vec![]; let mut cur = vec![0usize; blk];
    fn rec(r: usize, rem: i64, ms: i64, cur: &mut Vec<usize>, comps: &[(Vec<i64>, i64, i64)], blk: usize, p: usize, d: usize, out: &mut Vec<Val>, cap: usize, b: i64) -> bool {
        if r == blk {
            let mut v = vec![0i64; d];
            for rr in 0..blk { for i in 0..p - 1 { v[rr + i * blk] = comps[cur[rr]].0[i]; } }
            if v.iter().any(|&x| x != 0) { out.push(Val { r: v, t: b - rem, ms }); if out.len() > cap { return false; } }
            return true;
        }
        for (ci, c) in comps.iter().enumerate() { if c.1 > rem { break; } cur[r] = ci; if !rec(r + 1, rem - c.1, ms + c.2, cur, comps, blk, p, d, out, cap, b) { return false; } }
        true
    }
    if !rec(0, b, 0, &mut cur, &comps, blk, p, cy.d, &mut out, cap, b) { return None; }
    // sanity: block trace formula equals the generic trace form on a few values
    for v in out.iter().take(50) { assert_eq!(v.t, cy.tform(&v.r), "block trace form mismatch"); }
    out.sort_by(|x, y| x.t.cmp(&y.t).then(x.r.cmp(&y.r)));
    Some(out)
}

struct Class { rep: usize, u: usize, ex: Vec<usize> /* chi(x) = zeta_u^ex[x] */ }
fn classes(ug: &Grp) -> Vec<Class> {
    let e = ug.exp();
    let units: Vec<i64> = (1..=e).filter(|&j| gcd(j, e) == 1).collect();
    let mut seen = vec![false; ug.size]; let mut out = vec![];
    for c in 1..ug.size {
        if seen[c] { continue; }
        for &j in &units { seen[ug.mulby(j, c)] = true; }
        let cc = &ug.co[c];
        let mut u = 1i64; for (i, &ci) in cc.iter().enumerate() { let ui = ug.dims[i] as i64; u = lcm(u, ui / gcd(ui, ci as i64)); }
        let ex = (0..ug.size).map(|x| {
            let mut s = 0i64; for i in 0..cc.len() { s += cc[i] as i64 * ug.co[x][i] as i64 * (e / ug.dims[i] as i64); }
            let s = s.rem_euclid(e); assert_eq!(s % (e / u), 0); (s / (e / u)) as usize }).collect();
        out.push(Class { rep: c, u: u as usize, ex });
    }
    out
}

struct ChanList { complete: bool, why: String, list: Vec<Vec<Vec<i64>>> /* entry -> h -> reduced value */, mode: char }
fn channel_list(cx: &Ctx, cy: &Cyc, leaf_cap: u64, val_cap: usize, list_sec: f64) -> ChanList {
    let t_start = Instant::now();
    let (n, nv) = (cx.n, cx.vg.size);
    let u = cy.u as i64; let d = cy.d;
    let m = cx.ug.size as i64 / u;
    let t_all = cx.admissible(u);
    // --nothm: no multiplier theorem, every X with X X^(-1) = n (form C)
    let tn: Vec<i64> = if cx.nothm { vec![] } else { t_all.iter().cloned().filter(|&t| t != 1 % cx.vg.exp()).collect() };
    let ve = cx.vg.exp();
    let mut setups: Vec<Vec<Vec<usize>>> = vec![];
    let mode;
    let mut tb = 0i64;
    if tn.is_empty() { mode = 'C'; setups.push((0..nv).map(|h| vec![h]).collect()); }
    else if tn.iter().any(|&t| gcd(t - 1, ve) == 1) {
        mode = 'A';
        let maps: Vec<Vec<usize>> = tn.iter().map(|&t| (0..nv).map(|h| cx.vg.mulby(t, h)).collect()).collect();
        setups.push(orbits(nv, &maps));
    } else {
        mode = 'B';
        let mut best = (usize::MAX, 0i64);
        for &t in &tn { let mp: Vec<usize> = (0..nv).map(|h| cx.vg.mulby(t, h)).collect(); let no = orbits(nv, &[mp]).len(); if no < best.0 { best = (no, t); } }
        tb = best.1;
        for g in 0..nv {   // every g in V (not only coset representatives)
            let mp: Vec<usize> = (0..nv).map(|h| cx.vg.add(cx.vg.mulby(tb, h), cx.vg.neg(g))).collect();
            setups.push(orbits(nv, &[mp]));
        }
    }
    let budget = d as i64 * n;
    if cx.verbose { eprintln!("  u={} T_u={:?} mode {} orbit sizes {:?}", u, t_all, mode, setups.iter().map(|o| o.iter().map(|x| x.len()).collect::<Vec<_>>()).take(2).collect::<Vec<_>>()); }
    let vals = match value_set(cy, m, budget, val_cap) { Some(v) => v, None => return ChanList { complete: false, why: format!("value set u={} too large", u), list: vec![], mode } };
    let target_norm: Vec<i64> = { let mut z = vec![0i64; d]; z[0] = n; z };
    let addv: Vec<Vec<usize>> = (0..nv).map(|h| (0..nv).map(|e| cx.vg.add(h, e)).collect()).collect();
    let vconj: Vec<Vec<i64>> = vals.iter().map(|v| cy.conj(&v.r)).collect();
    let mut sols: HashSet<Vec<Vec<i64>>> = HashSet::new();
    let mut leaves: u64 = 0;
    for orbs in &setups {
        let no = orbs.len();
        let l: Vec<i64> = orbs.iter().map(|o| o.len() as i64).collect();
        let mut tail = vec![0i64; no + 1]; for i in (0..no).rev() { tail[i] = tail[i + 1] + l[i]; }
        // reach[i][r]: orbits i.. can use exactly r
        let costs: Vec<i64> = { let mut c: Vec<i64> = vals.iter().map(|v| v.t).collect(); c.dedup(); c };
        let bu = budget as usize;
        let mut reach = vec![vec![false; bu + 1]; no + 1]; reach[no][0] = true;
        for i in (0..no).rev() {
            for r in 0..=bu { if reach[i + 1][r] { reach[i][r] = true; for &c in &costs { let nr = r + (l[i] * c) as usize; if nr > bu { break; } reach[i][nr] = true; } } }
        }
        struct St<'a> { cy: &'a Cyc, vals: &'a [Val], l: &'a [i64], tail: &'a [i64], reach: &'a [Vec<bool>], phin: i64, assign: Vec<Option<usize>>, leaves: u64, cap: u64, cut: bool, out: Vec<Vec<Option<usize>>>, ticks: u64, t0: Instant, lsec: f64, orb_of: Vec<usize>, addv: &'a [Vec<usize>], vconj: &'a [Vec<i64>], gram: Vec<i64>, sbuf: Vec<Vec<i64>> }
        fn prune_trivial(a: i64, b: i64, c: i64) -> bool {
            // true if |sqrt(a) - sqrt(b)| > sqrt(c)  (exact, i128)
            let (a, b, c) = (a as i128, b as i128, c as i128);
            let x = a - b - c; if x > 0 && x * x > 4 * b * c { return true; }
            let y = b - a - c; if y > 0 && y * y > 4 * a * c { return true; }
            false
        }
        fn tq(g: &[i64], s: &[i64]) -> i64 {
            // trace form T(s) = s^T G s, G_ij = Tr(zeta^(i-j)) (exact integers, no allocation)
            let d = s.len(); let mut t = 0i64;
            for i in 0..d { if s[i] != 0 { let mut row = 0i64; for j in 0..d { row += g[i * d + j] * s[j]; } t += s[i] * row; } }
            t
        }
        fn rec(st: &mut St, i: usize, rem: i64, supp: i64) {
            if st.cut { return; }
            st.ticks += 1;
            if st.ticks & 0xffff == 0 && st.t0.elapsed().as_secs_f64() > st.lsec { st.cut = true; return; }
            if rem == 0 { st.leaves += 1; if st.leaves > st.cap { st.cut = true; return; }
                let s = st.sbuf[i].clone();
                if tq(&st.gram, &s) != st.phin { return; }      // necessary: T(psi0(X)) = phi(u) n
                // trivial character exactly: s conj(s) = n
                let nn = st.cy.mul(&s, &st.cy.conj(&s)); let mut want = vec![0i64; st.cy.d]; want[0] = st.phin / st.cy.d as i64;
                if nn != want { return; }
                // exact X X^(-1) = n at every nonzero shift, early exit (reduction mod Phi_u is linear: reduce once per shift)
                let (u, d, nv) = (st.cy.u, st.cy.d, st.orb_of.len());
                let xi: Vec<Option<usize>> = (0..nv).map(|h| st.assign[st.orb_of[h]]).collect();
                let mut raw = vec![0i64; u];
                for e in 1..nv {
                    for r in raw.iter_mut() { *r = 0; }
                    for h in 0..nv { if let (Some(a), Some(b)) = (xi[h], xi[st.addv[h][e]]) {
                        let x = &st.vals[a].r; let y = &st.vconj[b];
                        for i in 0..d { if x[i] != 0 { for j in 0..d { raw[(i + j) % u] += x[i] * y[j]; } } } } }
                    if st.cy.reduce(&raw).iter().any(|&z| z != 0) { return; }
                }
                st.out.push(st.assign.clone());
                return; }
            if i == st.l.len() || !st.reach[i][rem as usize] { return; }
            let a = tq(&st.gram, &st.sbuf[i]);
            if prune_trivial(a, st.phin, st.tail[i] * rem) { return; }
            { let (lo, hi) = st.sbuf.split_at_mut(i + 1); hi[0].copy_from_slice(&lo[i]); }
            st.assign[i] = None; rec(st, i + 1, rem, supp);
            let li = st.l[i];
            let vals = st.vals;
            for (vi, v) in vals.iter().enumerate() {
                if li * v.t > rem { break; }
                if li * v.ms > supp { continue; }
                if !st.reach[i + 1][(rem - li * v.t) as usize] { continue; }
                { let (lo, hi) = st.sbuf.split_at_mut(i + 1); for k in 0..v.r.len() { hi[0][k] = lo[i][k] + li * v.r[k]; } }
                st.assign[i] = Some(vi); rec(st, i + 1, rem - li * v.t, supp - li * v.ms);
                if st.cut { return; }
            }
            st.assign[i] = None;
        }
        let mut st = St { cy, vals: &vals, l: &l, tail: &tail, reach: &reach, phin: budget, assign: vec![None; no], leaves: 0, cap: leaf_cap, cut: false, out: vec![], ticks: 0, t0: t_start, lsec: list_sec, orb_of: { let mut ob = vec![0usize; nv]; for (oi, o) in orbs.iter().enumerate() { for &h in o { ob[h] = oi; } } ob }, addv: &addv, vconj: &vconj, gram: (0..d * d).map(|ij| ramanujan(u, (ij / d) as i64 - (ij % d) as i64)).collect(), sbuf: vec![vec![0i64; d]; no + 1] };
        rec(&mut st, 0, budget, cx.k);
        leaves += st.leaves;
        if st.cut { return ChanList { complete: false, why: format!("u={} leaf cap", u), list: vec![], mode }; }
        for asg in st.out {
            let mut x = vec![vec![0i64; d]; nv];
            for (oi, o) in orbs.iter().enumerate() { if let Some(vi) = asg[oi] { for &h in o { x[h] = vals[vi].r.clone(); } } }
            // exact: X X^(-1) = n, i.e. sum_h X(h) conj X(h + e) = n [e = 0]
            let conjx: Vec<Vec<i64>> = x.iter().map(|z| cy.conj(z)).collect();
            let mut ok = true;
            for e in 0..nv {
                let mut acc = vec![0i64; d];
                for h in 0..nv { let p = cy.mul(&x[h], &conjx[cx.vg.add(h, e)]); for (a, b) in acc.iter_mut().zip(&p) { *a += b; } }
                let want = if e == 0 { target_norm.clone() } else { vec![0i64; d] };
                if acc != want { ok = false; break; }
            }
            if ok { sols.insert(x); }
        }
        if cx.timeout() { return ChanList { complete: false, why: "timeout in lists".into(), list: vec![], mode }; }
    }
    let _ = leaves;
    // all translates
    let mut all: HashSet<Vec<Vec<i64>>> = HashSet::new();
    for x in &sols { for a in 0..nv { let y: Vec<Vec<i64>> = (0..nv).map(|h| x[cx.vg.add(h, a)].clone()).collect(); all.insert(y); } }
    let mut list: Vec<Vec<Vec<i64>>> = all.into_iter().collect();
    if mode == 'B' {
        // every admissible t: X(t h) = X(h + a) for some a
        list.retain(|x| t_all.iter().all(|&t| (0..nv).any(|a| (0..nv).all(|h| x[cx.vg.mulby(t, h)] == x[cx.vg.add(h, a)]))));
    }
    let _ = tb;
    list.sort();
    ChanList { complete: true, why: String::new(), list, mode }
}

// ---------------------------------------------------------------- 3. fibres by lifting, then the join by columns
struct Fibres { f: Vec<Vec<i8>>, vid: Vec<Vec<u32>> /* per fibre, per available class */ }
/// Every f in {0,+-1}^U with sum s, support <= kmax, and value id at every class (allowed, if given).
/// None: more than `cap` images at some level, or timeout.
fn fibres(cx: &Ctx, s: i64, cls: &[(&Class, &Cyc, &HashMap<Vec<i64>, u32>)], kmax: i64, cap: usize, allowed: Option<&Vec<Vec<bool>>>) -> Option<Fibres> {
    let ug = &cx.ug; let r = ug.dims.len(); let nu = ug.size as i64; let ncl = cls.len();
    if s.abs() > nu || s.abs() > kmax { return Some(Fibres { f: vec![], vid: vec![] }); }
    let mut dcur = vec![1usize; r];
    // images, flat: imgs[i*w .. (i+1)*w], ids[i*ncl .. (i+1)*ncl]
    let mut w = 1usize;
    let mut imgs: Vec<i8> = vec![s as i8]; let mut ids: Vec<u32> = vec![u32::MAX; ncl];
    let mut checked = vec![false; ncl];
    let checkable = |dd: &Vec<usize>, c: &Class| -> bool { (0..r).all(|i| (ug.co[c.rep][i] * dd[i]) % ug.dims[i] == 0) };
    while dcur != ug.dims {
        let mut best: Option<(usize, usize, usize)> = None;
        for i in 0..r { if dcur[i] == ug.dims[i] { continue; }
            let p = primes_of((ug.dims[i] / dcur[i]) as i64)[0] as usize;
            let mut dd = dcur.clone(); dd[i] *= p;
            let cnt = cls.iter().enumerate().filter(|(ci, c)| !checked[*ci] && checkable(&dd, c.0)).count();
            if best.map_or(true, |b| cnt > b.2) { best = Some((i, p, cnt)); } }
        let (fi, p, _) = best.unwrap();
        let mut dn = dcur.clone(); dn[fi] *= p;
        let pg = Grp::new(dcur.clone()); let cg = Grp::new(dn.clone());
        let kchild = nu / cg.size as i64;
        let mut kids = vec![vec![0usize; p]; pg.size];
        for ci in 0..cg.size { let c = &cg.co[ci]; let mut pc = c.clone(); pc[fi] = c[fi] % dcur[fi]; let j = c[fi] / dcur[fi]; kids[pg.idx(&pc)][j] = ci; }
        let kpar = nu / pg.size as i64;
        let mut splits: HashMap<i8, Vec<Vec<i8>>> = HashMap::new();
        for a in -kpar..=kpar {
            let mut out = vec![]; let mut cur = vec![-kchild; p];
            loop { if cur.iter().sum::<i64>() == a { out.push(cur.iter().map(|&x| x as i8).collect()); }
                let mut j = 0; while j < p && cur[j] == kchild { cur[j] = -kchild; j += 1; } if j == p { break; } cur[j] += 1; }
            splits.insert(a as i8, out);
        }
        let newc: Vec<usize> = (0..ncl).filter(|&ci| !checked[ci] && checkable(&dn, cls[ci].0)).collect();
        let exmaps: Vec<Vec<usize>> = newc.iter().map(|&ci| { let c = cls[ci].0; (0..cg.size).map(|y| c.ex[ug.idx(&cg.co[y])]).collect() }).collect();
        let wn = cg.size;
        let mut nimgs: Vec<i8> = vec![]; let mut nids: Vec<u32> = vec![];
        let nimg = imgs.len() / w;
        for ii in 0..nimg {
            let img = &imgs[ii * w..(ii + 1) * w]; let id0 = &ids[ii * ncl..(ii + 1) * ncl];
            let mut child = vec![0i8; wn];
            fn gen(pos: usize, supp: i64, kmax: i64, img: &[i8], kids: &[Vec<usize>], splits: &HashMap<i8, Vec<Vec<i8>>>, child: &mut Vec<i8>, f: &mut dyn FnMut(&Vec<i8>) -> bool) -> bool {
                if pos == img.len() { return f(child); }
                for sp in &splits[&img[pos]] {
                    let sa: i64 = sp.iter().map(|&x| (x as i64).abs()).sum();
                    if supp + sa > kmax { continue; }
                    for (j, &x) in sp.iter().enumerate() { child[kids[pos][j]] = x; }
                    if !gen(pos + 1, supp + sa, kmax, img, kids, splits, child, f) { return false; } }
                true
            }
            let mut overflow = false;
            let ok = gen(0, 0, kmax, img, &kids, &splits, &mut child, &mut |ch: &Vec<i8>| {
                let mut nid: Vec<u32> = id0.to_vec();
                for (k2, &ci) in newc.iter().enumerate() {
                    let (cy, map) = (cls[ci].1, cls[ci].2);
                    let mut raw = vec![0i64; cy.u];
                    for (y, &x) in ch.iter().enumerate() { if x != 0 { raw[exmaps[k2][y]] += x as i64; } }
                    match map.get(&cy.reduce(&raw)) {
                        Some(&id) => { if let Some(al) = allowed { if !al[ci][id as usize] { return true; } } nid[ci] = id }
                        None => return true }
                }
                nimgs.extend_from_slice(ch); nids.extend_from_slice(&nid);
                if nimgs.len() / wn > cap { overflow = true; return false; }
                true
            });
            if !ok || overflow { return None; }
            if ii & 0xff == 0 && cx.timeout() { return None; }
        }
        for &ci in &newc { checked[ci] = true; }
        imgs = nimgs; ids = nids; w = wn; dcur = dn;
        if cx.verbose { eprintln!("  lift s={} level {:?}: {} images", s, dcur, imgs.len() / w); }
        if imgs.is_empty() { break; }
    }
    let nimg = if imgs.is_empty() { 0 } else { imgs.len() / w };
    assert!(nimg == 0 || checked.iter().all(|&c| c));
    Some(Fibres { f: (0..nimg).map(|i| imgs[i * w..(i + 1) * w].to_vec()).collect(), vid: (0..nimg).map(|i| ids[i * ncl..(i + 1) * ncl].to_vec()).collect() })
}

/// Partial joins: fibres with the same value at every available class are interchangeable except for their support;
/// keep one of least support per value tuple (a D with other fibres maps to one with these, support not larger).
fn dedup_by_values(f: Fibres) -> Fibres {
    let mut best: HashMap<Vec<u32>, usize> = HashMap::new();
    for i in 0..f.f.len() {
        let sp = |k: usize| f.f[k].iter().map(|&x| (x as i64).abs()).sum::<i64>();
        match best.get(&f.vid[i]) { Some(&j) if sp(j) <= sp(i) => {}, _ => { best.insert(f.vid[i].clone(), i); } }
    }
    let mut keep: Vec<usize> = best.into_values().collect(); keep.sort();
    Fibres { f: keep.iter().map(|&i| f.f[i].clone()).collect(), vid: keep.iter().map(|&i| f.vid[i].clone()).collect() }
}
fn exact_sds(cx: &Ctx, d: &[Vec<i8>]) -> bool {
    // d[h][x]; check sum_{x,h} D(x,h) D(x+y,h+e) = n [y=0,e=0] + lam
    let (nu, nv) = (cx.ug.size, cx.vg.size);
    let uadd: Vec<Vec<usize>> = (0..nu).map(|a| (0..nu).map(|b| cx.ug.add(a, b)).collect()).collect();
    let vadd: Vec<Vec<usize>> = (0..nv).map(|a| (0..nv).map(|b| cx.vg.add(a, b)).collect()).collect();
    for y in 0..nu { for e in 0..nv {
        let mut acc = 0i64;
        for h in 0..nv { for x in 0..nu { let a = d[h][x] as i64; if a != 0 { acc += a * d[vadd[h][e]][uadd[x][y]] as i64; } } }
        let want = cx.lam + if y == 0 && e == 0 { cx.n } else { 0 };
        if acc != want { return false; }
    } }
    true
}
fn to_word(cx: &Ctx, d: &[Vec<i8>]) -> String {
    let g = Grp::new(cx.inv.clone());
    let mut s = String::new();
    for gi in 0..g.size {
        let c = &g.co[gi];
        let mut xu = vec![]; let mut xv = vec![];
        for (j, &a) in cx.inv.iter().enumerate() { let (u, w) = (cx.udim_of[j], cx.vdim_of[j]); let _ = a; if u > 1 { xu.push(c[j] % u); } if w > 1 { xv.push(c[j] % w); } }
        let x = d[cx.vg.idx(&xv)][cx.ug.idx(&xu)];
        s.push(match x { 1 => '+', -1 => '-', _ => '0' });
    }
    s
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let k: i64 = args[1].parse().unwrap(); let lam: i64 = args[2].parse().unwrap();
    let inv: Vec<usize> = args[3].split(',').map(|x| x.parse().unwrap()).collect();
    let nosym = args.iter().any(|a| a == "--nosym"); let all = args.iter().any(|a| a == "--all");
    let verbose = args.iter().any(|a| a == "--verbose");
    let nothm = args.iter().any(|a| a == "--nothm");
    let levels = args.iter().any(|a| a == "--levels");
    let hybrid = args.iter().any(|a| a == "--hybrid");
    let list_sec: f64 = args.iter().position(|a| a == "--listsec").map(|i| args[i + 1].parse().unwrap()).unwrap_or(40.0);
    let leafcap: u64 = args.iter().position(|a| a == "--leafcap").map(|i| args[i + 1].parse().unwrap()).unwrap_or(2_000_000_000);
    let sec: f64 = args.iter().position(|a| a == "--sec").map(|i| args[i + 1].parse().unwrap()).unwrap_or(120.0);
    let fcap: usize = args.iter().position(|a| a == "--fcap").map(|i| args[i + 1].parse().unwrap()).unwrap_or(3_000_000);
    let v: i64 = inv.iter().map(|&a| a as i64).product();
    let n = k - lam;
    let start = Instant::now();
    let ps: Vec<i64> = primes_of(v).into_iter().filter(|p| n % p == 0).collect();
    let part = |a: usize| -> usize { let mut r = 1usize; for &p in &ps { while (a / r) % p as usize == 0 { r *= p as usize; } } r };
    let udim_of: Vec<usize> = inv.iter().map(|&a| part(a)).collect();
    let vdim_of: Vec<usize> = inv.iter().zip(&udim_of).map(|(&a, &u)| a / u).collect();
    let ug = Grp::new(udim_of.iter().cloned().filter(|&x| x > 1).collect());
    let vg = Grp::new(vdim_of.iter().cloned().filter(|&x| x > 1).collect());
    let cx = Ctx { k, lam, n, v, ug, vg, inv: inv.clone(), udim_of, vdim_of, start, sec, verbose, nothm };
    let mut info: Vec<String> = vec![format!("U={:?} V={:?} n={}", cx.ug.dims, cx.vg.dims, n)];
    let out = |status: &str, reason: &str, info: &Vec<String>| { println!("RESULT\t{}\t{}\t{:.2}\t{}", status, reason, cx.start.elapsed().as_secs_f64(), info.join("; ")); };
    if n <= 0 || ps.is_empty() || cx.vg.size == 1 || cx.ug.size == 1 { out("na", "outside the setting", &info); return; }
    // 1. contraction
    let (_, clist) = contraction(&cx, nosym);
    info.push(format!("M={:?} contractions={}", cx.mult_m(), clist.len()));
    if clist.is_empty() { out("none", "no contraction", &info); return; }
    // 2. channel lists
    let cls = classes(&cx.ug);
    let mut cyc: HashMap<usize, Cyc> = HashMap::new();
    for c in &cls { cyc.entry(c.u).or_insert_with(|| Cyc::new(c.u)); }
    // one list per order u (it depends only on u), smallest orders first; an empty complete list ends the row
    let mut us: Vec<usize> = cls.iter().map(|c| c.u).collect(); us.sort(); us.dedup();
    let mut byu: HashMap<usize, ChanList> = HashMap::new();
    for &u in &us {
        if cx.timeout() { break; }
        let cl = channel_list(&cx, &cyc[&u], leafcap, 3_000_000, list_sec);
        if cx.verbose { eprintln!("u={} mode {} complete {} entries {} {}", u, cl.mode, cl.complete, cl.list.len(), cl.why); }
        let empty = cl.complete && cl.list.is_empty();
        byu.insert(u, cl);
        if empty { break; }
    }
    // E34 (2026-12-01): --listsonly prints the contraction count and one list size per order u, then stops
    if args.iter().any(|a| a == "--listsonly") {
        let summary: Vec<String> = us.iter().map(|u| match byu.get(u) {
            Some(l) => format!("u{}{}:{}", u, l.mode, if l.complete { l.list.len().to_string() } else { "cut".into() }),
            None => format!("u{}:notrun", u) }).collect();
        info.push(format!("orders [{}]", summary.join(" ")));
        out("lists", "lists only", &info); return;
    }
    let lists: Vec<ChanList> = cls.iter().map(|c| match byu.get(&c.u) { Some(l) => ChanList { complete: l.complete, why: l.why.clone(), list: l.list.clone(), mode: l.mode },
        None => ChanList { complete: false, why: "not computed".into(), list: vec![], mode: '-' } }).collect();
    if let Some((u, _)) = byu.iter().find(|(_, l)| l.complete && l.list.is_empty()) { info.push(format!("lists computed for orders {:?}", byu.keys().collect::<Vec<_>>())); out("none", &format!("no channel of order {}", u), &info); return; }
    if byu.len() < us.len() { out("undecided", "timeout in lists", &info); return; }

    let summary: Vec<String> = cls.iter().zip(&lists).map(|(c, l)| format!("u{}{}:{}", c.u, l.mode, if l.complete { l.list.len().to_string() } else { "cut".into() })).collect();
    info.push(format!("lists [{}]", summary.join(" ")));
    for (c, l) in cls.iter().zip(&lists) { if l.complete && l.list.is_empty() { out("none", &format!("no channel of order {}", c.u), &info); return; } }
    let avail: Vec<usize> = (0..cls.len()).filter(|&i| lists[i].complete).collect();
    if avail.is_empty() { out("undecided", "no channel list complete", &info); return; }
    let partial = avail.len() < cls.len();
    // value ids
    let mut maps: Vec<HashMap<Vec<i64>, u32>> = vec![HashMap::new(); cls.len()];
    let mut ent: Vec<Vec<Vec<u32>>> = vec![vec![]; cls.len()];   // class -> entry -> h -> id
    for &i in &avail {
        for x in &lists[i].list { let row: Vec<u32> = x.iter().map(|z| { let l = maps[i].len() as u32; *maps[i].entry(z.clone()).or_insert(l) }).collect(); ent[i].push(row); }
    }
    let nv = cx.vg.size; let nu = cx.ug.size;
    let clsref: Vec<(&Class, &Cyc, &HashMap<Vec<i64>, u32>)> = avail.iter().map(|&i| (&cls[i], &cyc[&cls[i].u], &maps[i])).collect();
    if levels {
        let nvid: Vec<usize> = avail.iter().map(|&i| maps[i].len()).collect();
        let entrefs: Vec<&Vec<Vec<u32>>> = avail.iter().map(|&i| &ent[i]).collect();
        let (st, why, stat) = join_levels(&cx, &clist, &clsref, entrefs, &nvid, partial, all, fcap, !nosym);
        info.push(stat); out(&st, &why, &info); return;
    }
    // 3. per contraction: fibres and the column DFS
    let ncl = avail.len();
    let nvid: Vec<usize> = avail.iter().map(|&i| maps[i].len()).collect();
    // support cap of a fibre with sum s: k - sum over the other columns of |c(h')|, maximised over contractions
    let mut kmaxs: HashMap<i64, i64> = HashMap::new();
    for c in &clist { let tot: i64 = c.iter().map(|x| x.abs()).sum(); for &sv in c { let km = cx.k - (tot - sv.abs()); let e = kmaxs.entry(sv).or_insert(i64::MIN); if km > *e { *e = km; } } }
    let mut fcache: HashMap<i64, Fibres> = HashMap::new();
    let mut lazy: HashSet<i64> = HashSet::new();
    let mut fidx: HashMap<i64, Vec<Vec<Vec<u32>>>> = HashMap::new();
    let mut fib_sizes = vec![];
    let mut svals: Vec<(i64, i64)> = kmaxs.iter().map(|(&a, &b)| (a, b)).collect(); svals.sort();
    for &(sv, km) in &svals {
        match fibres(&cx, sv, &clsref, km, fcap / 4, None).map(|f| if partial { dedup_by_values(f) } else { f }) {
            Some(f) => { fib_sizes.push(format!("{}:{}", sv, f.f.len()));
                let mut ix: Vec<Vec<Vec<u32>>> = (0..ncl).map(|a| vec![vec![]; nvid[a]]).collect();
                for fi in 0..f.f.len() { for a in 0..ncl { ix[a][f.vid[fi][a] as usize].push(fi as u32); } }
                fidx.insert(sv, ix);
                fcache.insert(sv, f); }
            None => { if cx.timeout() { info.push(format!("fibres {}", fib_sizes.join(","))); out("undecided", "timeout building fibres", &info); return; }
                fib_sizes.push(format!("{}:lazy", sv)); lazy.insert(sv); }
        }
    }
    struct J<'a> { cx: &'a Ctx, c: &'a [i64], fc: &'a HashMap<i64, Fibres>, fidx: &'a HashMap<i64, Vec<Vec<Vec<u32>>>>,
        lazy: &'a HashSet<i64>, cls: &'a [(&'a Class, &'a Cyc, &'a HashMap<Vec<i64>, u32>)], fcap: usize, lazy_gen: u64, lazy_max: usize,
        ent: Vec<&'a Vec<Vec<u32>>>, nvid: &'a [usize], pick: Vec<(usize, Vec<i8>)>, nodes: u64, nsol: u64, all: bool, nosym: bool, word: String, partial: bool, cut: bool, why: String, bad: u64, decisions: usize, class_branches: u64, hybrid: bool }
    fn canon_min(f: &[i8], cx: &Ctx) -> bool {
        // is f the lexicographically smallest of its U-translates  x -> f(x + y)?
        let nu = cx.ug.size;
        for y in 1..nu { let mut lt = std::cmp::Ordering::Equal;
            for x in 0..nu { let a = f[cx.ug.add(x, y)]; let b = f[x]; if a != b { lt = a.cmp(&b); break; } }
            if lt == std::cmp::Ordering::Less { return false; } }
        true
    }
    fn dfs(j: &mut J, alive: &Vec<Vec<u32>>, remaining: &Vec<usize>, supp: i64) {
        if j.cut || (!j.all && j.nsol > 0) { return; }
        j.nodes += 1;
        if j.nodes & 0xff == 0 && j.cx.timeout() { j.cut = true; j.why = "join timeout".into(); return; }
        let depth = j.pick.len();
        if remaining.is_empty() {
            let nv = j.c.len();
            let mut d = vec![vec![0i8; j.cx.ug.size]; nv];
            for (h, f) in &j.pick { d[*h] = f.clone(); }
            if j.partial { j.nsol += 1; return; }
            if exact_sds(j.cx, &d) { j.nsol += 1; if j.word.is_empty() { j.word = to_word(j.cx, &d); } } else { j.bad += 1; }
            return;
        }
        let ncl = alive.len();
        let mut best: Option<(usize, usize, usize)> = None;   // (estimate, position in remaining, class)
        let mut flags_all: Vec<Vec<Vec<bool>>> = Vec::with_capacity(remaining.len());
        for (pos, &h) in remaining.iter().enumerate() {
            let sv = j.c[h]; let is_lazy = j.lazy.contains(&sv);
            let mut flags: Vec<Vec<bool>> = Vec::with_capacity(ncl);
            let mut est_min = (usize::MAX, 0usize);
            for a in 0..ncl {
                let mut fl = vec![false; j.nvid[a]]; let mut est = 0usize;
                for &e in &alive[a] { let id = j.ent[a][e as usize][h] as usize; if !fl[id] { fl[id] = true; if !is_lazy { est += j.fidx[&sv][a][id].len(); } } }
                if !is_lazy && est < est_min.0 { est_min = (est, a); }
                flags.push(fl);
            }
            if !is_lazy && est_min.0 == 0 { return; }
            let est = if is_lazy { usize::MAX / 2 } else { est_min.0 };
            if best.map_or(true, |b| est < b.0) { best = Some((est, pos, est_min.1)); }
            flags_all.push(flags);
        }
        let (best_est, pos, a0) = best.unwrap();
        // branch on a class instead when its surviving entries are fewer than the cheapest column's fibres
        if let Some((ca, clen)) = (0..ncl).filter(|&a| alive[a].len() > 1).map(|a| (a, alive[a].len())).min_by_key(|x| x.1) {
            if j.hybrid && clen < best_est {
                j.class_branches += 1;
                for &e in &alive[ca] {
                    let mut nal = alive.clone(); nal[ca] = vec![e];
                    j.decisions += 1;
                    dfs(j, &nal, remaining, supp);
                    j.decisions -= 1;
                    if j.cut || (!j.all && j.nsol > 0) { return; }
                }
                return;
            }
        }
        let h = remaining[pos];
        let rest: Vec<usize> = remaining.iter().cloned().filter(|&x| x != h).collect();
        let rest_min: i64 = rest.iter().map(|&x| j.c[x].abs()).sum();
        let flags = &flags_all[pos];
        let sv = j.c[h];
        let owned: Fibres;
        let mut cand_idx: Vec<u32> = vec![];
        let fb: &Fibres = if j.lazy.contains(&sv) {
            j.lazy_gen += 1;
            match fibres(j.cx, sv, j.cls, j.cx.k - supp - rest_min, j.fcap, Some(flags)) {
                Some(f) => { owned = if j.partial { dedup_by_values(f) } else { f }; j.lazy_max = j.lazy_max.max(owned.f.len()); cand_idx = (0..owned.f.len() as u32).collect(); &owned }
                None => { j.cut = true; j.why = format!("lazy fibre set for s={} too large or timeout", sv); return; }
            }
        } else {
            let ix = &j.fidx[&sv];
            for id in 0..j.nvid[a0] { if flags[a0][id] { cand_idx.extend_from_slice(&ix[a0][id]); } }
            cand_idx.sort();
            &j.fc[&sv]
        };
        for &fi in &cand_idx {
            let fi = fi as usize;
            let fsz: i64 = fb.f[fi].iter().map(|&x| (x as i64).abs()).sum();
            if supp + fsz + rest_min > j.cx.k { continue; }
            if (0..ncl).any(|a| !flags[a][fb.vid[fi][a] as usize]) { continue; }
            // U-translation symmetry only when this column is the very first decision
            if depth == 0 && j.decisions == 0 && !j.nosym && !j.partial && !canon_min(&fb.f[fi], j.cx) { continue; }
            let mut nal: Vec<Vec<u32>> = Vec::with_capacity(ncl);
            let mut ok = true;
            for a in 0..ncl {
                let id = fb.vid[fi][a];
                let na: Vec<u32> = alive[a].iter().cloned().filter(|&e| j.ent[a][e as usize][h] == id).collect();
                if na.is_empty() { ok = false; break; }
                nal.push(na);
            }
            if !ok { continue; }
            j.pick.push((h, fb.f[fi].clone())); j.decisions += 1;
            dfs(j, &nal, &rest, supp + fsz);
            j.pick.pop(); j.decisions -= 1;
            if j.cut || (!j.all && j.nsol > 0) { return; }
        }
    }
    let mut nsol = 0u64; let mut nodes = 0u64; let mut first_word = String::new(); let mut lazy_gen = 0u64; let mut lazy_max = 0usize;
    let entrefs: Vec<&Vec<Vec<u32>>> = avail.iter().map(|&i| &ent[i]).collect();
    let _ = nu;
    for c in &clist {
        let alive0: Vec<Vec<u32>> = avail.iter().map(|&i| (0..ent[i].len() as u32).collect()).collect();
        let mut jj = J { cx: &cx, c, fc: &fcache, fidx: &fidx, lazy: &lazy, cls: &clsref, fcap, lazy_gen: 0, lazy_max: 0,
            ent: entrefs.clone(), nvid: &nvid, pick: vec![], nodes: 0, nsol: 0, all, nosym, word: String::new(), partial, cut: false, why: String::new(), bad: 0, decisions: 0, class_branches: 0, hybrid };
        dfs(&mut jj, &alive0, &(0..nv).collect(), 0);
        nodes += jj.nodes; nsol += jj.nsol; lazy_gen += jj.lazy_gen; lazy_max = lazy_max.max(jj.lazy_max);
        if jj.bad > 0 { info.push(format!("ASSERT: {} join leaves failed the exact SDS check", jj.bad)); }
        if first_word.is_empty() && !jj.word.is_empty() { first_word = jj.word.clone(); }
        if jj.cut { info.push(format!("fibres {} nodes {} lazy {}/{}", fib_sizes.join(","), nodes, lazy_gen, lazy_max)); out("undecided", &jj.why, &info); return; }
        if nsol > 0 && !all { break; }
    }
    info.push(format!("fibres {} nodes {} lazy {}/{} sols {}", fib_sizes.join(","), nodes, lazy_gen, lazy_max, nsol));
    if nsol == 0 { out("none", if partial { "partial join empty" } else { "join empty" }, &info); }
    else if partial { out("undecided", "partial join not empty", &info); }
    else { info.push(format!("set {}", first_word)); out("exists", "set found, exact check passed", &info); }
}

// ---------------------------------------------------------------- 3b. join by columns, level by level (--levels)
// Images of D on (U/K) x V for a chain of subgroups K of U, one prime-index step at a time. At each step every
// column's image is split (each coefficient into p parts within [-|K'|, |K'|]); the classes that become defined
// at that step must take, column by column, the values of one surviving entry of their list. A DFS over the
// columns picks the children; a complete step recurses to the next. The last level is D itself (exact check).
// Only the sign symmetry (s > 0) is used here.
struct LStep { fi: usize, p: usize, pg: Grp, cg: Grp, kids: Vec<Vec<usize>>, kchild: i64, splits: HashMap<i8, Vec<Vec<i8>>>, newc: Vec<usize>, exmaps: Vec<Vec<usize>>, tr: Vec<Vec<usize>> }
fn build_steps(cx: &Ctx, cls: &[(&Class, &Cyc, &HashMap<Vec<i64>, u32>)]) -> Vec<LStep> {
    let ug = &cx.ug; let r = ug.dims.len(); let nu = ug.size as i64; let ncl = cls.len();
    let mut dcur = vec![1usize; r]; let mut checked = vec![false; ncl]; let mut out = vec![];
    let checkable = |dd: &Vec<usize>, c: &Class| -> bool { (0..r).all(|i| (ug.co[c.rep][i] * dd[i]) % ug.dims[i] == 0) };
    while dcur != ug.dims {
        let mut best: Option<(usize, usize, usize)> = None;
        for i in 0..r { if dcur[i] == ug.dims[i] { continue; }
            let p = primes_of((ug.dims[i] / dcur[i]) as i64)[0] as usize;
            let mut dd = dcur.clone(); dd[i] *= p;
            let cnt = cls.iter().enumerate().filter(|(ci, c)| !checked[*ci] && checkable(&dd, c.0)).count();
            if best.map_or(true, |b| cnt > b.2) { best = Some((i, p, cnt)); } }
        let (fi, p, _) = best.unwrap();
        let mut dn = dcur.clone(); dn[fi] *= p;
        let pg = Grp::new(dcur.clone()); let cg = Grp::new(dn.clone());
        let kchild = nu / cg.size as i64; let kpar = nu / pg.size as i64;
        let mut kids = vec![vec![0usize; p]; pg.size];
        for ci in 0..cg.size { let c = &cg.co[ci]; let mut pc = c.clone(); pc[fi] = c[fi] % dcur[fi]; let j = c[fi] / dcur[fi]; kids[pg.idx(&pc)][j] = ci; }
        let mut splits: HashMap<i8, Vec<Vec<i8>>> = HashMap::new();
        for a in -kpar..=kpar {
            let mut o = vec![]; let mut cur = vec![-kchild; p];
            loop { if cur.iter().sum::<i64>() == a { o.push(cur.iter().map(|&x| x as i8).collect()); }
                let mut j = 0; while j < p && cur[j] == kchild { cur[j] = -kchild; j += 1; } if j == p { break; } cur[j] += 1; }
            splits.insert(a as i8, o);
        }
        let newc: Vec<usize> = (0..ncl).filter(|&ci| !checked[ci] && checkable(&dn, cls[ci].0)).collect();
        let exmaps: Vec<Vec<usize>> = newc.iter().map(|&ci| { let c = cls[ci].0; (0..cg.size).map(|y| c.ex[ug.idx(&cg.co[y])]).collect() }).collect();
        for &ci in &newc { checked[ci] = true; }
        // translations of the child quotient by K_prev/K_new (they fix the parent image): z -> z + j*dcur[fi]*e_fi
        let tr: Vec<Vec<usize>> = (1..p).map(|j| (0..cg.size).map(|z| { let mut c = cg.co[z].clone(); c[fi] = (c[fi] + j * dcur[fi]) % dn[fi]; cg.idx(&c) }).collect()).collect();
        out.push(LStep { fi, p, pg, cg, kids, kchild, splits, newc, exmaps, tr });
        dcur = dn;
    }
    assert!(checked.iter().all(|&c| c));
    out
}
/// Children of one column image at a step: (child images, ids of the step's new classes), new-class values allowed.
fn lchildren(parent: &[i8], st: &LStep, cls: &[(&Class, &Cyc, &HashMap<Vec<i64>, u32>)], allowed: &[Vec<bool>], kmax: i64, cap: usize) -> Option<(Vec<Vec<i8>>, Vec<Vec<u32>>)> {
    let _ = (st.fi, st.p, st.kchild, st.pg.size);
    let mut imgs = vec![]; let mut ids = vec![];
    let mut child = vec![0i8; st.cg.size];
    fn gen(pos: usize, supp: i64, kmax: i64, parent: &[i8], st: &LStep, child: &mut Vec<i8>, f: &mut dyn FnMut(&Vec<i8>) -> bool) -> bool {
        if pos == parent.len() { return f(child); }
        for sp in &st.splits[&parent[pos]] {
            let sa: i64 = sp.iter().map(|&x| (x as i64).abs()).sum();
            if supp + sa > kmax { continue; }
            for (j, &x) in sp.iter().enumerate() { child[st.kids[pos][j]] = x; }
            if !gen(pos + 1, supp + sa, kmax, parent, st, child, f) { return false; } }
        true
    }
    let mut over = false;
    gen(0, 0, kmax, parent, st, &mut child, &mut |ch: &Vec<i8>| {
        let mut nid = Vec::with_capacity(st.newc.len());
        for (k2, &ci) in st.newc.iter().enumerate() {
            let (cy, map) = (cls[ci].1, cls[ci].2);
            let mut raw = vec![0i64; cy.u];
            for (y, &x) in ch.iter().enumerate() { if x != 0 { raw[st.exmaps[k2][y]] += x as i64; } }
            match map.get(&cy.reduce(&raw)) { Some(&id) => { if !allowed[k2][id as usize] { return true; } nid.push(id) } None => return true }
        }
        imgs.push(ch.clone()); ids.push(nid);
        if imgs.len() > cap { over = true; return false; }
        true
    });
    if over { None } else { Some((imgs, ids)) }
}
struct LJ<'a> { cx: &'a Ctx, steps: &'a [LStep], cls: &'a [(&'a Class, &'a Cyc, &'a HashMap<Vec<i64>, u32>)], ent: Vec<&'a Vec<Vec<u32>>>, nvid: &'a [usize],
    nodes: u64, nsol: u64, all: bool, partial: bool, word: String, bad: u64, cut: bool, why: String, cap: usize, maxc: usize, lsym: bool, symskip: u64 }
fn lstage(l: &mut LJ, si: usize, img: &Vec<Vec<i8>>, alive: &Vec<Vec<u32>>) {
    if l.cut || (!l.all && l.nsol > 0) { return; }
    let nv = img.len();
    if si == l.steps.len() {
        if l.partial { l.nsol += 1; return; }
        if exact_sds(l.cx, img) { l.nsol += 1; if l.word.is_empty() { l.word = to_word(l.cx, img); } } else { l.bad += 1; }
        return;
    }
    let st = &l.steps[si];
    let psupp: Vec<i64> = img.iter().map(|f| f.iter().map(|&x| (x as i64).abs()).sum()).collect();
    let ptot: i64 = psupp.iter().sum();
    // children per column, new classes restricted to the values of their alive entries at that column
    let mut cands: Vec<(Vec<Vec<i8>>, Vec<Vec<u32>>, Vec<i64>)> = Vec::with_capacity(nv);
    for h in 0..nv {
        let allowed: Vec<Vec<bool>> = st.newc.iter().map(|&a| { let mut fl = vec![false; l.nvid[a]]; for &e in &alive[a] { fl[l.ent[a][e as usize][h] as usize] = true; } fl }).collect();
        match lchildren(&img[h], st, l.cls, &allowed, l.cx.k - (ptot - psupp[h]), l.cap) {
            Some((ims, ids)) => { if ims.is_empty() { return; } l.maxc = l.maxc.max(ims.len()); let sp = ims.iter().map(|f| f.iter().map(|&x| (x as i64).abs()).sum()).collect(); cands.push((ims, ids, sp)); }
            None => { l.cut = true; l.why = format!("children of one column above {} at step {}", l.cap, si); return; }
        }
        if l.cx.timeout() { l.cut = true; l.why = "join timeout".into(); return; }
    }
    // DFS over the columns for this step
    fn cdfs(l: &mut LJ, si: usize, cands: &Vec<(Vec<Vec<i8>>, Vec<Vec<u32>>, Vec<i64>)>, psupp: &Vec<i64>, alive: &Vec<Vec<u32>>, chosen: &mut Vec<Option<usize>>, supp: i64) {
        if l.cut || (!l.all && l.nsol > 0) { return; }
        l.nodes += 1;
        if l.nodes & 0xff == 0 && l.cx.timeout() { l.cut = true; l.why = "join timeout".into(); return; }
        let st = &l.steps[si];
        let nv = chosen.len();
        let rem: Vec<usize> = (0..nv).filter(|&h| chosen[h].is_none()).collect();
        if rem.is_empty() {
            let next: Vec<Vec<i8>> = (0..nv).map(|h| cands[h].0[chosen[h].unwrap()].clone()).collect();
            // U-translation symmetry along the chain: the new image (all columns, in column order) must be the least
            // among its translates by K_prev/K_new; these fix every coarser image, so a solution can be moved to it
            if l.lsym {
                for t in &st.tr {
                    let mut ord = std::cmp::Ordering::Equal;
                    'cmp: for h in 0..nv { for z in 0..next[h].len() { let a = next[h][t[z]]; let b = next[h][z]; if a != b { ord = a.cmp(&b); break 'cmp; } } }
                    if ord == std::cmp::Ordering::Less { l.symskip += 1; return; }
                }
            }
            lstage(l, si + 1, &next, alive);
            return;
        }
        // flags per remaining column and new class; pick the column with the fewest passing candidates
        let mut best: Option<(usize, usize, Vec<usize>)> = None;
        for &h in &rem {
            let flags: Vec<Vec<bool>> = st.newc.iter().map(|&a| { let mut fl = vec![false; l.nvid[a]]; for &e in &alive[a] { fl[l.ent[a][e as usize][h] as usize] = true; } fl }).collect();
            let pass: Vec<usize> = (0..cands[h].0.len()).filter(|&i| cands[h].1[i].iter().enumerate().all(|(k2, &id)| flags[k2][id as usize])).collect();
            if pass.is_empty() { return; }
            if best.as_ref().map_or(true, |b| pass.len() < b.1) { best = Some((h, pass.len(), pass)); }
        }
        let (h, _, pass) = best.unwrap();
        let rest_min: i64 = rem.iter().filter(|&&x| x != h).map(|&x| psupp[x]).sum();
        for i in pass {
            let s2 = supp + cands[h].2[i];
            if s2 + rest_min > l.cx.k { continue; }
            let mut nal = alive.clone(); let mut ok = true;
            for (k2, &a) in st.newc.iter().enumerate() {
                let id = cands[h].1[i][k2];
                nal[a].retain(|&e| l.ent[a][e as usize][h] == id);
                if nal[a].is_empty() { ok = false; break; }
            }
            if !ok { continue; }
            chosen[h] = Some(i);
            cdfs(l, si, cands, psupp, &nal, chosen, s2);
            chosen[h] = None;
            if l.cut || (!l.all && l.nsol > 0) { return; }
        }
    }
    let mut chosen = vec![None; nv];
    cdfs(l, si, &cands, &psupp, alive, &mut chosen, 0);
}
fn join_levels(cx: &Ctx, clist: &[Vec<i64>], cls: &[(&Class, &Cyc, &HashMap<Vec<i64>, u32>)], ent: Vec<&Vec<Vec<u32>>>, nvid: &[usize], partial: bool, all: bool, cap: usize, lsym: bool) -> (String, String, String) {
    let steps = build_steps(cx, cls);
    let mut l = LJ { cx, steps: &steps, cls, ent, nvid, nodes: 0, nsol: 0, all, partial, word: String::new(), bad: 0, cut: false, why: String::new(), cap, maxc: 0, lsym, symskip: 0 };
    for c in clist {
        let img: Vec<Vec<i8>> = c.iter().map(|&x| vec![x as i8]).collect();
        let alive: Vec<Vec<u32>> = l.ent.iter().map(|e| (0..e.len() as u32).collect()).collect();
        lstage(&mut l, 0, &img, &alive);
        if l.cut || (!l.all && l.nsol > 0) { break; }
    }
    let stat = format!("levels {} nodes {} maxchildren {} symskip {} sols {}{}", steps.len(), l.nodes, l.maxc, l.symskip, l.nsol, if l.bad > 0 { format!(" ASSERT: {} leaves failed the exact check", l.bad) } else { String::new() });
    if l.cut { return ("undecided".into(), l.why.clone(), stat); }
    if l.nsol == 0 { return ("none".into(), if partial { "partial join empty (levels)".into() } else { "join empty (levels)".into() }, stat); }
    if partial { return ("undecided".into(), "partial join not empty (levels)".into(), stat); }
    ("exists".into(), "set found, exact check passed (levels)".into(), format!("{}; set {}", stat, l.word))
}
