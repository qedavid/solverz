//! H89 refuter: independent check of I25 kills; shares no code with x_modq_split.rs.
//! Classes = (cyclic quotient phi_t: H -> Z_m, irreducible factor g of Phi_m mod q, by Cantor-Zassenhaus);
//! class vanishes iff g | P_t(X) = sum_x Y(x) X^{phi_t(x)} mod q; inverse class: reciprocal of g. All 2^P branches.
//! lattice: branch lattice y0 + L, LLL (f64 GS, exact checked integer basis), Fincke-Pohst with slack, exact leaves.
//! box: DFS over coordinates, residues forced at pivots, norm/sum pruning only, exact leaves.
//! member: lines `d1,d2,.. q s y1,y2,..`: which classes vanish (C24 consistency of a known contraction).
//! Usage: indep89 lattice|box <tasks> <cap> | indep89 member <file>
use std::io::BufRead;

type Poly = Vec<u64>;
thread_local! {
    static ALL: std::cell::RefCell<bool> = std::cell::RefCell::new(false);
    static SET: std::cell::RefCell<Vec<Vec<i64>>> = std::cell::RefCell::new(vec![]);
}

fn mulm(a: u64, b: u64, q: u64) -> u64 { ((a as u128 * b as u128) % q as u128) as u64 }
fn powm(mut a: u64, mut e: u64, q: u64) -> u64 {
    let mut r = 1 % q;
    a %= q;
    while e > 0 { if e & 1 == 1 { r = mulm(r, a, q); } a = mulm(a, a, q); e >>= 1; }
    r
}
fn invm(a: u64, q: u64) -> u64 { assert!(a % q != 0); powm(a, q - 2, q) }
fn trim(mut p: Poly) -> Poly { while p.last() == Some(&0) { p.pop(); } p }
fn pmul(a: &Poly, b: &Poly, q: u64) -> Poly {
    if a.is_empty() || b.is_empty() { return vec![]; }
    let mut r = vec![0u64; a.len() + b.len() - 1];
    for (i, &x) in a.iter().enumerate() {
        if x == 0 { continue; }
        for (j, &y) in b.iter().enumerate() { r[i + j] = (r[i + j] + mulm(x, y, q)) % q; }
    }
    trim(r)
}
fn psub(a: &Poly, b: &Poly, q: u64) -> Poly {
    let n = a.len().max(b.len());
    trim((0..n).map(|i| (a.get(i).copied().unwrap_or(0) + q - b.get(i).copied().unwrap_or(0)) % q).collect())
}
fn pdivrem(a: &Poly, b: &Poly, q: u64) -> (Poly, Poly) {
    assert!(!b.is_empty());
    let db = b.len() - 1;
    if a.len() < b.len() { return (vec![], trim(a.clone())); }
    let mut r = a.clone();
    let il = invm(*b.last().unwrap(), q);
    let mut quo = vec![0u64; r.len() - db];
    for i in (0..quo.len()).rev() {
        let c = mulm(r[i + db], il, q);
        quo[i] = c;
        if c != 0 { for j in 0..=db { r[i + j] = (r[i + j] + q - mulm(c, b[j], q)) % q; } }
    }
    r.truncate(db);
    (trim(quo), trim(r))
}
fn pmonic(a: &Poly, q: u64) -> Poly { let il = invm(*a.last().unwrap(), q); a.iter().map(|&x| mulm(x, il, q)).collect() }
fn pgcd(a: &Poly, b: &Poly, q: u64) -> Poly {
    let (mut a, mut b) = (a.clone(), b.clone());
    while !b.is_empty() { let r = pdivrem(&a, &b, q).1; a = b; b = r; }
    if a.is_empty() { a } else { pmonic(&a, q) }
}
fn pmulmod(a: &Poly, b: &Poly, m: &Poly, q: u64) -> Poly { pdivrem(&pmul(a, b, q), m, q).1 }
fn ppowmod(a: &Poly, mut e: u64, m: &Poly, q: u64) -> Poly {
    let mut r: Poly = pdivrem(&vec![1], m, q).1;
    let mut b = pdivrem(a, m, q).1;
    while e > 0 { if e & 1 == 1 { r = pmulmod(&r, &b, m, q); } b = pmulmod(&b, &b, m, q); e >>= 1; }
    r
}
fn cyclo(m: usize, q: u64) -> Poly {
    let mut p: Poly = vec![0; m + 1];
    p[0] = q - 1;
    p[m] = 1;
    for d in 1..m {
        if m % d == 0 { let (quo, rem) = pdivrem(&p, &cyclo(d, q), q); assert!(rem.is_empty()); p = quo; }
    }
    p
}
fn xs(s: &mut u64) -> u64 { *s ^= *s << 13; *s ^= *s >> 7; *s ^= *s << 17; *s }
/// Equal-degree factorization (q odd): every irreducible factor of g has degree f.
fn edf(g: &Poly, f: usize, q: u64, rng: &mut u64) -> Vec<Poly> {
    let dg = g.len() - 1;
    if dg == f { return vec![g.clone()]; }
    loop {
        let a = trim((0..dg).map(|_| xs(rng) % q).collect());
        if a.len() < 2 { continue; }
        let mut c = a.clone();
        let mut nrm = a.clone();
        for _ in 1..f { c = ppowmod(&c, q, g, q); nrm = pmulmod(&nrm, &c, g, q); }
        let b = ppowmod(&nrm, (q - 1) / 2, g, q);
        let d = pgcd(&psub(&b, &vec![1], q), g, q);
        if d.len() > 1 && d.len() < g.len() {
            let (h, r) = pdivrem(g, &d, q);
            assert!(r.is_empty());
            let mut out = edf(&d, f, q, rng);
            out.extend(edf(&pmonic(&h, q), f, q, rng));
            return out;
        }
    }
}
fn gcdu(a: usize, b: usize) -> usize { if b == 0 { a } else { gcdu(b, a % b) } }

struct Class { rows: Vec<Vec<u64>> }
struct Classes { selfinv: Vec<Class>, pairs: Vec<(Class, Class)>, ncls: usize }

fn coords(shape: &[usize], mut x: usize) -> Vec<usize> {
    let mut c = vec![0; shape.len()];
    for i in (0..shape.len()).rev() { c[i] = x % shape[i]; x /= shape[i]; }
    c
}
fn index(shape: &[usize], c: &[usize]) -> usize { c.iter().zip(shape).fold(0, |a, (&x, &m)| a * m + x % m) }
fn classes(shape: &[usize], q: u64) -> Classes {
    let h: usize = shape.iter().product();
    let e = shape.iter().fold(1, |a, &m| a / gcdu(a, m) * m);
    assert!(gcdu(e, q as usize) == 1);
    let mut rng = 0x1234_5678_9abc_def1u64 ^ q;
    let cx: Vec<Vec<usize>> = (0..h).map(|x| coords(shape, x)).collect();
    let (mut selfinv, mut pairs, mut ncls) = (vec![], vec![], 0);
    for t in 1..h {
        let ct = &cx[t];
        let m = shape.iter().zip(ct).fold(1, |a, (&mi, &ti)| { let o = mi / gcdu(ti, mi); a / gcdu(a, o) * o });
        let canon = (1..m).filter(|&u| gcdu(u, m) == 1).map(|u| index(shape, &ct.iter().map(|&a| a * u).collect::<Vec<_>>())).min().unwrap();
        if canon != t { continue; }
        let phi: Vec<usize> = (0..h).map(|x| {
            let s: usize = (0..shape.len()).map(|i| ct[i] * cx[x][i] * (e / shape[i])).sum::<usize>() % e;
            assert!(s % (e / m) == 0);
            s / (e / m)
        }).collect();
        let mut f = 1;
        while powm(q, f as u64, m as u64) != 1 % m as u64 { f += 1; }
        let cy = cyclo(m, q);
        let gs = edf(&cy, f, q, &mut rng);
        let mut prod: Poly = vec![1];
        for g in &gs { prod = pmul(&prod, g, q); assert_eq!(g.len() - 1, f); }
        assert_eq!(prod, cy, "factors do not multiply to Phi_m");
        let mk = |g: &Poly| -> Class {
            let xpow: Vec<Poly> = (0..m).map(|j| { let mut p = vec![0u64; j + 1]; p[j] = 1; pdivrem(&p, g, q).1 }).collect();
            let rows = (0..f).map(|i| (0..h).map(|x| xpow[phi[x]].get(i).copied().unwrap_or(0)).collect()).collect();
            Class { rows }
        };
        let mut used = vec![false; gs.len()];
        for (a, g) in gs.iter().enumerate() {
            if used[a] { continue; }
            used[a] = true;
            ncls += 1;
            let rev: Poly = pmonic(&g.iter().rev().copied().collect(), q);
            let b = gs.iter().position(|x| *x == rev).expect("reciprocal not a factor");
            if b == a { selfinv.push(mk(g)); } else { used[b] = true; ncls += 1; pairs.push((mk(g), mk(&gs[b]))); }
        }
    }
    Classes { selfinv, pairs, ncls }
}

/// RREF of [A | rhs] over F_q; pivots = first nonzero column in `order`. None if inconsistent.
fn rref(mut rows: Vec<Vec<u64>>, order: &[usize], q: u64) -> Option<Vec<(usize, Vec<u64>)>> {
    let w = order.len();
    let mut r0 = 0;
    let mut piv = vec![];
    for &col in order {
        let Some(p) = (r0..rows.len()).find(|&r| rows[r][col] != 0) else { continue };
        rows.swap(r0, p);
        let il = invm(rows[r0][col], q);
        for x in rows[r0].iter_mut() { *x = mulm(*x, il, q); }
        for r in 0..rows.len() {
            if r != r0 && rows[r][col] != 0 {
                let f = rows[r][col];
                for c in 0..=w { rows[r][c] = (rows[r][c] + q - mulm(f, rows[r0][c], q)) % q; }
            }
        }
        piv.push(col);
        r0 += 1;
    }
    if rows[r0..].iter().any(|r| r[w] != 0) { return None; }
    Some(piv.into_iter().zip(rows.into_iter()).collect())
}
struct Task { id: String, k: i64, q: u64, c: i64, s: i64, sq: i64, target: i64, shape: Vec<usize>, rest: String }

fn parse_task(l: &str) -> Task {
    let f: Vec<&str> = l.split_whitespace().collect();
    Task { id: f[0].into(), k: f[2].parse().unwrap(), q: f[4].parse().unwrap(), c: f[5].parse().unwrap(), s: f[6].parse().unwrap(),
        sq: f[7].parse().unwrap(), target: f[8].parse().unwrap(), shape: f[10].split(',').map(|x| x.parse().unwrap()).collect(),
        rest: f[11..].join(" ") }
}

struct Exact { add: Vec<Vec<usize>>, c: i64, s: i64, sq: i64, target: i64, k: i64 }
impl Exact {
    fn new(shape: &[usize], t: &Task) -> Exact {
        let h: usize = shape.iter().product();
        let cx: Vec<Vec<usize>> = (0..h).map(|x| coords(shape, x)).collect();
        let add = (0..h).map(|x| (0..h).map(|g| index(shape, &cx[x].iter().zip(&cx[g]).map(|(a, b)| a + b).collect::<Vec<_>>())).collect()).collect();
        Exact { add, c: t.c, s: t.s, sq: t.sq, target: t.target, k: t.k }
    }
    /// C3 demands only: box, sum = s, sum of squares = n + lam c, autocorrelation lam c.
    fn ok(&self, y: &[i64]) -> bool {
        let h = y.len();
        y.iter().all(|v| v.abs() <= self.c) && y.iter().sum::<i64>() == self.s && y.iter().map(|v| v * v).sum::<i64>() == self.sq
            && (1..h).all(|g| (0..h).map(|x| y[x] * y[self.add[x][g]]).sum::<i64>() == self.target)
    }
    fn extra(&self, y: &[i64]) -> bool { let a: i64 = y.iter().map(|v| v.abs()).sum(); a <= self.k && (self.k - a) % 2 == 0 }
}

fn branch_rows(cl: &Classes, b: u64, h: usize, q: u64, s: i64) -> Vec<Vec<u64>> {
    let mut rows = vec![];
    let push = |rows: &mut Vec<Vec<u64>>, c: &Class| for r in &c.rows { let mut r = r.clone(); r.push(0); rows.push(r); };
    for c in &cl.selfinv { push(&mut rows, c); }
    for (p, (a, bb)) in cl.pairs.iter().enumerate() { push(&mut rows, if (b >> p) & 1 == 0 { a } else { bb }); }
    let mut one = vec![1u64; h];
    one.push(s.rem_euclid(q as i64) as u64);
    rows.push(one);
    rows
}

fn gso_row(k: usize, b: &[Vec<i64>], bs: &mut [Vec<f64>], bb: &mut [f64], mu: &mut [Vec<f64>]) {
    let v0: Vec<f64> = b[k].iter().map(|&x| x as f64).collect();
    let mut v = v0.clone();
    for j in 0..k { mu[k][j] = 0.0; }
    for _pass in 0..2 {
        for j in 0..k {
            let m: f64 = v.iter().zip(&bs[j]).map(|(a, c)| a * c).sum::<f64>() / bb[j];
            mu[k][j] += m;
            for (t, x) in v.iter_mut().enumerate() { *x -= m * bs[j][t]; }
        }
    }
    bb[k] = v.iter().map(|x| x * x).sum();
    bs[k] = v;
}
fn lll(b: &mut Vec<Vec<i64>>) {
    let n = b.len();
    let m = b[0].len();
    let (mut bs, mut bb, mut mu) = (vec![vec![0.0; m]; n], vec![0.0; n], vec![vec![0.0; n]; n]);
    gso_row(0, b, &mut bs, &mut bb, &mut mu);
    let mut k = 1;
    while k < n {
        gso_row(k, b, &mut bs, &mut bb, &mut mu);
        for j in (0..k).rev() {
            let r = mu[k][j].round();
            if r != 0.0 {
                assert!(r.abs() < 1e15);
                let ri = r as i64;
                for t in 0..m { b[k][t] = b[k][t].checked_sub(ri.checked_mul(b[j][t]).unwrap()).unwrap(); }
                for l in 0..j { mu[k][l] -= r * mu[j][l]; }
                mu[k][j] -= r;
            }
        }
        gso_row(k, b, &mut bs, &mut bb, &mut mu);
        if bb[k] < (0.99 - mu[k][k - 1] * mu[k][k - 1]) * bb[k - 1] {
            b.swap(k, k - 1);
            if k > 1 { k -= 1; } else { gso_row(0, b, &mut bs, &mut bb, &mut mu); }
        } else {
            k += 1;
        }
    }
}
struct En { all: bool, set: Vec<Vec<i64>>, b: Vec<Vec<i64>>, bb: Vec<f64>, mu: Vec<Vec<f64>>, ct: Vec<f64>, y0: Vec<i64>, x: Vec<i64>, r2: f64, nodes: u64, cap: u64, found: Option<Vec<i64>> }
impl En {
    fn go(&mut self, ex: &Exact, i: usize, dist: f64) -> bool {
        self.nodes += 1;
        if self.nodes > self.cap { return true; }
        let mut cen = self.ct[i];
        for j in i + 1..self.b.len() { cen -= self.x[j] as f64 * self.mu[j][i]; }
        let room = self.r2 - dist;
        if room < 0.0 { return false; }
        let w = (room / self.bb[i]).sqrt() * (1.0 + 1e-9) + 1e-7;
        let (lo, hi) = ((cen - w).ceil() as i64, (cen + w).floor() as i64);
        for xi in lo..=hi {
            let d2 = dist + (xi as f64 - cen).powi(2) * self.bb[i];
            if d2 > self.r2 { continue; }
            self.x[i] = xi;
            let stop = if i == 0 {
                let h = self.y0.len();
                let mut y = self.y0.clone();
                for (r, &xr) in self.x.iter().enumerate() {
                    if xr != 0 { for t in 0..h { y[t] = y[t].checked_add(xr.checked_mul(self.b[r][t]).unwrap()).unwrap(); } }
                }
                if ex.ok(&y) { if self.all { self.set.push(y); false } else { self.found = Some(y); true } } else { false }
            } else { self.go(ex, i - 1, d2) };
            if stop { self.x[i] = 0; return true; }
        }
        self.x[i] = 0;
        false
    }
}
/// (cut, nodes, found, max Gram backward error)
fn lattice_branch(ex: &Exact, sys: &[(usize, Vec<u64>)], h: usize, q: u64, cap: u64) -> (bool, u64, Option<Vec<i64>>, f64) {
    let ctr = |a: u64| -> i64 { if 2 * a > q { a as i64 - q as i64 } else { a as i64 } };
    let mut is_piv = vec![false; h];
    for (p, _) in sys { is_piv[*p] = true; }
    // RREF row of pivot p: Y_p + sum_{free j} A[p][j] Y_j = rhs_p
    let mut y0 = vec![0i64; h];
    for (p, row) in sys { y0[*p] = ctr(row[h]); }
    let mut basis: Vec<Vec<i64>> = vec![];
    for j in 0..h {
        let mut v = vec![0i64; h];
        if is_piv[j] { v[j] = q as i64; basis.push(v); continue; }
        v[j] = 1;
        for (p, row) in sys { v[*p] = ctr((q - row[j]) % q); }
        basis.push(v);
    }
    let w = ((ex.sq as f64).sqrt() as i64) + 2;
    let mut b: Vec<Vec<i64>> = basis.iter().map(|r| { let mut v = r.clone(); v.push(w * r.iter().sum::<i64>()); v }).collect();
    lll(&mut b);
    let n = b.len();
    let m = h + 1;
    let (mut bs, mut bb, mut mu) = (vec![vec![0.0; m]; n], vec![0.0; n], vec![vec![0.0; n]; n]);
    for i in 0..n { gso_row(i, &b, &mut bs, &mut bb, &mut mu); }
    for i in 0..n { mu[i][i] = 1.0; }
    let mut err: f64 = 0.0;
    for i in 0..n {
        for j in 0..=i {
            let g: i128 = (0..m).map(|t| b[i][t] as i128 * b[j][t] as i128).sum();
            let r: f64 = (0..=j).map(|l| mu[i][l] * mu[j][l] * bb[l]).sum();
            let gi: f64 = b[i].iter().map(|&x| (x as f64).powi(2)).sum::<f64>();
            let gj: f64 = b[j].iter().map(|&x| (x as f64).powi(2)).sum::<f64>();
            err = err.max((g as f64 - r).abs() / (gi * gj).sqrt());
        }
    }
    let mut t: Vec<f64> = y0.iter().map(|&a| -(a as f64)).collect();
    t.push((w * (ex.s - y0.iter().sum::<i64>())) as f64);
    let ct: Vec<f64> = (0..n).map(|i| t.iter().zip(&bs[i]).map(|(a, c)| a * c).sum::<f64>() / bb[i]).collect();
    let mut en = En { all: ALL.with(|a| *a.borrow()), set: vec![], b, bb, mu, ct, y0, x: vec![0; n], r2: ex.sq as f64 + 0.75, nodes: 0, cap, found: None };
    en.go(ex, n - 1, 0.0);
    SET.with(|v| *v.borrow_mut() = std::mem::take(&mut en.set));
    (en.found.is_none() && en.nodes > cap, en.nodes, en.found, err)
}
struct Bx { all: bool, set: Vec<Vec<i64>>, q: i64, h: usize, piv: Vec<Option<(i64, Vec<(usize, i64)>)>>, y: Vec<i64>, nodes: u64, cap: u64, found: Option<Vec<i64>> }
impl Bx {
    fn go(&mut self, ex: &Exact, i: usize, sum: i64, sq: i64) -> bool {
        self.nodes += 1;
        if self.nodes > self.cap { return true; }
        if i == self.h {
            if sum == ex.s && sq == ex.sq && ex.ok(&self.y) { if self.all { self.set.push(self.y.clone()); return false; } self.found = Some(self.y.clone()); return true; }
            return false;
        }
        let rem = (self.h - i) as i64;
        let (ls, lq) = (ex.s - sum, ex.sq - sq);
        if lq < 0 || ls * ls > rem * lq || ls.abs() > rem * ex.c { return false; }
        let c = ex.c;
        let (start, step) = match &self.piv[i] {
            None => (-c, 1),
            Some((rhs, deps)) => {
                let mut r = *rhs;
                for &(j, a) in deps { r -= a * self.y[j]; }
                let r = r.rem_euclid(self.q);
                (-c + (r + c).rem_euclid(self.q), self.q)
            }
        };
        let mut x = start;
        while x <= c {
            if x * x <= lq {
                self.y[i] = x;
                if self.go(ex, i + 1, sum + x, sq + x * x) { return true; }
            }
            x += step;
        }
        self.y[i] = 0;
        false
    }
}
fn box_branch(ex: &Exact, sys: &[(usize, Vec<u64>)], h: usize, q: u64, cap: u64) -> (bool, u64, Option<Vec<i64>>) {
    let mut piv = vec![None; h];
    for (p, row) in sys {
        let deps: Vec<(usize, i64)> = (0..h).filter(|&j| j != *p && row[j] != 0).map(|j| { assert!(j < *p); (j, row[j] as i64) }).collect();
        piv[*p] = Some((row[h] as i64, deps));
    }
    let mut bx = Bx { all: ALL.with(|a| *a.borrow()), set: vec![], q: q as i64, h, piv, y: vec![0; h], nodes: 0, cap, found: None };
    bx.go(ex, 0, 0, 0);
    SET.with(|v| *v.borrow_mut() = std::mem::take(&mut bx.set));
    (bx.found.is_none() && bx.nodes > cap, bx.nodes, bx.found)
}


/// Export per branch: system rows, y0, W and the LLL-reduced embedded basis (for exact_fp.py).
fn export(t: &Task, out: &mut String) {
    let h: usize = t.shape.iter().product();
    let q = t.q;
    let cl = classes(&t.shape, q);
    let np = cl.pairs.len();
    out.push_str(&format!("T {} {} {} {} {} {} {}
", t.id, q, t.c, t.s, t.sq, t.target, t.shape.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")));
    let ctr = |a: u64| -> i64 { if 2 * a > q { a as i64 - q as i64 } else { a as i64 } };
    for b in 0..(1u64 << np) {
        let Some(sys) = rref(branch_rows(&cl, b, h, q, t.s), &(0..h).collect::<Vec<_>>(), q) else { out.push_str(&format!("B {b} INCONS
")); continue };
        out.push_str(&format!("B {b}
"));
        for (p, row) in &sys { out.push_str(&format!("S {p} {}
", row.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" "))); }
        let mut is_piv = vec![false; h];
        for (p, _) in &sys { is_piv[*p] = true; }
        let mut y0 = vec![0i64; h];
        for (p, row) in &sys { y0[*p] = ctr(row[h]); }
        let mut basis: Vec<Vec<i64>> = vec![];
        for j in 0..h {
            let mut v = vec![0i64; h];
            if is_piv[j] { v[j] = q as i64; basis.push(v); continue; }
            v[j] = 1;
            for (p, row) in &sys { v[*p] = ctr((q - row[j]) % q); }
            basis.push(v);
        }
        let w = ((t.sq as f64).sqrt() as i64) + 2;
        let mut bm: Vec<Vec<i64>> = basis.iter().map(|r| { let mut v = r.clone(); v.push(w * r.iter().sum::<i64>()); v }).collect();
        lll(&mut bm);
        out.push_str(&format!("Y {}
W {w}
", y0.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ")));
        for r in &bm { out.push_str(&format!("L {}
", r.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" "))); }
    }
}

fn run(mode: &str, t: &Task, cap: u64) -> String {
    let h: usize = t.shape.iter().product();
    let tm = std::time::Instant::now();
    let cl = classes(&t.shape, t.q);
    let ex = Exact::new(&t.shape, t);
    let np = cl.pairs.len();
    let order: Vec<usize> = if mode == "box" { (0..h).rev().collect() } else { (0..h).collect() };
    let (mut nodes, mut incons, mut maxerr) = (0u64, 0u64, 0f64);
    let mut verdict = "NONE".to_string();
    for b in 0..(1u64 << np) {
        let Some(sys) = rref(branch_rows(&cl, b, h, t.q, t.s), &order, t.q) else { incons += 1; continue };
        let left = cap.saturating_sub(nodes);
        let (cut, used, found) = if mode == "box" { box_branch(&ex, &sys, h, t.q, left) } else {
            let (c, u, f, e) = lattice_branch(&ex, &sys, h, t.q, left); maxerr = maxerr.max(e); (c, u, f) };
        nodes += used.min(left);
        if let Some(y) = found { verdict = format!("FOUND b={b} extra={} {:?}", ex.extra(&y), y).replace(" ", ""); break; }
        if cut { verdict = "CUT".into(); break; }
    }
    format!("{} {:?} q={} classes={} P={np} si={} branches={} incons={incons} nodes={nodes} gserr={:.1e} {} {:.1}s | {}",
        t.id, t.shape, t.q, cl.ncls, cl.selfinv.len(), 1u64 << np, maxerr, verdict, tm.elapsed().as_secs_f64(), t.rest).replace(", ", ",")
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let f = std::fs::File::open(&a[2]).unwrap();
    let lines: Vec<String> = std::io::BufReader::new(f).lines().map(|l| l.unwrap()).filter(|l| !l.trim().is_empty()).collect();
    match a[1].as_str() {
        "lattice" | "box" => {
            let cap: u64 = a[3].parse::<f64>().unwrap() as u64;
            for l in &lines { println!("{}", run(&a[1], &parse_task(l), cap)); }
        }
        "member" => {
            for l in &lines {
                let f: Vec<&str> = l.split_whitespace().collect();
                let shape: Vec<usize> = f[0].split(",").map(|x| x.parse().unwrap()).collect();
                let q: u64 = f[1].parse().unwrap();
                let y: Vec<i64> = f[3].split(",").map(|x| x.parse().unwrap()).collect();
                let cl = classes(&shape, q);
                let van = |c: &Class| c.rows.iter().all(|r| r.iter().zip(&y).map(|(&a, &v)| mulm(a, v.rem_euclid(q as i64) as u64, q)).sum::<u64>() % q == 0);
                let si = cl.selfinv.iter().filter(|c| !van(c)).count();
                let both = cl.pairs.iter().filter(|(a, b)| !van(a) && !van(b)).count();
                let zero = cl.pairs.iter().filter(|(a, b)| van(a) && van(b)).count();
                println!("{} q={} s={} pairs={} selfinv={} si_nonvanishing={} pairs_neither={} pairs_both={} {} {}", f[0], q, f[2], cl.pairs.len(), cl.selfinv.len(), si, both, zero, if si == 0 && both == 0 { "OK" } else { "BAD" }, f[4..].join(" "));
            }
        }
        "ctrl" => {
            let cap: u64 = a[3].parse::<f64>().unwrap() as u64;
            for l in &lines {
                let (tl, ys) = l.split_once(" Y=").unwrap();
                let t = parse_task(tl);
                let mut y: Vec<i64> = ys.trim().split(",").map(|x| x.parse().unwrap()).collect();
                if y.iter().sum::<i64>() != t.s { for v in y.iter_mut() { *v = -*v; } }
                let h = y.len();
                let q = t.q;
                let cl = classes(&t.shape, q);
                let ex = Exact::new(&t.shape, &t);
                let van = |c: &Class| c.rows.iter().all(|r| r.iter().zip(&y).map(|(&a, &v)| mulm(a, v.rem_euclid(q as i64) as u64, q)).sum::<u64>() % q == 0);
                let mut b = 0u64;
                for (p, (ca, _)) in cl.pairs.iter().enumerate() { if !van(ca) { b |= 1 << p; } }
                let order: Vec<usize> = (0..h).collect();
                let head = format!("{} {:?} q={} P={} yok={}", t.id, t.shape, q, cl.pairs.len(), ex.ok(&y)).replace(", ", ",");
                match rref(branch_rows(&cl, b, h, q, t.s), &order, q) {
                    None => println!("{head} INCONSISTENT"),
                    Some(sys) => {
                        let (cut, nodes, found, err) = lattice_branch(&ex, &sys, h, q, cap);
                        let v = match found { Some(f) => format!("FOUND same={}", f == y), None => if cut { "CUT".into() } else { "NONE".into() } };
                        println!("{head} nodes={nodes} gserr={err:.1e} {v} | {}", t.rest);
                    }
                }
            }
        }
        "cmp" => {
            ALL.with(|a| *a.borrow_mut() = true);
            let cap: u64 = a[3].parse::<f64>().unwrap() as u64;
            for l in &lines {
                let t = parse_task(l.split(" Y=").next().unwrap());
                let h: usize = t.shape.iter().product();
                let cl = classes(&t.shape, t.q);
                let ex = Exact::new(&t.shape, &t);
                let np = cl.pairs.len();
                if np > 10 { println!("{} {:?} q={} P={np} SKIP", t.id, t.shape, t.q); continue; }
                let (mut nl, mut nb, mut bad, mut cut) = (0usize, 0usize, 0usize, false);
                for b in 0..(1u64 << np) {
                    let rows = branch_rows(&cl, b, h, t.q, t.s);
                    let (Some(s1), Some(s2)) = (rref(rows.clone(), &(0..h).collect::<Vec<_>>(), t.q), rref(rows, &(0..h).rev().collect::<Vec<_>>(), t.q)) else { continue };
                    let (c1, _, _, _) = lattice_branch(&ex, &s1, h, t.q, cap);
                    let mut v1 = SET.with(|v| std::mem::take(&mut *v.borrow_mut()));
                    let (c2, _, _) = box_branch(&ex, &s2, h, t.q, cap);
                    let mut v2 = SET.with(|v| std::mem::take(&mut *v.borrow_mut()));
                    if c1 || c2 { cut = true; break; }
                    v1.sort(); v2.sort();
                    nl += v1.len(); nb += v2.len();
                    if v1 != v2 { bad += 1; }
                }
                println!("{} {:?} q={} P={np} lattice={nl} box={nb} branches_differing={bad} {}", t.id, t.shape, t.q, if cut { "CUT" } else if bad == 0 { "SAME" } else { "DIFF" });
            }
        }
        "export" => {
            let mut out = String::new();
            for l in &lines { export(&parse_task(l), &mut out); }
            std::fs::write(&a[3], out).unwrap();
        }
        _ => panic!("mode"),
    }
}
