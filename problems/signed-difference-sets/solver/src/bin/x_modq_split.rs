//! Exploration (P17): C3's contraction search on a quotient H with C24's mod-q split as pruning.
//! For a prime q | n with q ∤ |H| and every nontrivial ψ: H → F̄_q^×, ψ(Y)ψ(Y^(−1)) = 0 (C3 implies it:
//! Y·Y^(−1) = n + λcH). So Y mod q vanishes on every self-inverse q-cyclotomic class and on one class
//! of each inverse pair (a branch), and Σ Y ≡ s. In a branch Y mod q lies in an affine subspace;
//! its echelon form, pivots as late as possible, fixes Y(x) mod q at each pivot coordinate x.
//! Branches up to the scalar units of H (x ↦ ux). Demands at the leaves: E8's (`noVector`'s).
//!
//! Usage:
//!   x_modq_split search <instances.csv> <tasks> <threads> <max_nodes> <out> [e8]
//!     tasks: lines `id d1,d2,… q` (H = ∏ ℤ_dᵢ, a quotient of the row's group by divisors).
//!     Line: id key H q f P branches d nodes FOUND <y> | NONE | CUT | SKIP <why> [| e8 …].
//!   x_modq_split objects <objects dir> : each known set, each q | n with q ∤ v, each quotient:
//!     the contraction meets the split and lies in its canonical branch's system.
//!   x_modq_split count <instances.csv> <tasks> <max_nodes> : every vector (plain) = the union of
//!     every branch's vectors (no unit reduction).

use signed_difference_sets::contraction::{quotients, search as e8_search, Demand};
use signed_difference_sets::instances::read;
use signed_difference_sets::Group;
use std::collections::HashSet;
use std::io::Write;
use std::sync::{Arc, Mutex};

// ---------- F_q, F_q[X], small bigint ----------

fn pw(mut a: u64, mut e: u64, q: u64) -> u64 {
    let mut r = 1 % q;
    a %= q;
    while e > 0 {
        if e & 1 == 1 {
            r = r * a % q;
        }
        a = a * a % q;
        e >>= 1;
    }
    r
}

fn inv(a: u64, q: u64) -> u64 {
    assert!(a % q != 0);
    pw(a, q - 2, q)
}

type Poly = Vec<u64>;

fn trim(p: &mut Poly) {
    while p.last() == Some(&0) {
        p.pop();
    }
}

fn pmul(a: &Poly, b: &Poly, q: u64) -> Poly {
    if a.is_empty() || b.is_empty() {
        return vec![];
    }
    let mut r = vec![0u64; a.len() + b.len() - 1];
    for (i, &x) in a.iter().enumerate() {
        if x == 0 {
            continue;
        }
        for (j, &y) in b.iter().enumerate() {
            r[i + j] = (r[i + j] + x * y) % q;
        }
    }
    trim(&mut r);
    r
}

/// a mod b, b nonzero (any leading coefficient).
fn pmod(a: &Poly, b: &Poly, q: u64) -> Poly {
    let mut r = a.clone();
    trim(&mut r);
    let db = b.len() - 1;
    let li = inv(*b.last().unwrap(), q);
    while r.len() > db {
        let f = r.last().unwrap() * li % q;
        let sh = r.len() - 1 - db;
        for i in 0..=db {
            r[sh + i] = (r[sh + i] + q - f * b[i] % q) % q;
        }
        trim(&mut r);
    }
    r
}

fn pgcd(a: &Poly, b: &Poly, q: u64) -> Poly {
    let (mut a, mut b) = (a.clone(), b.clone());
    trim(&mut a);
    trim(&mut b);
    while !b.is_empty() {
        let r = pmod(&a, &b, q);
        a = b;
        b = r;
    }
    a
}

fn ppow(a: &Poly, mut e: u64, g: &Poly, q: u64) -> Poly {
    let mut r: Poly = vec![1];
    let mut a = pmod(a, g, q);
    while e > 0 {
        if e & 1 == 1 {
            r = pmod(&pmul(&r, &a, q), g, q);
        }
        a = pmod(&pmul(&a, &a, q), g, q);
        e >>= 1;
    }
    r
}

/// a^N mod g, N given by its bits, most significant first.
fn ppow_bits(a: &Poly, bits: &[bool], g: &Poly, q: u64) -> Poly {
    let mut r: Poly = vec![1];
    let a = pmod(a, g, q);
    for &b in bits {
        r = pmod(&pmul(&r, &r, q), g, q);
        if b {
            r = pmod(&pmul(&r, &a, q), g, q);
        }
    }
    r
}

/// Ben-Or: monic g of degree f is irreducible iff gcd(g, X^(q^i) − X) = 1 for i ≤ f/2.
fn irreducible(g: &Poly, q: u64) -> bool {
    let f = g.len() - 1;
    let x: Poly = vec![0, 1];
    let mut h = x.clone();
    for _ in 0..f / 2 {
        h = ppow(&h, q, g, q);
        let mut t = h.clone();
        t.resize(t.len().max(2), 0);
        t[1] = (t[1] + q - 1) % q;
        trim(&mut t);
        if t.is_empty() || pgcd(g, &t, q).len() > 1 {
            return false;
        }
    }
    true
}

/// Bits (most significant first) of (q^f − 1)/e.
fn big_exponent(q: u64, f: usize, e: u64) -> Vec<bool> {
    let mut a: Vec<u64> = vec![1]; // base 2^32 limbs, little endian
    for _ in 0..f {
        let mut carry = 0u64;
        for l in a.iter_mut() {
            let t = *l * q + carry;
            *l = t & 0xffff_ffff;
            carry = t >> 32;
        }
        if carry > 0 {
            a.push(carry);
        }
    }
    // − 1
    let mut i = 0;
    loop {
        if a[i] > 0 {
            a[i] -= 1;
            break;
        }
        a[i] = 0xffff_ffff;
        i += 1;
    }
    // / e
    let mut rem = 0u64;
    for l in a.iter_mut().rev() {
        let t = (rem << 32) | *l;
        *l = t / e;
        rem = t % e;
    }
    assert_eq!(rem, 0, "e does not divide q^f − 1");
    let mut bits = Vec::new();
    for l in a.iter().rev() {
        for b in (0..32).rev() {
            bits.push((l >> b) & 1 == 1);
        }
    }
    while bits.first() == Some(&false) {
        bits.remove(0);
    }
    bits
}

fn prime_divisors(mut n: u64) -> Vec<u64> {
    let mut out = Vec::new();
    let mut p = 2;
    while p * p <= n {
        if n % p == 0 {
            out.push(p);
            while n % p == 0 {
                n /= p;
            }
        }
        p += 1;
    }
    if n > 1 {
        out.push(n);
    }
    out
}

fn gcd(a: usize, b: usize) -> usize {
    if b == 0 { a } else { gcd(b, a % b) }
}

/// F_{q^f} = F_q[X]/(g) with ω of order e: the powers ω^j, j < e, as length-f coefficient vectors.
fn roots_of_unity(q: u64, e: usize) -> (usize, Vec<Vec<u64>>) {
    let mut f = 1;
    let mut t = q % e as u64;
    while t != 1 % e as u64 {
        t = t * q % e as u64;
        f += 1;
    }
    let mut seed: u64 = 0x9e37_79b9_7f4a_7c15;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let g: Poly = loop {
        let mut g: Poly = (0..f).map(|_| next() % q).collect();
        g.push(1);
        if (f == 1 || g[0] != 0) && irreducible(&g, q) {
            break g;
        }
    };
    let bits = big_exponent(q, f, e as u64);
    let primes = prime_divisors(e as u64);
    let one: Poly = vec![1];
    let omega = (0..)
        .find_map(|_: u64| {
            let mut a: Poly = (0..f).map(|_| next() % q).collect();
            trim(&mut a);
            if a.is_empty() {
                return None;
            }
            let b = ppow_bits(&a, &bits, &g, q);
            if e == 1 {
                return Some(b);
            }
            let ok = primes.iter().all(|&p| ppow(&b, e as u64 / p, &g, q) != one);
            ok.then_some(b)
        })
        .unwrap();
    let mut pows = Vec::with_capacity(e);
    let mut cur: Poly = vec![1];
    for _ in 0..e {
        let mut v = cur.clone();
        v.resize(f, 0);
        pows.push(v);
        cur = pmod(&pmul(&cur, &omega, q), &g, q);
    }
    assert_eq!(cur, one, "ω^e ≠ 1");
    (f, pows)
}

// ---------- classes and branch systems ----------

struct Split {
    q: u64,
    f: usize,
    h: usize,
    /// Classes: element indices of the dual (same mixed radix as H), and the F_q rows of
    /// "ψ_t(Y) = 0 for t in the class" (|class| independent rows over the h coordinates).
    classes: Vec<Vec<usize>>,
    rows: Vec<Vec<Vec<u64>>>,
    trivial: usize,
    selfinv: Vec<usize>,
    pairs: Vec<(usize, usize)>,
    /// Per scalar-unit permutation: class → class.
    unit_maps: Vec<Vec<usize>>,
    /// ω^(t·x) exponents: expo(t, x).
    shape: Vec<usize>,
    e: usize,
    pows: Vec<Vec<u64>>,
}

fn coords(shape: &[usize], mut x: usize) -> Vec<usize> {
    let mut c = vec![0; shape.len()];
    for (i, &m) in shape.iter().enumerate().rev() {
        c[i] = x % m;
        x /= m;
    }
    c
}

fn index(shape: &[usize], c: &[usize]) -> usize {
    c.iter().zip(shape).fold(0, |acc, (&a, &m)| acc * m + a % m)
}

fn scale(shape: &[usize], x: usize, u: usize) -> usize {
    let c: Vec<usize> = coords(shape, x).iter().zip(shape).map(|(&a, &m)| a * (u % m) % m).collect();
    index(shape, &c)
}

/// Row-reduce `rows` (each length `w`), returning a basis of their span.
fn basis(mut rows: Vec<Vec<u64>>, w: usize, q: u64) -> Vec<Vec<u64>> {
    let mut out: Vec<Vec<u64>> = Vec::new();
    let mut r0 = 0;
    for col in 0..w {
        let Some(p) = (r0..rows.len()).find(|&r| rows[r][col] != 0) else { continue };
        rows.swap(r0, p);
        let li = inv(rows[r0][col], q);
        for x in rows[r0].iter_mut() {
            *x = *x * li % q;
        }
        for r in 0..rows.len() {
            if r != r0 && rows[r][col] != 0 {
                let fct = rows[r][col];
                for c in 0..w {
                    rows[r][c] = (rows[r][c] + q - fct * rows[r0][c] % q) % q;
                }
            }
        }
        r0 += 1;
    }
    for r in rows.into_iter().take(r0) {
        out.push(r);
    }
    out
}

impl Split {
    fn new(shape: &[usize], q: u64) -> Split {
        let h: usize = shape.iter().product();
        let e = shape.iter().fold(1, |a, &m| a / gcd(a, m) * m);
        assert!(gcd(e, q as usize) == 1, "q divides |H|");
        let (f, pows) = roots_of_unity(q, e);
        let mut cls_of = vec![usize::MAX; h];
        let mut classes = Vec::new();
        for t in 0..h {
            if cls_of[t] != usize::MAX {
                continue;
            }
            let mut orb = vec![];
            let mut y = t;
            while cls_of[y] == usize::MAX {
                cls_of[y] = classes.len();
                orb.push(y);
                y = scale(shape, y, q as usize % e);
            }
            classes.push(orb);
        }
        let mut sp = Split {
            q,
            f,
            h,
            classes: vec![],
            rows: vec![],
            trivial: cls_of[0],
            selfinv: vec![],
            pairs: vec![],
            unit_maps: vec![],
            shape: shape.to_vec(),
            e,
            pows,
        };
        // rows per class
        for orb in &classes {
            let t0 = orb[0];
            let raw: Vec<Vec<u64>> = (0..f)
                .map(|j| (0..h).map(|x| sp.pows[sp.expo(t0, x)][j]).collect())
                .collect();
            let b = basis(raw, h, q);
            assert_eq!(b.len(), orb.len(), "class rank ≠ class size");
            sp.rows.push(b);
        }
        let neg = |x: usize| scale(shape, x, e - 1);
        for (i, orb) in classes.iter().enumerate() {
            if i == sp.trivial {
                continue;
            }
            let j = cls_of[neg(orb[0])];
            if j == i {
                sp.selfinv.push(i);
            } else if i < j {
                sp.pairs.push((i, j));
            }
        }
        // distinct unit permutations on classes
        let mut seen: HashSet<Vec<usize>> = HashSet::new();
        for u in 1..e.max(2) {
            if gcd(u, e) != 1 {
                continue;
            }
            let m: Vec<usize> = classes.iter().map(|orb| cls_of[scale(shape, orb[0], u)]).collect();
            if seen.insert(m.clone()) {
                sp.unit_maps.push(m);
            }
        }
        sp.classes = classes;
        sp
    }

    fn expo(&self, t: usize, x: usize) -> usize {
        let (ct, cx) = (coords(&self.shape, t), coords(&self.shape, x));
        let mut s = 0;
        for i in 0..self.shape.len() {
            s += ct[i] * cx[i] * (self.e / self.shape[i]);
        }
        s % self.e
    }

    /// The vanishing classes of branch `b` (bit p: which class of pair p).
    fn vanishing(&self, b: u64) -> Vec<usize> {
        let mut z = self.selfinv.clone();
        for (p, &(i, j)) in self.pairs.iter().enumerate() {
            z.push(if (b >> p) & 1 == 0 { i } else { j });
        }
        z
    }

    /// Branch bitmask whose vanishing set is `z` mapped by unit permutation `m`.
    fn image(&self, b: u64, m: &[usize]) -> u64 {
        let mut out = 0u64;
        for (p, &(i, j)) in self.pairs.iter().enumerate() {
            let c = if (b >> p) & 1 == 0 { i } else { j };
            let ci = m[c];
            let p2 = self.pairs.iter().position(|&(a, bb)| a == ci || bb == ci).unwrap();
            if self.pairs[p2].1 == ci {
                out |= 1 << p2;
            }
        }
        out
    }

    fn canonical_branches(&self, all: bool) -> Vec<u64> {
        let np = self.pairs.len();
        // pair permutation per unit: (target pair, flip)
        let maps: Vec<Vec<(usize, bool)>> = self
            .unit_maps
            .iter()
            .map(|m| {
                self.pairs
                    .iter()
                    .map(|&(i, _)| {
                        let ci = m[i];
                        let p2 = self.pairs.iter().position(|&(a, bb)| a == ci || bb == ci).unwrap();
                        (p2, self.pairs[p2].1 == ci)
                    })
                    .collect()
            })
            .collect();
        (0..1u64 << np)
            .filter(|&b| {
                all || maps.iter().all(|mp| {
                    let mut o = 0u64;
                    for (p, &(p2, fl)) in mp.iter().enumerate() {
                        if (((b >> p) & 1 == 1) ^ fl) as u64 == 1 {
                            o |= 1 << p2;
                        }
                    }
                    o >= b
                })
            })
            .collect()
    }

    /// The affine system of branch `b`: rows (h coefficients + rhs) in reverse echelon form,
    /// each normalized at its pivot (its last nonzero column). None if inconsistent.
    fn system(&self, b: u64, s: i64) -> Option<Vec<(usize, Vec<u64>)>> {
        let q = self.q;
        let h = self.h;
        let mut rows: Vec<Vec<u64>> = Vec::new();
        for c in self.vanishing(b) {
            for r in &self.rows[c] {
                let mut r = r.clone();
                r.push(0);
                rows.push(r);
            }
        }
        let mut aff = vec![1u64; h];
        aff.push(s.rem_euclid(q as i64) as u64);
        rows.push(aff);
        let mut used = vec![false; rows.len()];
        let mut out = Vec::new();
        for col in (0..h).rev() {
            let Some(r) = (0..rows.len()).find(|&r| !used[r] && rows[r][col] != 0) else { continue };
            let li = inv(rows[r][col], q);
            for x in rows[r].iter_mut() {
                *x = *x * li % q;
            }
            for r2 in 0..rows.len() {
                if r2 != r && !used[r2] && rows[r2][col] != 0 {
                    let fct = rows[r2][col];
                    for c in 0..=h {
                        rows[r2][c] = (rows[r2][c] + q - fct * rows[r][c] % q) % q;
                    }
                }
            }
            used[r] = true;
            out.push((col, rows[r].clone()));
        }
        for r in 0..rows.len() {
            if !used[r] && rows[r][h] != 0 {
                return None;
            }
        }
        Some(out)
    }

    /// ψ_t(Y) = 0 in F_{q^f}?
    fn vanishes(&self, t: usize, y: &[i64]) -> bool {
        let q = self.q as i64;
        let mut acc = vec![0i64; self.f];
        for x in 0..self.h {
            let w = &self.pows[self.expo(t, x)];
            for j in 0..self.f {
                acc[j] = (acc[j] + y[x].rem_euclid(q) * w[j] as i64) % q;
            }
        }
        acc.iter().all(|&a| a == 0)
    }
}

// ---------- the search ----------

struct Dfs<'a> {
    h: &'a Group,
    k: i64,
    dem: &'a Demand,
    q: i64,
    piv: Vec<Option<usize>>,
    rhs: Vec<i64>,
    col_rows: Vec<Vec<(usize, i64)>>,
    acc: Vec<i64>,
    a: Vec<i64>,
    nodes: u64,
    max_nodes: u64,
    found: Vec<Vec<i64>>,
    all: bool,
}

impl<'a> Dfs<'a> {
    fn new(h: &'a Group, k: usize, dem: &'a Demand, q: u64, sys: &[(usize, Vec<u64>)], max_nodes: u64, all: bool) -> Self {
        let n = h.order;
        let mut piv = vec![None; n];
        let mut rhs = vec![0; sys.len()];
        let mut col_rows = vec![Vec::new(); n];
        for (r, (p, row)) in sys.iter().enumerate() {
            piv[*p] = Some(r);
            rhs[r] = row[n] as i64;
            for j in 0..*p {
                if row[j] != 0 {
                    col_rows[j].push((r, row[j] as i64));
                }
            }
        }
        Dfs {
            h,
            k: k as i64,
            dem,
            q: q as i64,
            piv,
            rhs,
            col_rows,
            acc: vec![0; sys.len()],
            a: vec![0; n],
            nodes: 0,
            max_nodes,
            found: Vec::new(),
            all,
        }
    }

    fn set(&mut self, i: usize, x: i64, sign: i64) {
        let xm = x.rem_euclid(self.q);
        for &(r, c) in &self.col_rows[i] {
            self.acc[r] = (self.acc[r] + sign * c * xm).rem_euclid(self.q);
        }
    }

    /// true: stop (found and not `all`, or node cap).
    fn go(&mut self, i: usize, sum: i64, sq: i64, abs: i64, top: i64) -> bool {
        self.nodes += 1;
        if self.nodes > self.max_nodes {
            return true;
        }
        let n = self.h.order;
        let (c, square, s) = (self.dem.c, self.dem.square, self.dem.sum);
        if abs > self.k {
            return false;
        }
        if i == n {
            if sum != s || sq != square || (self.k - abs) % 2 != 0 {
                return false;
            }
            let ok = (1..n).all(|g| {
                (0..n).map(|x| self.a[x] * self.a[self.h.add[x][g]]).sum::<i64>() == self.dem.target
            });
            if ok {
                self.found.push(self.a.clone());
                return !self.all;
            }
            return false;
        }
        let rem = (n - i) as i64;
        let left_sq = square - sq;
        let left_sum = s - sum;
        if left_sq < 0 || left_sum * left_sum > rem * left_sq || left_sum.abs() > rem * c {
            return false;
        }
        let lim = if i == 0 { c } else { top };
        let (start, step) = match self.piv[i] {
            None => (-lim, 1),
            Some(r) => {
                let res = (self.rhs[r] - self.acc[r]).rem_euclid(self.q);
                (-lim + (res + lim).rem_euclid(self.q), self.q)
            }
        };
        let mut x = start;
        while x <= lim {
            if x * x <= left_sq {
                self.a[i] = x;
                self.set(i, x, 1);
                let t = if i == 0 { x.abs() } else { top };
                let stop = self.go(i + 1, sum + x, sq + x * x, abs + x.abs(), t);
                self.set(i, x, -1);
                if stop {
                    self.a[i] = 0;
                    return true;
                }
            }
            x += step;
        }
        self.a[i] = 0;
        false
    }
}


// ---------- the lattice engine (MODQ_LATTICE=1) ----------
// In a branch, {Y ∈ ℤ^h : Y mod q meets the system} = y0 + L0, L0 of rank h, det q^r. Vectors with
// Σ Y = s and Σ Y² ≤ S are the points of y0 + L0 within √S of 0 with the sum forced by an embedding
// coordinate W·(Σ Y − s), W² > S: LLL (f64 Gram–Schmidt, exact integer basis), then Fincke–Pohst
// enumeration around −y0 (radius² S + 0.5); leaves are checked exactly (box, sums, autocorrelation).

/// y0 and a basis of L0 from the reverse echelon system.
fn affine_param(sys: &[(usize, Vec<u64>)], h: usize, q: u64) -> (Vec<i64>, Vec<Vec<i64>>) {
    let mut piv_row = vec![None; h];
    for (r, (p, _)) in sys.iter().enumerate() {
        piv_row[*p] = Some(r);
    }
    let free: Vec<usize> = (0..h).filter(|&x| piv_row[x].is_none()).collect();
    let mut fidx = vec![None; h];
    for (i, &x) in free.iter().enumerate() {
        fidx[x] = Some(i);
    }
    let d = free.len();
    // Y_x = cst[x] + Σ_f coef[x][f]·t_f (mod q)
    let mut cst = vec![0u64; h];
    let mut coef = vec![vec![0u64; d]; h];
    for x in 0..h {
        match piv_row[x] {
            None => coef[x][fidx[x].unwrap()] = 1,
            Some(r) => {
                let row = &sys[r].1;
                let mut c0 = row[h] % q;
                let mut cf = vec![0u64; d];
                for j in 0..x {
                    if row[j] == 0 {
                        continue;
                    }
                    c0 = (c0 + q - row[j] * cst[j] % q) % q;
                    for f in 0..d {
                        if coef[j][f] != 0 {
                            cf[f] = (cf[f] + q - row[j] * coef[j][f] % q) % q;
                        }
                    }
                }
                cst[x] = c0;
                coef[x] = cf;
            }
        }
    }
    let center = |a: u64| -> i64 { if 2 * a > q { a as i64 - q as i64 } else { a as i64 } };
    let y0: Vec<i64> = cst.iter().map(|&a| center(a)).collect();
    let mut basis = Vec::with_capacity(h);
    for f in 0..d {
        basis.push((0..h).map(|x| center(coef[x][f])).collect::<Vec<i64>>());
    }
    for x in 0..h {
        if piv_row[x].is_some() {
            let mut b = vec![0i64; h];
            b[x] = q as i64;
            basis.push(b);
        }
    }
    (y0, basis)
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

/// Gram–Schmidt row k from rows j < k.
fn gs_row(k: usize, b: &[Vec<i64>], bs: &mut [Vec<f64>], bb: &mut [f64], mu: &mut [Vec<f64>]) {
    let m = b[k].len();
    let bk: Vec<f64> = b[k].iter().map(|&x| x as f64).collect();
    let mut v = bk.clone();
    for j in 0..k {
        mu[k][j] = if bb[j] > 0.0 { dot(&bk, &bs[j]) / bb[j] } else { 0.0 };
        for t in 0..m {
            v[t] -= mu[k][j] * bs[j][t];
        }
    }
    bb[k] = dot(&v, &v);
    bs[k] = v;
}

/// LLL (δ = 0.99) on integer rows; Gram–Schmidt in f64, row k recomputed at each visit.
fn lll(b: &mut Vec<Vec<i64>>) {
    let n = b.len();
    let m = b[0].len();
    let mut bs: Vec<Vec<f64>> = vec![vec![0.0; m]; n];
    let mut bb = vec![0.0; n];
    let mut mu = vec![vec![0.0; n]; n];
    gs_row(0, b, &mut bs, &mut bb, &mut mu);
    let mut k = 1;
    let mut guard = 0u64;
    while k < n {
        guard += 1;
        if guard > 50_000_000 {
            break;
        }
        gs_row(k, b, &mut bs, &mut bb, &mut mu);
        for j in (0..k).rev() {
            let r = mu[k][j].round();
            if r != 0.0 {
                let ri = r as i64;
                for t in 0..m {
                    b[k][t] -= ri * b[j][t];
                }
                for l in 0..j {
                    mu[k][l] -= r * mu[j][l];
                }
                mu[k][j] -= r;
            }
        }
        gs_row(k, b, &mut bs, &mut bb, &mut mu);
        if bb[k] < (0.99 - mu[k][k - 1] * mu[k][k - 1]) * bb[k - 1] {
            b.swap(k, k - 1);
            if k > 1 {
                k -= 1;
            } else {
                gs_row(0, b, &mut bs, &mut bb, &mut mu);
            }
        } else {
            k += 1;
        }
    }
}

struct Enumer<'a> {
    hg: &'a Group,
    k: i64,
    dem: &'a Demand,
    h: usize,
    b: Vec<Vec<i64>>,
    bb: Vec<f64>,
    mu: Vec<Vec<f64>>,
    ct: Vec<f64>,
    y0: Vec<i64>,
    x: Vec<i64>,
    r2: f64,
    nodes: u64,
    max_nodes: u64,
    found: Vec<Vec<i64>>,
    all: bool,
}

impl Enumer<'_> {
    fn leaf(&mut self) -> bool {
        let h = self.h;
        let mut y = self.y0.clone();
        for (i, &xi) in self.x.iter().enumerate() {
            if xi != 0 {
                for t in 0..h {
                    y[t] += xi * self.b[i][t];
                }
            }
        }
        let c = self.dem.c;
        if y.iter().sum::<i64>() != self.dem.sum || y.iter().map(|v| v * v).sum::<i64>() != self.dem.square {
            return false;
        }
        if y.iter().any(|v| v.abs() > c) {
            return false;
        }
        let abs: i64 = y.iter().map(|v| v.abs()).sum();
        if abs > self.k || (self.k - abs) % 2 != 0 {
            return false;
        }
        let ok = (1..h).all(|g| (0..h).map(|x| y[x] * y[self.hg.add[x][g]]).sum::<i64>() == self.dem.target);
        if ok {
            self.found.push(y);
            return !self.all;
        }
        false
    }

    /// true: stop.
    fn go(&mut self, i: usize, dist: f64) -> bool {
        self.nodes += 1;
        if self.nodes > self.max_nodes {
            return true;
        }
        let n = self.b.len();
        let mut cen = self.ct[i];
        for j in i + 1..n {
            cen -= self.x[j] as f64 * self.mu[j][i];
        }
        let room = (self.r2 - dist) / self.bb[i];
        if room < 0.0 {
            return false;
        }
        let w = room.sqrt() + 1e-9;
        let lo = (cen - w).ceil() as i64;
        let hi = (cen + w).floor() as i64;
        for xi in lo..=hi {
            let dd = dist + (xi as f64 - cen).powi(2) * self.bb[i];
            if dd > self.r2 {
                continue;
            }
            self.x[i] = xi;
            let stop = if i == 0 { self.leaf() } else { self.go(i - 1, dd) };
            if stop {
                return true;
            }
        }
        self.x[i] = 0;
        false
    }
}

/// Every vector of the branch (or the first): (stopped by the cap, nodes, vectors).
fn lattice_branch(hg: &Group, k: usize, dem: &Demand, q: u64, sys: &[(usize, Vec<u64>)], max_nodes: u64, all: bool) -> (bool, u64, Vec<Vec<i64>>) {
    let h = hg.order;
    let (y0, basis) = affine_param(sys, h, q);
    let w = ((dem.square as f64).sqrt().floor() as i64) + 1;
    let mut b: Vec<Vec<i64>> = basis
        .iter()
        .map(|r| {
            let mut v = r.clone();
            v.push(w * r.iter().sum::<i64>());
            v
        })
        .collect();
    lll(&mut b);
    let n = b.len();
    let m = h + 1;
    let mut bs: Vec<Vec<f64>> = vec![vec![0.0; m]; n];
    let mut bb = vec![0.0; n];
    let mut mu = vec![vec![0.0; n]; n];
    for i in 0..n {
        gs_row(i, &b, &mut bs, &mut bb, &mut mu);
    }
    let mut target: Vec<f64> = y0.iter().map(|&a| -(a as f64)).collect();
    target.push((w * (dem.sum - y0.iter().sum::<i64>())) as f64);
    let ct: Vec<f64> = (0..n).map(|i| dot(&target, &bs[i]) / bb[i]).collect();
    let mut en = Enumer {
        hg,
        k: k as i64,
        dem,
        h,
        b,
        bb,
        mu,
        ct,
        y0,
        x: vec![0; n],
        r2: dem.square as f64 + 0.5,
        nodes: 0,
        max_nodes,
        found: Vec::new(),
        all,
    };
    let stop = en.go(n - 1, 0.0);
    (stop && en.nodes > max_nodes, en.nodes, en.found)
}

struct Outcome {
    line: String,
}

fn run_task(id: &str, key: &str, v: usize, k: usize, lam: i64, divs: &[usize], q: u64, max_nodes: u64, e8: bool) -> Outcome {
    let h = Group::new(divs);
    let head = format!("{id} {key} {} q={q}", format!("{divs:?}").replace(' ', ""));
    let Some(dem) = Demand::new(v, k, lam, h.order) else {
        return Outcome { line: format!("{head} SKIP nonsquare") };
    };
    let t = std::time::Instant::now();
    let sp = Split::new(divs, q);
    let np = sp.pairs.len();
    if np > 24 {
        return Outcome { line: format!("{head} f={} P={np} SKIP pairs", sp.f) };
    }
    let branches = sp.canonical_branches(std::env::var("MODQ_ALL").is_ok());
    let mut nodes = 0u64;
    let mut verdict = String::from("NONE");
    let mut dmin = usize::MAX;
    for &b in &branches {
        let Some(sys) = sp.system(b, dem.sum) else { continue };
        dmin = dmin.min(h.order - sys.len());
        let budget = max_nodes.saturating_sub(nodes);
        let (cut, used, found) = if std::env::var("MODQ_LATTICE").is_ok() {
            lattice_branch(&h, k, &dem, q, &sys, budget, false)
        } else {
            let mut dfs = Dfs::new(&h, k, &dem, q, &sys, budget, false);
            dfs.go(0, 0, 0, 0, 0);
            (dfs.nodes > budget, dfs.nodes, dfs.found)
        };
        nodes += used.min(budget);
        if let Some(y) = found.first() {
            verdict = format!("FOUND b={b} {y:?}").replace(' ', "");
            verdict = verdict.replacen("FOUNDb", "FOUND b", 1);
            break;
        }
        if cut {
            verdict = "CUT".into();
            break;
        }
    }
    let mut line = format!(
        "{head} f={} si={} P={np} br={} d={} nodes={nodes} {verdict} {:.1?}",
        sp.f,
        sp.selfinv.iter().map(|&c| sp.classes[c].len()).sum::<usize>(),
        branches.len(),
        if dmin == usize::MAX { 0 } else { dmin },
        t.elapsed()
    );
    if e8 {
        let t = std::time::Instant::now();
        let r = e8_search(&h, k, &dem, max_nodes);
        let ev = if r.cut { "CUT" } else if r.found.is_some() { "FOUND" } else { "NONE" };
        line += &format!(" | e8 nodes={} {ev} {:.1?}", r.nodes, t.elapsed());
    }
    Outcome { line }
}

fn tasks(path: &str) -> Vec<(String, Vec<usize>, u64)> {
    std::fs::read_to_string(path)
        .unwrap()
        .lines()
        .filter_map(|l| {
            let f: Vec<&str> = l.split_whitespace().collect();
            (f.len() >= 3).then(|| (f[0].to_string(), f[1].split(',').map(|x| x.parse().unwrap()).collect(), f[2].parse().unwrap()))
        })
        .collect()
}

fn cmd_search(a: &[String]) {
    let insts = Arc::new(read(&a[2]));
    let todo = tasks(&a[3]);
    let threads: usize = a[4].parse().unwrap();
    let max_nodes = a[5].parse::<f64>().unwrap() as u64;
    let out_path = a[6].clone();
    let e8 = a.get(7).map(|s| s == "e8").unwrap_or(false);
    let done: HashSet<String> = std::fs::read_to_string(&out_path)
        .unwrap_or_default()
        .lines()
        .filter_map(|l| {
            let f: Vec<&str> = l.split(' ').collect();
            (f.len() >= 4).then(|| format!("{} {} {}", f[0], f[2], f[3]))
        })
        .collect();
    let todo: Vec<_> = todo
        .into_iter()
        .filter(|(id, d, q)| !done.contains(&format!("{id} {} q={q}", format!("{d:?}").replace(' ', ""))))
        .collect();
    eprintln!("{} tasks to do", todo.len());
    let queue = Arc::new(Mutex::new(todo.into_iter().rev().collect::<Vec<_>>()));
    let out = Arc::new(Mutex::new(std::fs::OpenOptions::new().create(true).append(true).open(&out_path).unwrap()));
    let hs: Vec<_> = (0..threads)
        .map(|_| {
            let (queue, out, insts) = (queue.clone(), out.clone(), insts.clone());
            std::thread::spawn(move || loop {
                let Some((id, divs, q)) = queue.lock().unwrap().pop() else { break };
                let inst = insts.iter().find(|i| i.id == id).unwrap();
                let o = run_task(&id, &inst.key, inst.v, inst.k, inst.lam, &divs, q, max_nodes, e8);
                println!("{}", o.line);
                let mut f = out.lock().unwrap();
                writeln!(f, "{}", o.line).unwrap();
                f.flush().unwrap();
            })
        })
        .collect();
    for h in hs {
        h.join().unwrap();
    }
}

/// Every vector: plain (no rows) vs the union over all branches.
fn cmd_count(a: &[String]) {
    let insts = read(&a[2]);
    let max_nodes = a[4].parse::<f64>().unwrap() as u64;
    for (id, divs, q) in tasks(&a[3]) {
        let inst = insts.iter().find(|i| i.id == id).unwrap();
        let h = Group::new(&divs);
        let Some(dem) = Demand::new(inst.v, inst.k, inst.lam, h.order) else { continue };
        let mut plain = Dfs::new(&h, inst.k, &dem, q, &[], max_nodes, true);
        plain.go(0, 0, 0, 0, 0);
        if plain.nodes > max_nodes {
            println!("{id} {divs:?} q={q} plain CUT");
            continue;
        }
        let sp = Split::new(&divs, q);
        if sp.pairs.len() > 16 {
            println!("{id} {divs:?} q={q} P={} skip", sp.pairs.len());
            continue;
        }
        let mut union: HashSet<Vec<i64>> = HashSet::new();
        let mut canon_found = false;
        let canon: HashSet<u64> = sp.canonical_branches(false).into_iter().collect();
        let mut nodes = 0;
        let lat = std::env::var("MODQ_LATTICE").is_ok();
        for b in sp.canonical_branches(true) {
            let Some(sys) = sp.system(b, dem.sum) else { continue };
            let found = if lat {
                // every vector of the branch; keep its translates with |y_0| largest (the DFS's normal form)
                let (_, used, f) = lattice_branch(&h, inst.k, &dem, q, &sys, u64::MAX, true);
                nodes += used;
                let mut out = Vec::new();
                for y in f {
                    let mx = y.iter().map(|v| v.abs()).max().unwrap();
                    for m in 0..h.order {
                        if y[m].abs() == mx {
                            out.push((0..h.order).map(|x| y[h.add[x][m]]).collect::<Vec<i64>>());
                        }
                    }
                }
                out
            } else {
                let mut d = Dfs::new(&h, inst.k, &dem, q, &sys, max_nodes, true);
                d.go(0, 0, 0, 0, 0);
                nodes += d.nodes;
                d.found
            };
            if canon.contains(&b) && !found.is_empty() {
                canon_found = true;
            }
            union.extend(found.into_iter());
        }
        let ps: HashSet<Vec<i64>> = plain.found.into_iter().collect();
        // every plain vector must meet the split (C3 ⇒ C24) and so be in some branch
        let ok = ps == union && canon_found == !ps.is_empty();
        println!(
            "{id} {divs:?} q={q} plain={} ({} nodes) split-union={} ({} nodes, {} branches) canon_found={canon_found} {}",
            ps.len(),
            plain.nodes,
            union.len(),
            nodes,
            1u64 << sp.pairs.len(),
            if ok { "OK" } else { "MISMATCH" }
        );
    }
}

/// Known sets: contract to every quotient; for each q | n, q ∤ v, the contraction meets the
/// split and lies in the affine system of a branch, also after the unit map to a canonical one.
fn cmd_objects(a: &[String]) {
    let dir = &a[2];
    let mut files: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .filter(|p| p.extension().map(|x| x == "txt").unwrap_or(false))
        .collect();
    files.sort();
    let (mut checked, mut bad) = (0, 0);
    for path in files {
        let text = std::fs::read_to_string(&path).unwrap();
        let mut lines = text.lines();
        let head = lines.next().unwrap();
        let (g, p) = head.split_once(' ').unwrap();
        let shape: Vec<usize> = g.split('x').map(|t| t.trim_start_matches('C').parse().unwrap()).collect();
        let nums: Vec<i64> = p.trim_matches(|c| c == '(' || c == ')').split(',').map(|x| x.trim().parse().unwrap()).collect();
        let (v, k, lam) = (nums[0] as usize, nums[1] as usize, nums[2]);
        let n = k as i64 - lam;
        if n < 2 {
            continue;
        }
        let qs: Vec<u64> = prime_divisors(n as u64).into_iter().filter(|&q| v as u64 % q != 0).collect();
        if qs.is_empty() {
            continue;
        }
        let mut d = vec![0i64; v];
        for l in lines {
            let f: Vec<&str> = l.split_whitespace().collect();
            if f.is_empty() {
                continue;
            }
            let c: Vec<usize> = f[..f.len() - 1].iter().map(|x| x.parse().unwrap()).collect();
            d[index(&shape, &c)] = if f[f.len() - 1] == "+" { 1 } else { -1 };
        }
        let hmax: usize = a.get(3).map(|x| x.parse().unwrap()).unwrap_or(150);
        let before = checked;
        for quo in quotients(&shape) {
            if quo.divisors.iter().product::<usize>() > hmax {
                continue;
            }
            let hg = Group::new(&quo.divisors);
            let Some(dem) = Demand::new(v, k, lam, hg.order) else { continue };
            let mut y = vec![0i64; hg.order];
            for x in 0..v {
                let cx = coords(&shape, x);
                let ch: Vec<usize> = cx.iter().zip(&quo.divisors).map(|(&a, &m)| a % m).collect();
                y[index(&quo.divisors, &ch)] += d[x];
            }
            // normalize: Σ = +s, max |y| at 0
            if y.iter().sum::<i64>() != dem.sum {
                y.iter_mut().for_each(|t| *t = -*t);
            }
            assert_eq!(y.iter().sum::<i64>(), dem.sum, "{}: sum", path.display());
            let m = (0..hg.order).max_by_key(|&x| y[x].abs()).unwrap();
            let y: Vec<i64> = (0..hg.order).map(|x| y[hg.add[x][m]]).collect();
            for &q in &qs {
                let sp = Split::new(&quo.divisors, q);
                if sp.pairs.len() > 20 {
                    continue;
                }
                checked += 1;
                let mut ok = true;
                // C24: self-inverse classes vanish, one of each pair
                let van: Vec<bool> = sp.classes.iter().map(|c| sp.vanishes(c[0], &y)).collect();
                ok &= sp.selfinv.iter().all(|&c| van[c]);
                ok &= sp.pairs.iter().all(|&(i, j)| van[i] || van[j]);
                // its branch, mapped to a canonical one by a unit
                let b: u64 = sp.pairs.iter().enumerate().map(|(p, &(i, _))| if van[i] { 0 } else { 1 << p }).sum();
                let sys_ok = |b: u64, y: &[i64]| -> bool {
                    match sp.system(b, dem.sum) {
                        None => false,
                        Some(sys) => sys.iter().all(|(_, row)| {
                            let lhs = (0..hg.order).map(|x| row[x] as i64 * y[x].rem_euclid(q as i64)).sum::<i64>();
                            lhs.rem_euclid(q as i64) == row[hg.order] as i64
                        }),
                    }
                };
                ok &= sys_ok(b, &y);
                let canon: HashSet<u64> = sp.canonical_branches(false).into_iter().collect();
                // some unit maps b into a canonical branch, and maps y into its system
                let mut found_canon = false;
                for u in 1..sp.e.max(2) {
                    if gcd(u, sp.e) != 1 {
                        continue;
                    }
                    let m: Vec<usize> = sp
                        .classes
                        .iter()
                        .map(|c| {
                            let t = scale(&quo.divisors, c[0], u);
                            sp.classes.iter().position(|cc| cc.contains(&t)).unwrap()
                        })
                        .collect();
                    let b2 = sp.image(b, &m);
                    if canon.contains(&b2) {
                        // y_u(x) = y(ux): ψ_t(y_u) = ψ_{u⁻¹t}(y), so y_u vanishes on u·van(y), branch b2.
                        let yu: Vec<i64> = (0..hg.order).map(|x| y[scale(&quo.divisors, x, u)]).collect();
                        if sys_ok(b2, &yu) {
                            found_canon = true;
                            break;
                        }
                    }
                }
                ok &= found_canon;
                if !ok {
                    bad += 1;
                    println!("BAD {} {:?} q={q}", path.display(), quo.divisors);
                }
            }
        }
        println!("{} {head}: {} checks", path.display(), checked - before);
    }
    println!("objects: {checked} (set, quotient, q) checked, {bad} bad");
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a[1].as_str() {
        "search" => cmd_search(&a),
        "count" => cmd_count(&a),
        "objects" => cmd_objects(&a),
        _ => panic!("mode"),
    }
}
