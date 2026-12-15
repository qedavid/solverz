//! C15x exploration: I17's mod-q split, a second engine written apart from the prototype
//! (`scratch/n2/modq.py`). Cyclic G = Z_v with gcd(v, n) = 1: some translate of an SDS is fixed
//! by M = ∩_{p | n} ⟨p mod v⟩ with sign sum +s (C9, C1, C2), so it is a vector b ∈ {−1, 0, 1}^r
//! on the M-orbits O_0 = {0}, O_1, …. For an odd prime q | n, C24 and Frobenius: for every pair
//! {C, −C} of classes of nonzero characters under H = ⟨q⟩M, b meets the F_q-relations of C or of
//! −C (a self-inverse class: always). The relations of C (least element j): the F_q-coordinates of
//! Σ_c b_c Σ_{x ∈ O_c} w^{j x} = 0 in F_{q^d}, w of order v.
//! Mode `search`: per branch a DFS over the orbits in index order with each relation in echelon
//! form from the right (its last column forced mod q); counts box solutions (`box`), those with
//! (k + s)/2 plus and (k − s)/2 minus elements (`cnt`) and SDSs (checked by `is_sds`).
//! Mode `lat`: per branch, LLL on the dual q-ary lattice {c ∈ Z^r : c mod q ∈ rowspace}: a vector
//! with Σ|c_i| < q is an exact relation c·b = 0; reports their rank (r − 1 forces b ∈ Z·1).
//! Mode `cert`: the Lean data of `ModQSplit` (labels, pairs, every leaf's Y, X, P).
//! Usage: x_modq <rows file: id v k lam [q]> <search|lat|cert> <threads>

use signed_difference_sets::{Group, Sign, is_sds};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

const MODE_SEARCH: &str = "search";
const MODE_LAT: &str = "lat";
const MODE_CERT: &str = "cert";
const LLL_DELTA: f64 = 0.99;
/// Enumeration radius (fraction of q) and node cap when the LLL basis lacks exact relations.
const ENUM_RAD: f64 = 0.4;
const ENUM_CAP: u64 = 20_000_000;
const ENUM_RAD2: f64 = 0.6;
const ENUM_CAP2: u64 = 1_000_000_000;

fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { gcd(b, a % b) }
}

fn primes_of(mut n: u64) -> Vec<u64> {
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

fn pow_mod(mut a: u64, mut e: u64, m: u64) -> u64 {
    let mut r = 1 % m;
    a %= m;
    while e > 0 {
        if e & 1 == 1 {
            r = r * a % m;
        }
        a = a * a % m;
        e >>= 1;
    }
    r
}

/// The cyclic subgroup ⟨p mod v⟩ as a membership table.
fn subgroup(p: u64, v: u64) -> Vec<bool> {
    let mut mem = vec![false; v as usize];
    let mut x = 1 % v;
    loop {
        if mem[x as usize] {
            break;
        }
        mem[x as usize] = true;
        x = x * p % v;
    }
    mem
}

/// Splitmix64, deterministic.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        z ^ (z >> 31)
    }
}

/// F_q[X]/(F), F monic of degree d (coefficients constant first, F's leading 1 implicit).
struct Ext {
    q: u64,
    d: usize,
    f: Vec<u64>,
}

impl Ext {
    fn one(&self) -> Vec<u64> {
        let mut o = vec![0; self.d];
        o[0] = 1 % self.q;
        o
    }
    fn mul(&self, a: &[u64], b: &[u64]) -> Vec<u64> {
        let (q, d) = (self.q, self.d);
        let mut t = vec![0u64; 2 * d];
        for (i, &x) in a.iter().enumerate() {
            if x == 0 {
                continue;
            }
            for (j, &y) in b.iter().enumerate() {
                t[i + j] = (t[i + j] + x * y) % q;
            }
        }
        for i in (d..2 * d).rev() {
            let c = t[i];
            if c == 0 {
                continue;
            }
            t[i] = 0;
            for j in 0..d {
                t[i - d + j] = (t[i - d + j] + (q - c) * self.f[j]) % q;
            }
        }
        t.truncate(d);
        t
    }
    /// a^e, e given as little-endian u64 limbs.
    fn pow_big(&self, a: &[u64], e: &[u64]) -> Vec<u64> {
        let mut r = self.one();
        for &limb in e.iter().rev() {
            for bit in (0..64).rev() {
                r = self.mul(&r, &r);
                if (limb >> bit) & 1 == 1 {
                    r = self.mul(&r, a);
                }
            }
        }
        r
    }
    fn pow(&self, a: &[u64], e: u64) -> Vec<u64> {
        self.pow_big(a, &[e])
    }
}

/// Polynomials over F_q as coefficient vectors, constant first, trimmed.
fn ptrim(mut a: Vec<u64>) -> Vec<u64> {
    while a.last() == Some(&0) {
        a.pop();
    }
    a
}

fn pgcd(a: Vec<u64>, b: Vec<u64>, q: u64) -> Vec<u64> {
    let (mut a, mut b) = (ptrim(a), ptrim(b));
    while !b.is_empty() {
        let inv = pow_mod(*b.last().unwrap(), q - 2, q);
        while a.len() >= b.len() {
            let c = a.last().unwrap() * inv % q;
            let sh = a.len() - b.len();
            for (i, &y) in b.iter().enumerate() {
                a[sh + i] = (a[sh + i] + (q - c) * y) % q;
            }
            a = ptrim(a);
            if a.is_empty() {
                break;
            }
        }
        std::mem::swap(&mut a, &mut b);
    }
    a
}

/// Ben-Or: F (monic, degree d) is irreducible iff gcd(X^{q^i} − X, F) = 1 for 1 ≤ i ≤ d/2.
fn irreducible(ext: &Ext) -> bool {
    let (q, d) = (ext.q, ext.d);
    if d == 1 {
        return true;
    }
    let mut x = vec![0u64; d];
    x[1] = 1;
    let mut y = x.clone();
    let mut full = ext.f.clone();
    full.push(1);
    for _ in 1..=d / 2 {
        y = ext.pow(&y, q);
        let mut g = y.clone();
        g[1] = (g[1] + q - 1) % q;
        if pgcd(full.clone(), g, q).len() != 1 {
            return false;
        }
    }
    true
}

/// (q^d − 1) / v as little-endian limbs (v divides q^d − 1).
fn exponent_limbs(q: u64, d: usize, v: u64) -> Vec<u64> {
    let mut a: Vec<u64> = vec![1];
    for _ in 0..d {
        let mut carry: u128 = 0;
        for limb in a.iter_mut() {
            let t = (*limb as u128) * (q as u128) + carry;
            *limb = t as u64;
            carry = t >> 64;
        }
        if carry > 0 {
            a.push(carry as u64);
        }
    }
    // minus 1 (a ≥ q ≥ 3, no borrow beyond limb 0 unless limb 0 is 0)
    let mut i = 0;
    loop {
        if a[i] > 0 {
            a[i] -= 1;
            break;
        }
        a[i] = u64::MAX;
        i += 1;
    }
    let mut rem: u128 = 0;
    for limb in a.iter_mut().rev() {
        let t = (rem << 64) | (*limb as u128);
        *limb = (t / v as u128) as u64;
        rem = t % v as u128;
    }
    assert_eq!(rem, 0, "v does not divide q^d - 1");
    a
}

/// F_{q^d} and w ∈ F_{q^d} of order exactly v; returns the table w^e, e < v.
fn root_table(q: u64, v: u64, seed: u64) -> (Ext, Vec<Vec<u64>>) {
    let mut d = 1;
    while pow_mod(q, d as u64, v) != 1 % v {
        d += 1;
    }
    let mut rng = Rng(seed);
    let ext = loop {
        let mut f: Vec<u64> = (0..d).map(|_| rng.next() % q).collect();
        if f[0] == 0 {
            continue;
        }
        if d == 1 {
            f[0] = f[0].max(1);
        }
        let e = Ext { q, d, f };
        if irreducible(&e) {
            break e;
        }
    };
    let limbs = exponent_limbs(q, d, v);
    let vprimes = primes_of(v);
    let w = loop {
        let a: Vec<u64> = (0..d).map(|_| rng.next() % q).collect();
        if a.iter().all(|&x| x == 0) {
            continue;
        }
        let w = ext.pow_big(&a, &limbs);
        if vprimes.iter().all(|&p| ext.pow(&w, v / p) != ext.one()) {
            break w;
        }
    };
    assert_eq!(ext.pow(&w, v), ext.one());
    let mut tab = vec![ext.one()];
    for e in 1..v as usize {
        let nxt = ext.mul(&tab[e - 1], &w);
        tab.push(nxt);
    }
    (ext, tab)
}

/// Row reduction over F_q; `right` picks pivots from the last column down. Returns the nonzero
/// rows, each with its pivot column (entry 1 there, 0 there in every other row).
fn rref(mut rows: Vec<Vec<u64>>, q: u64, right: bool) -> Vec<(usize, Vec<u64>)> {
    let ncol = rows.first().map_or(0, |r| r.len());
    let mut out: Vec<(usize, Vec<u64>)> = Vec::new();
    let cols: Vec<usize> = if right { (0..ncol).rev().collect() } else { (0..ncol).collect() };
    for &c in &cols {
        let Some(p) = rows.iter().position(|r| r[c] % q != 0) else { continue };
        let mut row = rows.swap_remove(p);
        let inv = pow_mod(row[c], q - 2, q);
        for x in row.iter_mut() {
            *x = *x * inv % q;
        }
        for r in rows.iter_mut().chain(out.iter_mut().map(|(_, r)| r)) {
            let f = r[c] % q;
            if f != 0 {
                for (x, &y) in r.iter_mut().zip(&row) {
                    *x = (*x + (q - f) * y) % q;
                }
            }
        }
        out.push((c, row));
    }
    out
}

struct Row {
    id: String,
    v: u64,
    k: u64,
    lam: i64,
    q: Option<u64>,
}

struct Case {
    v: usize,
    k: usize,
    lam: i64,
    s: i64,
    q: u64,
    orbits: Vec<Vec<usize>>,
    /// Relations of each class (by class index), F_q rows over the orbits.
    rel: Vec<Vec<Vec<u64>>>,
    /// Class pairs (class index of j, of −j); self-inverse classes in `selfc`.
    pairs: Vec<(usize, usize)>,
    selfc: Vec<usize>,
    m_order: usize,
    d: usize,
    /// F_{q^d}, w^e for e < v, each class's least element j, M's generator.
    ext: Ext,
    tab: Vec<Vec<u64>>,
    reps_j: Vec<u64>,
    t: u64,
}

fn prepare(row: &Row) -> Result<Case, String> {
    let (v, k, lam) = (row.v, row.k, row.lam);
    let n = k as i64 - lam;
    if n < 2 || gcd(v, n as u64) != 1 {
        return Err("gcd(v,n) != 1".into());
    }
    let sq = k as i64 + lam * (v as i64 - 1);
    let s = (sq as f64).sqrt().round() as i64;
    if s * s != sq {
        return Err("no square".into());
    }
    let ps = primes_of(n as u64);
    let mut mem = vec![true; v as usize];
    for &p in &ps {
        let sg = subgroup(p, v);
        for t in 0..v as usize {
            mem[t] &= sg[t];
        }
    }
    let mlist: Vec<u64> = (0..v).filter(|&t| mem[t as usize]).collect();
    let mut orbit_of = vec![usize::MAX; v as usize];
    let mut orbits: Vec<Vec<usize>> = Vec::new();
    for x in 0..v {
        if orbit_of[x as usize] != usize::MAX {
            continue;
        }
        let mut o: Vec<usize> = mlist.iter().map(|&t| (t * x % v) as usize).collect();
        o.sort_unstable();
        o.dedup();
        for &y in &o {
            orbit_of[y] = orbits.len();
        }
        orbits.push(o);
    }
    // q: the given one, else the odd prime of n with the fewest pairs (ties: larger q).
    let cand: Vec<u64> = ps.iter().copied().filter(|&p| p != 2).collect();
    let q = match row.q {
        Some(q) => q,
        None => *cand.iter().max().ok_or("no odd prime")?,
    };
    if n as u64 % q != 0 || q == 2 {
        return Err("bad q".into());
    }
    // classes of nonzero j under H = <q>M
    let mut hmem = vec![false; v as usize];
    let mut frontier: Vec<u64> = vec![1 % v];
    hmem[(1 % v) as usize] = true;
    while let Some(y) = frontier.pop() {
        for &g in mlist.iter().chain(std::iter::once(&q)) {
            let z = y * g % v;
            if !hmem[z as usize] {
                hmem[z as usize] = true;
                frontier.push(z);
            }
        }
    }
    let hlist: Vec<u64> = (0..v).filter(|&t| hmem[t as usize]).collect();
    let mut class_of = vec![usize::MAX; v as usize];
    let mut reps: Vec<u64> = Vec::new();
    for j in 1..v {
        if class_of[j as usize] != usize::MAX {
            continue;
        }
        for &h in &hlist {
            class_of[(h * j % v) as usize] = reps.len();
        }
        reps.push(j);
    }
    let (ext, tab) = root_table(q, v, 0x5eed ^ v ^ (q << 20));
    let d = ext.d;
    let r = orbits.len();
    let mut rel = Vec::new();
    for &j in &reps {
        let mut rows = vec![vec![0u64; r]; d];
        for (c, o) in orbits.iter().enumerate() {
            for &x in o {
                let e = (j as usize * x) % v as usize;
                for t in 0..d {
                    rows[t][c] = (rows[t][c] + tab[e][t]) % q;
                }
            }
        }
        rel.push(rref(rows, q, false).into_iter().map(|(_, r)| r).collect::<Vec<_>>());
    }
    let mut pairs = Vec::new();
    let mut selfc = Vec::new();
    for (ci, &j) in reps.iter().enumerate() {
        let cj = class_of[((v - j) % v) as usize];
        if cj == ci {
            selfc.push(ci);
        } else if ci < cj {
            pairs.push((ci, cj));
        }
    }
    Ok(Case {
        v: v as usize,
        k: k as usize,
        lam,
        s,
        q,
        orbits,
        rel,
        pairs,
        selfc,
        m_order: mlist.len(),
        d,
        ext,
        tab,
        reps_j: reps,
        t: {
            // a generator of the cyclic M
            let mut g = 1 % v;
            for &c in &mlist {
                let mut o = 1;
                let mut y = c;
                while y != 1 % v {
                    y = y * c % v;
                    o += 1;
                }
                if o == mlist.len() {
                    g = c;
                    break;
                }
            }
            g
        },
    })
}

impl Case {
    fn branch_rows(&self, choice: usize) -> Vec<Vec<u64>> {
        let mut rows: Vec<Vec<u64>> = Vec::new();
        for &c in &self.selfc {
            rows.extend(self.rel[c].iter().cloned());
        }
        for (i, &(a, b)) in self.pairs.iter().enumerate() {
            let c = if (choice >> i) & 1 == 0 { a } else { b };
            rows.extend(self.rel[c].iter().cloned());
        }
        rows
    }
}

#[derive(Default, Clone, Copy)]
struct Tally {
    nodes: u64,
    boxes: u64,
    cnt: u64,
    sds: u64,
    rank_min: usize,
    rank_max: usize,
}

struct Dfs<'a> {
    case: &'a Case,
    group: &'a Group,
    /// Per column: relations whose pivot (last column) it is, and those it feeds.
    pivot_of: Vec<Option<usize>>,
    rows: Vec<(usize, Vec<u64>)>,
    partial: Vec<u64>,
    b: Vec<i64>,
    plus: usize,
    minus: usize,
    tally: Tally,
    found: Option<Vec<Sign>>,
}

impl Dfs<'_> {
    fn val(&self, x: i64) -> u64 {
        let q = self.case.q as i64;
        (((x % q) + q) % q) as u64
    }
    fn go(&mut self, c: usize) {
        self.tally.nodes += 1;
        let r = self.case.orbits.len();
        if c == r {
            self.tally.boxes += 1;
            let (tp, tm) = (
                ((self.case.k as i64 + self.case.s) / 2) as usize,
                ((self.case.k as i64 - self.case.s) / 2) as usize,
            );
            if self.plus == tp && self.minus == tm {
                self.tally.cnt += 1;
                let mut d: Vec<Sign> = vec![0; self.case.v];
                for (ci, o) in self.case.orbits.iter().enumerate() {
                    for &x in o {
                        d[x] = self.b[ci] as Sign;
                    }
                }
                if is_sds(self.group, self.case.k, self.case.lam, &d) {
                    self.tally.sds += 1;
                    if self.found.is_none() {
                        self.found = Some(d);
                    }
                }
            }
            return;
        }
        let q = self.case.q;
        let vals: Vec<i64> = match self.pivot_of[c] {
            Some(i) => {
                // row i: partial + 1·b_c ≡ 0
                let need = (q - self.partial[i] % q) % q;
                match need {
                    0 => vec![0],
                    1 => vec![1],
                    x if x == q - 1 => vec![-1],
                    _ => vec![],
                }
            }
            None => vec![1, -1, 0],
        };
        let sz = self.case.orbits[c].len();
        for bv in vals {
            let ev = self.val(bv);
            let saved: Vec<u64> = self.partial.clone();
            for (i, (_, row)) in self.rows.iter().enumerate() {
                if row[c] != 0 {
                    self.partial[i] = (self.partial[i] + row[c] * ev) % q;
                }
            }
            self.b[c] = bv;
            if bv == 1 {
                self.plus += sz;
            } else if bv == -1 {
                self.minus += sz;
            }
            self.go(c + 1);
            if bv == 1 {
                self.plus -= sz;
            } else if bv == -1 {
                self.minus -= sz;
            }
            self.partial = saved;
        }
    }
}

fn search(case: &Case, threads: usize) -> (Tally, Option<Vec<Sign>>) {
    let group = Group::new(&[case.v]);
    let nb = 1usize << case.pairs.len();
    let next = AtomicUsize::new(0);
    let total = Mutex::new((Tally { rank_min: usize::MAX, ..Default::default() }, None));
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| loop {
                let choice = next.fetch_add(1, Ordering::Relaxed);
                if choice >= nb {
                    break;
                }
                let rows = rref(case.branch_rows(choice), case.q, true);
                let r = case.orbits.len();
                let mut pivot_of = vec![None; r];
                for (i, (p, _)) in rows.iter().enumerate() {
                    pivot_of[*p] = Some(i);
                }
                let rank = rows.len();
                let mut dfs = Dfs {
                    case,
                    group: &group,
                    pivot_of,
                    partial: vec![0; rows.len()],
                    rows,
                    b: vec![0; r],
                    plus: 0,
                    minus: 0,
                    tally: Tally::default(),
                    found: None,
                };
                dfs.go(0);
                let mut t = total.lock().unwrap();
                t.0.nodes += dfs.tally.nodes;
                t.0.boxes += dfs.tally.boxes;
                t.0.cnt += dfs.tally.cnt;
                t.0.sds += dfs.tally.sds;
                t.0.rank_min = t.0.rank_min.min(rank);
                t.0.rank_max = t.0.rank_max.max(rank);
                if t.1.is_none() {
                    t.1 = dfs.found;
                }
            });
        }
    });
    total.into_inner().unwrap()
}

/// LLL with exact integer basis and floating Gram–Schmidt (dimensions here ≤ 30).
fn lll(b: &mut Vec<Vec<i64>>) {
    let n = b.len();
    let dot = |x: &[i64], y: &[i64]| -> f64 { x.iter().zip(y).map(|(a, b)| (*a as f64) * (*b as f64)).sum() };
    let gs = |b: &Vec<Vec<i64>>| -> (Vec<Vec<f64>>, Vec<f64>) {
        let n = b.len();
        let m = b[0].len();
        let mut bs: Vec<Vec<f64>> = vec![vec![0.0; m]; n];
        let mut mu = vec![vec![0.0; n]; n];
        let mut nb = vec![0.0; n];
        for i in 0..n {
            let mut v: Vec<f64> = b[i].iter().map(|&x| x as f64).collect();
            for j in 0..i {
                mu[i][j] = if nb[j] > 0.0 {
                    b[i].iter().zip(&bs[j]).map(|(a, c)| (*a as f64) * c).sum::<f64>() / nb[j]
                } else {
                    0.0
                };
                for t in 0..m {
                    v[t] -= mu[i][j] * bs[j][t];
                }
            }
            nb[i] = v.iter().map(|x| x * x).sum();
            bs[i] = v;
        }
        (mu, nb)
    };
    let _ = dot;
    let mut k = 1;
    let (mut mu, mut nb) = gs(b);
    let mut iters = 0u64;
    while k < n {
        iters += 1;
        if iters > 2_000_000 {
            break;
        }
        for j in (0..k).rev() {
            let r = mu[k][j].round();
            if r != 0.0 {
                let ri = r as i64;
                let bj = b[j].clone();
                for (x, y) in b[k].iter_mut().zip(&bj) {
                    *x -= ri * y;
                }
                for t in 0..=j {
                    let mjt = if t == j { 1.0 } else { mu[j][t] };
                    mu[k][t] -= r * mjt;
                }
            }
        }
        if nb[k] >= (LLL_DELTA - mu[k][k - 1] * mu[k][k - 1]) * nb[k - 1] {
            k += 1;
        } else {
            b.swap(k, k - 1);
            let g = gs(b);
            mu = g.0;
            nb = g.1;
            k = (k - 1).max(1);
        }
    }
}

/// Rank over F_P, P = 2^61 − 1, of integer rows.
fn rank_big(rows: &[Vec<i64>]) -> usize {
    const P: u128 = (1u128 << 61) - 1;
    let to = |x: i64| -> u128 { ((x as i128).rem_euclid(P as i128)) as u128 };
    let mut a: Vec<Vec<u128>> = rows.iter().map(|r| r.iter().map(|&x| to(x)).collect()).collect();
    let mut rank = 0;
    let ncol = a.first().map_or(0, |r| r.len());
    let powm = |mut x: u128, mut e: u128| -> u128 {
        let mut r = 1u128;
        while e > 0 {
            if e & 1 == 1 {
                r = r * x % P;
            }
            x = x * x % P;
            e >>= 1;
        }
        r
    };
    for c in 0..ncol {
        let Some(p) = (rank..a.len()).find(|&i| a[i][c] != 0) else { continue };
        a.swap(rank, p);
        let inv = powm(a[rank][c], P - 2);
        let piv = a[rank].clone();
        for i in 0..a.len() {
            if i != rank && a[i][c] != 0 {
                let f = a[i][c] * inv % P;
                for t in 0..ncol {
                    a[i][t] = (a[i][t] + P - f * piv[t] % P) % P;
                }
            }
        }
        rank += 1;
    }
    rank
}

#[derive(Default, Clone)]
struct LatTally {
    branches: usize,
    full: usize,
    exact_rank_hist: std::collections::BTreeMap<usize, usize>,
    worst_l1: Vec<i64>,
}

fn lattice(case: &Case, threads: usize) -> LatTally {
    let nb = 1usize << case.pairs.len();
    let next = AtomicUsize::new(0);
    let total = Mutex::new(LatTally::default());
    let q = case.q as i64;
    let r = case.orbits.len();
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| loop {
                let choice = next.fetch_add(1, Ordering::Relaxed);
                if choice >= nb {
                    break;
                }
                let rows = rref(case.branch_rows(choice), case.q, false);
                let mut piv = vec![false; r];
                let mut basis: Vec<Vec<i64>> = Vec::new();
                for (p, row) in &rows {
                    piv[*p] = true;
                    basis.push(row.iter().map(|&x| { let x = x as i64; if x > q / 2 { x - q } else { x } }).collect());
                }
                for c in 0..r {
                    if !piv[c] {
                        let mut e = vec![0i64; r];
                        e[c] = q;
                        basis.push(e);
                    }
                }
                lll(&mut basis);
                let mut l1: Vec<(i64, usize)> =
                    basis.iter().enumerate().map(|(i, v)| (v.iter().map(|x| x.abs()).sum(), i)).collect();
                l1.sort_unstable();
                let exact: Vec<Vec<i64>> =
                    l1.iter().filter(|(s, _)| *s < q).map(|(_, i)| basis[*i].clone()).collect();
                let rk = rank_big(&exact);
                let mut t = total.lock().unwrap();
                t.branches += 1;
                if rk + 1 >= r {
                    t.full += 1;
                }
                *t.exact_rank_hist.entry(rk).or_insert(0) += 1;
                let ls: Vec<i64> = l1.iter().map(|x| x.0).collect();
                if t.worst_l1.is_empty() || ls[r - 2] > t.worst_l1[r - 2] {
                    t.worst_l1 = ls;
                }
            });
        }
    });
    total.into_inner().unwrap()
}

/// Lattice vectors of squared length ≤ `rad2` (Fincke–Pohst on the rows of `b`), at most `cap` nodes.
fn short_vectors(b: &[Vec<i64>], rad2: f64, cap: u64, qi: i64) -> Vec<Vec<i64>> {
    let n = b.len();
    let m = b[0].len();
    let mut bs: Vec<Vec<f64>> = vec![vec![0.0; m]; n];
    let mut mu = vec![vec![0.0; n]; n];
    let mut nb = vec![0.0; n];
    for i in 0..n {
        let mut v: Vec<f64> = b[i].iter().map(|&x| x as f64).collect();
        for j in 0..i {
            mu[i][j] = if nb[j] > 0.0 { b[i].iter().zip(&bs[j]).map(|(a, c)| (*a as f64) * c).sum::<f64>() / nb[j] } else { 0.0 };
            for t in 0..m {
                v[t] -= mu[i][j] * bs[j][t];
            }
        }
        nb[i] = v.iter().map(|x| x * x).sum();
        bs[i] = v;
    }
    let mut out = Vec::new();
    let mut x = vec![0i64; n];
    let mut nodes = 0u64;
    fn rec(i: usize, s: f64, x: &mut Vec<i64>, mu: &[Vec<f64>], nb: &[f64], rad2: f64, b: &[Vec<i64>],
           out: &mut Vec<Vec<i64>>, nodes: &mut u64, cap: u64, qi: i64) {
        if *nodes > cap || out.len() > 200_000 {
            return;
        }
        *nodes += 1;
        let n = x.len();
        let c: f64 = -(i + 1..n).map(|j| mu[j][i] * x[j] as f64).sum::<f64>();
        let rem = rad2 - s;
        if rem < 0.0 {
            return;
        }
        let w = (rem / nb[i]).sqrt();
        let lo = (c - w).ceil() as i64;
        let hi = (c + w).floor() as i64;
        for xi in lo..=hi {
            x[i] = xi;
            let d = xi as f64 - c;
            let s2 = s + nb[i] * d * d;
            if s2 > rad2 + 1e-9 {
                continue;
            }
            if i == 0 {
                if x.iter().any(|&t| t != 0) {
                    let mut v = vec![0i64; b[0].len()];
                    for (k, &xk) in x.iter().enumerate() {
                        if xk != 0 {
                            for (vt, bt) in v.iter_mut().zip(&b[k]) {
                                *vt += xk * bt;
                            }
                        }
                    }
                    if v.iter().map(|t| t.abs()).sum::<i64>() < qi && v.iter().all(|t| 2 * t.abs() < qi) {
                        out.push(v);
                    }
                }
            } else {
                rec(i - 1, s2, x, mu, nb, rad2, b, out, nodes, cap, qi);
            }
        }
        x[i] = 0;
    }
    rec(n - 1, 0.0, &mut x, &mu, &nb, rad2, b, &mut out, &mut nodes, cap, qi);
    out
}

/// Solves A x = rhs over F_p (A: rows × n, p prime); `None` if inconsistent. Free variables 0.
fn solve_mod(a: &[Vec<i64>], rhs: &[i64], p: i64) -> Option<Vec<i64>> {
    let rows = a.len();
    let n = a.first().map_or(0, |r| r.len());
    let md = |x: i64| x.rem_euclid(p);
    let mut m: Vec<Vec<i64>> =
        (0..rows).map(|i| a[i].iter().map(|&x| md(x)).chain(std::iter::once(md(rhs[i]))).collect()).collect();
    let mut piv = Vec::new();
    let mut rr = 0;
    for c in 0..n {
        let Some(pr) = (rr..rows).find(|&i| m[i][c] != 0) else { continue };
        m.swap(rr, pr);
        let inv = pow_mod(m[rr][c] as u64, p as u64 - 2, p as u64) as i64;
        for x in m[rr].iter_mut() {
            *x = md(*x * inv);
        }
        let prow = m[rr].clone();
        for i in 0..rows {
            if i != rr && m[i][c] != 0 {
                let f = m[i][c];
                for (x, y) in m[i].iter_mut().zip(&prow) {
                    *x = md(*x - f * y);
                }
            }
        }
        piv.push(c);
        rr += 1;
    }
    if (rr..rows).any(|i| m[i][n] != 0) {
        return None;
    }
    let mut x = vec![0; n];
    for (i, &c) in piv.iter().enumerate() {
        x[c] = m[i][n];
    }
    Some(x)
}

const PRIMES_P: [i64; 12] = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41];

/// Lean data of a row: labels, pairs (f, ρ) and per branch the leaf (Y, X, P).
fn cert(case: &Case, out: &mut String) -> Result<(), String> {
    use std::fmt::Write as _;
    if !case.selfc.is_empty() {
        return Err("self-inverse classes".into());
    }
    let (v, q, d) = (case.v, case.q, case.d);
    let r = case.orbits.len();
    let t = case.t as usize;
    let mut lab = vec![0usize; v];
    for (c, o) in case.orbits.iter().enumerate() {
        for &x in o {
            lab[x] = c;
        }
    }
    let reps: Vec<usize> = case.orbits.iter().map(|o| o[0]).collect();
    let mut exps = vec![usize::MAX; v];
    for (c, &rep) in reps.iter().enumerate() {
        let mut y = rep;
        for e in 0..v {
            if exps[y] == usize::MAX {
                exps[y] = e;
            }
            y = y * t % v;
            if y == rep {
                break;
            }
        }
        let _ = c;
    }
    if exps.iter().any(|&e| e == usize::MAX) {
        return Err("exps".into());
    }
    let n = case.k as i64 - case.lam;
    writeln!(out, "ROW {} {} {} {} {} {} {}", v, case.k, case.lam, t, q, r, d).unwrap();
    let _ = n;
    writeln!(out, "LABS {}", lab.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ")).unwrap();
    writeln!(out, "EXPS {}", exps.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ")).unwrap();
    writeln!(out, "REPS {}", reps.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ")).unwrap();
    let ext = &case.ext;
    let nidx: Vec<usize> = reps.iter().map(|&rep| lab[(v - rep) % v]).collect();
    let mut rows0: Vec<Vec<u64>> = Vec::new();
    let mut rows1: Vec<Vec<u64>> = Vec::new();
    for &(ci, _) in &case.pairs {
        let j = case.reps_j[ci] as usize;
        // minimal polynomial of w^j: prod_{i<d} (X - w^(j q^i))
        let mut poly: Vec<Vec<u64>> = vec![ext.one()];
        let mut e = j % v;
        for _ in 0..d {
            let root = &case.tab[e];
            let mut nxt = vec![vec![0u64; d]; poly.len() + 1];
            for (i, c) in poly.iter().enumerate() {
                for tt in 0..d {
                    nxt[i + 1][tt] = (nxt[i + 1][tt] + c[tt]) % q;
                }
                let m = ext.mul(c, root);
                for tt in 0..d {
                    nxt[i][tt] = (nxt[i][tt] + q - m[tt]) % q;
                }
            }
            poly = nxt;
            e = e * q as usize % v;
        }
        if e != j % v {
            return Err("orbit of j under q has size != d".into());
        }
        let fl: Vec<u64> = (0..d)
            .map(|i| {
                if poly[i][1..].iter().any(|&x| x != 0) {
                    panic!("min poly not over F_q");
                }
                poly[i][0]
            })
            .collect();
        assert!(poly[d][0] == 1 && poly[d][1..].iter().all(|&x| x == 0));
        let mut rho = vec![0u64; r];
        for (c, o) in case.orbits.iter().enumerate() {
            let mut acc = vec![0u64; d];
            for &x in o {
                let tv = &case.tab[j * x % v];
                for tt in 0..d {
                    acc[tt] = (acc[tt] + tv[tt]) % q;
                }
            }
            if acc[1..].iter().any(|&x| x != 0) {
                return Err("period not in F_q".into());
            }
            rho[c] = acc[0];
        }
        let mut neg = vec![0u64; r];
        for c in 0..r {
            neg[nidx[c]] += rho[c];
        }
        writeln!(
            out,
            "PAIR {} | {}",
            fl.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" "),
            rho.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ")
        )
        .unwrap();
        rows0.push(rho);
        rows1.push(neg);
    }
    let np = case.pairs.len();
    let qi = q as i64;
    for beta in 0..(1usize << np) {
        // acc in Lean order: last pair first
        let acc: Vec<Vec<u64>> = (0..np)
            .rev()
            .map(|p| if (beta >> p) & 1 == 0 { rows0[p].clone() } else { rows1[p].clone() })
            .collect();
        let red = rref(acc.clone(), q, false);
        if red.len() != np {
            return Err(format!("branch {beta}: rank {} < {np}", red.len()));
        }
        let mut piv = vec![false; r];
        let mut basis: Vec<Vec<i64>> = Vec::new();
        for (p, row) in &red {
            piv[*p] = true;
            basis.push(row.iter().map(|&x| { let x = x as i64; if x > qi / 2 { x - qi } else { x } }).collect());
        }
        for c in 0..r {
            if !piv[c] {
                let mut e = vec![0i64; r];
                e[c] = qi;
                basis.push(e);
            }
        }
        lll(&mut basis);
        let mut cand: Vec<Vec<i64>> = basis
            .iter()
            .filter(|c| c.iter().map(|x| x.abs()).sum::<i64>() < qi && c.iter().all(|x| 2 * x.abs() < qi))
            .cloned()
            .collect();
        if rank_big(&cand) + 1 < r {
            // more exact relations: short vectors by enumeration (l1 < q needs l2 < q)
            let rad = (ENUM_RAD * qi as f64).min(qi as f64 - 1.0);
            for c in short_vectors(&basis, rad * rad, ENUM_CAP, qi) {
                if c.iter().map(|x| x.abs()).sum::<i64>() < qi && c.iter().all(|x| 2 * x.abs() < qi) {
                    cand.push(c);
                }
            }
        }
        if rank_big(&cand) + 1 < r {
            // still short: a wider enumeration
            let rad = (ENUM_RAD2 * qi as f64).min(qi as f64 - 1.0);
            for c in short_vectors(&basis, rad * rad, ENUM_CAP2, qi) {
                if c.iter().map(|x| x.abs()).sum::<i64>() < qi && c.iter().all(|x| 2 * x.abs() < qi) {
                    cand.push(c);
                }
            }
        }
        cand.sort_by_key(|c| c.iter().map(|x| x.abs()).sum::<i64>());
        // greedy independent set over Q
        let mut chosen: Vec<Vec<i64>> = Vec::new();
        for c in cand {
            let mut test = chosen.clone();
            test.push(c.clone());
            if rank_big(&test) == test.len() {
                chosen = test;
            }
            if chosen.len() == r - 1 {
                break;
            }
        }
        if chosen.len() < r - 1 {
            writeln!(out, "SHORT {beta} {}", chosen.len()).unwrap();
            continue;
        }
        // Y: chosen_k = sum_i y_i acc_i (mod q)
        let at: Vec<Vec<i64>> = (0..r).map(|jj| acc.iter().map(|row| row[jj] as i64).collect()).collect();
        let mut ys: Vec<Vec<i64>> = Vec::new();
        for c in &chosen {
            let y = solve_mod(&at, c, qi).ok_or(format!("branch {beta}: relation not in span"))?;
            ys.push(y);
        }
        // X C = e_j - e_{r-1} mod P
        let ct: Vec<Vec<i64>> = (0..r).map(|jj| chosen.iter().map(|c| c[jj]).collect()).collect();
        let mut found = None;
        'pl: for &pp in &PRIMES_P {
            let mut xs = Vec::new();
            for jj in 0..r - 1 {
                let mut rhs = vec![0i64; r];
                rhs[jj] = 1;
                rhs[r - 1] = -1;
                match solve_mod(&ct, &rhs, pp) {
                    Some(x) => xs.push(x),
                    None => continue 'pl,
                }
            }
            found = Some((pp, xs));
            break;
        }
        let (pp, xs) = found.ok_or(format!("branch {beta}: no P"))?;
        let bits: String = (0..np).map(|p| if (beta >> p) & 1 == 0 { '0' } else { '1' }).collect();
        let fmt = |m: &Vec<Vec<i64>>| m.iter().map(|row| row.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ")).collect::<Vec<_>>().join(" ; ");
        writeln!(out, "LEAF {bits} {pp} | {} | {}", fmt(&ys), fmt(&xs)).unwrap();
    }
    Ok(())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let rows: Vec<Row> = std::fs::read_to_string(&args[1])
        .unwrap()
        .lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .map(|l| {
            let t: Vec<&str> = l.split_whitespace().collect();
            Row {
                id: t[0].into(),
                v: t[1].parse().unwrap(),
                k: t[2].parse().unwrap(),
                lam: t[3].parse().unwrap(),
                q: t.get(4).map(|x| x.parse().unwrap()),
            }
        })
        .collect();
    let mode = args[2].as_str();
    let threads: usize = args[3].parse().unwrap();
    for row in &rows {
        let t0 = Instant::now();
        let case = match prepare(row) {
            Ok(c) => c,
            Err(e) => {
                println!("{} {} {} {} skip {}", row.id, row.v, row.k, row.lam, e);
                continue;
            }
        };
        let head = format!(
            "{} {} {} {} q={} d={} |M|={} r={} pairs={} self={} rel/class={:?}",
            row.id,
            row.v,
            row.k,
            row.lam,
            case.q,
            case.d,
            case.m_order,
            case.orbits.len(),
            case.pairs.len(),
            case.selfc.len(),
            {
                let mut m: Vec<usize> = case.rel.iter().map(|x| x.len()).collect();
                m.sort_unstable();
                m.dedup();
                m
            }
        );
        match mode {
            MODE_SEARCH => {
                let (t, found) = search(&case, threads);
                let verdict = if t.sds > 0 { "FOUND" } else { "NONE" };
                println!(
                    "{head} {verdict} branches={} rank={}..{} nodes={} box={} cnt={} sds={} {:.1}s{}",
                    1usize << case.pairs.len(),
                    t.rank_min,
                    t.rank_max,
                    t.nodes,
                    t.boxes,
                    t.cnt,
                    t.sds,
                    t0.elapsed().as_secs_f64(),
                    found.map_or(String::new(), |d| format!(
                        " set={}",
                        d.iter().enumerate().filter(|(_, x)| **x != 0).map(|(i, x)| format!("{i}{}", if *x > 0 { '+' } else { '-' })).collect::<Vec<_>>().join(",")
                    ))
                );
            }
            MODE_LAT => {
                let t = lattice(&case, threads);
                println!(
                    "{head} branches={} full={} exact_rank_hist={:?} worst_l1={:?} {:.1}s",
                    t.branches,
                    t.full,
                    t.exact_rank_hist,
                    t.worst_l1,
                    t0.elapsed().as_secs_f64()
                );
            }
            MODE_CERT => {
                let mut out = String::new();
                let res = cert(&case, &mut out);
                print!("{out}");
                if let Err(e) = res {
                    println!("{head} CERT-FAIL {e}");
                }
            }
            _ => panic!("mode"),
        }
    }
}
