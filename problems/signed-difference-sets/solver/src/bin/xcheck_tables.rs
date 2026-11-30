//! Exploration (independent re-check of the cross-table hits): nonexistence rules implemented from their Lean
//! statements and P2's printed statements, run on Gordon's DS table (ds.json), its fold to SDS(v/2, n, 0) on H
//! (G = Z_2 × H), Gordon's CW table (cwm.json) and the Arasu–Hollon table (TSV transcription). Self-contained: no code
//! shared with the Python scan or the crate's engines.
//! Usage: `xcheck_tables <ds.json> <cwm.json> <ah_table.tsv> <out_dir> <threads> [targets]`, targets a comma list of
//! t1, t2, t4, t5, selftest (default all). Writes `<out_dir>/<target>.tsv`: key, status, rule, witness (fires only),
//! and `<out_dir>/<target>_summary.txt`.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

// ---------------------------------------------------------------- number theory

fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn factor(mut n: u64) -> Vec<(u64, u32)> {
    let mut out = Vec::new();
    let mut d = 2u64;
    while d * d <= n {
        if n % d == 0 {
            let mut e = 0;
            while n % d == 0 {
                n /= d;
                e += 1;
            }
            out.push((d, e));
        }
        d += if d == 2 { 1 } else { 2 };
    }
    if n > 1 {
        out.push((n, 1));
    }
    out
}

fn is_prime(n: u64) -> bool {
    n >= 2 && factor(n).len() == 1 && factor(n)[0].1 == 1
}

fn vp(mut x: u64, p: u64) -> u32 {
    let mut e = 0;
    while x != 0 && x % p == 0 {
        x /= p;
        e += 1;
    }
    e
}

fn pow_mod(mut b: u64, mut e: u64, m: u64) -> u64 {
    if m == 1 {
        return 0;
    }
    let mut r = 1u64;
    b %= m;
    while e > 0 {
        if e & 1 == 1 {
            r = ((r as u128 * b as u128) % m as u128) as u64;
        }
        b = ((b as u128 * b as u128) % m as u128) as u64;
        e >>= 1;
    }
    r
}

fn totient(m: u64) -> u64 {
    factor(m).iter().fold(m, |acc, &(p, _)| acc / p * (p - 1))
}

fn rad(m: u64) -> u64 {
    factor(m).iter().map(|&(p, _)| p).product()
}

fn lcm(a: u64, b: u64) -> u64 {
    a / gcd(a, b) * b
}

/// Carmichael's λ(m).
fn carmichael(m: u64) -> u64 {
    factor(m).iter().fold(1, |acc, &(p, e)| {
        let l = if p == 2 && e >= 3 { 1u64 << (e - 2) } else { (p - 1) * p.pow(e - 1) };
        lcm(acc, l)
    })
}

/// Order of a modulo m (gcd(a, m) = 1, m ≥ 1).
fn mult_order(a: u64, m: u64) -> u64 {
    if m == 1 {
        return 1;
    }
    let mut o = carmichael(m);
    for (p, _) in factor(o) {
        while o % p == 0 && pow_mod(a, o / p, m) == 1 {
            o /= p;
        }
    }
    o
}

/// Some e ≥ 0 with q^e ≡ t (mod m)? (gcd(q, m) = 1; baby-step giant-step over the order of q.)
fn in_cyclic(t: u64, q: u64, m: u64) -> bool {
    if m == 1 {
        return true;
    }
    let t = t % m;
    let o = mult_order(q % m, m);
    if pow_mod(t, o, m) != 1 {
        return false;
    }
    let step = (o as f64).sqrt() as u64 + 1;
    let mut baby = HashMap::new();
    let mut x = 1u64;
    for i in 0..step {
        baby.entry(x).or_insert(i);
        x = ((x as u128 * q as u128) % m as u128) as u64;
    }
    // giant: t * q^(-step j)
    let qinv_step = pow_mod(pow_mod(q, step, m), o - 1, m); // inverse of q^step (order divides o)
    let mut y = t;
    for _ in 0..=step {
        if baby.contains_key(&y) {
            return true;
        }
        y = ((y as u128 * qinv_step as u128) % m as u128) as u64;
    }
    false
}

/// p self-conjugate modulo e: p^i ≡ −1 (mod e) for some i ≥ 1 (gcd(p, e) = 1).
fn self_conj(p: u64, e: u64, cache: &mut HashMap<(u64, u64), bool>) -> bool {
    if e <= 2 {
        return true;
    }
    if let Some(&b) = cache.get(&(p, e)) {
        return b;
    }
    let o = mult_order(p % e, e);
    let b = o % 2 == 0 && pow_mod(p, o / 2, e) == e - 1;
    cache.insert((p, e), b);
    b
}

fn isqrt(x: u64) -> u64 {
    let mut r = (x as f64).sqrt() as u64;
    while r * r > x {
        r -= 1;
    }
    while (r + 1) * (r + 1) <= x {
        r += 1;
    }
    r
}

fn divisors(n: u64) -> Vec<u64> {
    let mut ds = vec![1u64];
    for (p, e) in factor(n) {
        let cur = ds.clone();
        let mut pk = 1;
        for _ in 0..e {
            pk *= p;
            ds.extend(cur.iter().map(|d| d * pk));
        }
    }
    ds.sort();
    ds
}

// ---------------------------------------------------------------- groups and quotients

/// A finite abelian group by its primary parts: prime -> exponents of its cyclic factors, descending.
#[derive(Clone, Debug)]
struct Group {
    parts: BTreeMap<u64, Vec<u32>>,
}

impl Group {
    fn from_cyclic(orders: &[u64]) -> Group {
        let mut parts: BTreeMap<u64, Vec<u32>> = BTreeMap::new();
        for &m in orders {
            for (p, e) in factor(m) {
                parts.entry(p).or_default().push(e);
            }
        }
        for v in parts.values_mut() {
            v.sort_by(|a, b| b.cmp(a));
        }
        Group { parts }
    }
    fn order(&self) -> u64 {
        self.parts.iter().map(|(&p, es)| p.pow(es.iter().sum())).product()
    }
    fn exponent(&self) -> u64 {
        self.parts.iter().map(|(&p, es)| p.pow(es.first().copied().unwrap_or(0))).product()
    }
    fn part(&self, p: u64) -> &[u32] {
        self.parts.get(&p).map(|v| v.as_slice()).unwrap_or(&[])
    }
    /// Invariant factors, ascending (each divides the next).
    fn invariants(&self) -> Vec<u64> {
        let r = self.parts.values().map(|v| v.len()).max().unwrap_or(0);
        let mut out = vec![1u64; r];
        for (&p, es) in &self.parts {
            for (i, &e) in es.iter().enumerate() {
                out[r - 1 - i] *= p.pow(e);
            }
        }
        out
    }
    fn label(&self) -> String {
        let inv = self.invariants();
        if inv.is_empty() {
            "[1]".into()
        } else {
            format!("[{}]", inv.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","))
        }
    }
    /// Every quotient up to isomorphism: per prime a partition μ with μ_i ≤ λ_i.
    fn quotients(&self) -> Vec<Group> {
        let mut out = vec![BTreeMap::new()];
        for (&p, es) in &self.parts {
            let subs = sub_partitions(es);
            let mut next = Vec::with_capacity(out.len() * subs.len());
            for q in &out {
                for s in &subs {
                    let mut q2: BTreeMap<u64, Vec<u32>> = q.clone();
                    if !s.is_empty() {
                        q2.insert(p, s.clone());
                    }
                    next.push(q2);
                }
            }
            out = next;
        }
        out.into_iter().map(|parts| Group { parts }).collect()
    }
    /// Remove one cyclic factor Z_2 (a direct factor ⟨u⟩, u of order 2); None if G has none.
    fn drop_z2(&self) -> Option<Group> {
        let es = self.parts.get(&2)?;
        let i = es.iter().rposition(|&e| e == 1)?;
        let mut g = self.clone();
        let v = g.parts.get_mut(&2).unwrap();
        v.remove(i);
        if v.is_empty() {
            g.parts.remove(&2);
        }
        Some(g)
    }
}

fn sub_partitions(lam: &[u32]) -> Vec<Vec<u32>> {
    fn go(lam: &[u32], i: usize, cap: u32, cur: &mut Vec<u32>, out: &mut Vec<Vec<u32>>) {
        if i == lam.len() {
            let mut c = cur.clone();
            while c.last() == Some(&0) {
                c.pop();
            }
            out.push(c);
            return;
        }
        for e in 0..=lam[i].min(cap) {
            cur.push(e);
            go(lam, i + 1, e, cur, out);
            cur.pop();
        }
    }
    let mut out = Vec::new();
    go(lam, 0, u32::MAX, &mut Vec::new(), &mut out);
    out
}

// ---------------------------------------------------------------- cases

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
enum Status {
    Exists,
    Open,
    None,
}

impl Status {
    fn name(self) -> &'static str {
        match self {
            Status::Exists => "exists",
            Status::Open => "open",
            Status::None => "none",
        }
    }
}

#[derive(Clone, Debug)]
struct Case {
    key: String,
    v: u64,
    k: i64,
    lam: i64,
    s: i64,
    g: Group,
    status: Status,
}

impl Case {
    fn new(key: String, k: i64, lam: i64, g: Group, status: Status) -> Option<Case> {
        let v = g.order();
        let s2 = k + lam * (v as i64 - 1);
        if s2 < 0 {
            return None;
        }
        let s = isqrt(s2 as u64);
        if s * s != s2 as u64 {
            return None;
        }
        Some(Case { key, v, k, lam, s: s as i64, g, status })
    }
    fn n(&self) -> i64 {
        self.k - self.lam
    }
}

// ---------------------------------------------------------------- the rules

struct Ctx {
    sc: HashMap<(u64, u64), bool>,
}

type Rule = fn(&Case, &[Group], &mut Ctx) -> Option<String>;

/// Primes p ∤ N with p^2 | n and p self-conjugate modulo exp H: (p, ⌊v_p(n)/2⌋).
fn sc_primes(n: u64, h: &Group, ctx: &mut Ctx) -> Vec<(u64, u32)> {
    let (nn, e) = (h.order(), h.exponent());
    factor(n)
        .into_iter()
        .filter(|&(p, a)| a >= 2 && nn % p != 0 && self_conj(p, e, &mut ctx.sc))
        .map(|(p, a)| (p, a / 2))
        .collect()
}

/// Lean `MomentsOk N q s' Q t0` (Moments.lean).
fn moments_ok(nn: i128, q: i128, sp: i128, qq: i128, t0: i128) -> bool {
    let a = sp - nn * t0;
    let b = qq - 2 * t0 * sp + nn * t0 * t0;
    if a.rem_euclid(q) != 0 || b.rem_euclid(q * q) != 0 {
        return false;
    }
    let s1 = a.div_euclid(q);
    let s2 = b.div_euclid(q * q);
    let m = s1.div_euclid(nn);
    let bb = s2 - 2 * m * s1 + nn * m * m;
    (s2 - s1).rem_euclid(2) == 0 && s1 - nn * m <= bb && bb != 0
}

/// Lean `BoxOk N q s' Q t0 c` (Box.lean).
fn box_ok(nn: i128, q: i128, sp: i128, qq: i128, t0: i128, c: i128) -> bool {
    if !moments_ok(nn, q, sp, qq, t0) {
        return false;
    }
    let s1 = (sp - nn * t0).div_euclid(q);
    let s2 = (qq - 2 * t0 * sp + nn * t0 * t0).div_euclid(q * q);
    let a = (c + t0).div_euclid(q);
    let b = (c - t0).div_euclid(q);
    s2 <= (-a + b) * s1 + nn * a * b
}

/// Every residue t0 in [0, q) fails the test, for both signs s' = ±s. Only t0 ≡ s'/N (mod q) can pass
/// q | s' − N t0 (gcd(N, q) = 1), so that one is tested.
fn all_fail(cs: &Case, nn: u64, q: u64, c: u64, boxed: bool) -> bool {
    let qq = cs.k as i128 + cs.lam as i128 * (c as i128 - 1);
    for sp in [cs.s as i128, -(cs.s as i128)] {
        let ninv = pow_mod(nn % q, carmichael(q) - 1, q) as i128; // N^{-1} mod q
        let t0 = (sp.rem_euclid(q as i128) * ninv).rem_euclid(q as i128);
        let ok = if boxed {
            box_ok(nn as i128, q as i128, sp, qq, t0, c as i128)
        } else {
            moments_ok(nn as i128, q as i128, sp, qq, t0)
        };
        if ok {
            return false;
        }
    }
    true
}

/// C5 (`not_hasSDS_of_selfConj`; P2 Thm turyn): p^j > 2c on a quotient H ≠ 1, p ∤ |H|, p s.c. mod exp H.
fn rule_c5(cs: &Case, qs: &[Group], ctx: &mut Ctx) -> Option<String> {
    let n = cs.n();
    if n <= 0 {
        return None;
    }
    for h in qs.iter().filter(|h| h.order() > 1) {
        let c = cs.v / h.order();
        for (p, j) in sc_primes(n as u64, h, ctx) {
            if p.pow(j) > 2 * c {
                return Some(format!("H={} p={} j={} c={}", h.label(), p, j, c));
            }
        }
    }
    None
}

fn rule_moments_box(cs: &Case, qs: &[Group], ctx: &mut Ctx, boxed: bool) -> Option<String> {
    let n = cs.n();
    if n <= 0 {
        return None;
    }
    let mut seen = HashSet::new();
    for h in qs.iter().filter(|h| h.order() > 1) {
        if !seen.insert((h.order(), h.exponent())) {
            continue;
        }
        let c = cs.v / h.order();
        for (p, jmax) in sc_primes(n as u64, h, ctx) {
            for j in 1..=jmax {
                if all_fail(cs, h.order(), p.pow(j), c, boxed) {
                    return Some(format!("H={} q={}^{} c={}", h.label(), p, j, c));
                }
            }
        }
    }
    None
}

/// C13 (`not_hasSDS_of_moments`).
fn rule_c13(cs: &Case, qs: &[Group], ctx: &mut Ctx) -> Option<String> {
    rule_moments_box(cs, qs, ctx, false)
}

/// C14 (`not_hasSDS_of_box`; P2 Prop box).
fn rule_c14(cs: &Case, qs: &[Group], ctx: &mut Ctx) -> Option<String> {
    rule_moments_box(cs, qs, ctx, true)
}

/// C23 (`not_hasSDS_of_compositeModulus`): C14's box test with q = ∏ p^(j_p) over ≥ 2 distinct s.c. primes.
fn rule_c23(cs: &Case, qs: &[Group], ctx: &mut Ctx) -> Option<String> {
    let n = cs.n();
    if n <= 0 {
        return None;
    }
    let mut seen = HashSet::new();
    for h in qs.iter().filter(|h| h.order() > 1) {
        if !seen.insert((h.order(), h.exponent())) {
            continue;
        }
        let c = cs.v / h.order();
        let ps = sc_primes(n as u64, h, ctx);
        if ps.len() < 2 {
            continue;
        }
        // every choice j_p in 0..=jmax_p with at least two nonzero
        let mut js = vec![0u32; ps.len()];
        loop {
            let mut i = 0;
            while i < js.len() {
                if js[i] < ps[i].1 {
                    js[i] += 1;
                    break;
                }
                js[i] = 0;
                i += 1;
            }
            if i == js.len() {
                break;
            }
            if js.iter().filter(|&&j| j > 0).count() < 2 {
                continue;
            }
            let q: u64 = ps.iter().zip(&js).map(|(&(p, _), &j)| p.pow(j)).product();
            if all_fail(cs, h.order(), q, c, true) {
                let desc: Vec<String> =
                    ps.iter().zip(&js).filter(|(_, j)| **j > 0).map(|(&(p, _), j)| format!("{}^{}", p, j)).collect();
                return Some(format!("H={} q={} c={}", h.label(), desc.join("*"), c));
            }
        }
    }
    None
}

/// Quotients H = Z_{p^j} × K (j ≥ 1, K the p'-part, K = 1 or p s.c. mod exp K) for p^2 | n: (H, p, b).
fn ma_quotients<'a>(cs: &Case, qs: &'a [Group], ctx: &mut Ctx) -> Vec<(&'a Group, u64, u32)> {
    let n = cs.n();
    let mut out = Vec::new();
    if n <= 0 {
        return out;
    }
    let fs = factor(n as u64);
    for h in qs {
        for &(p, e) in &fs {
            if e < 2 || h.part(p).len() != 1 {
                continue;
            }
            let ek = h.exponent() / p.pow(h.part(p)[0]);
            if ek > 1 && !self_conj(p, ek, &mut ctx.sc) {
                continue;
            }
            out.push((h, p, e / 2));
        }
    }
    out
}

/// C21 (`maRule`, `General.ma_le`; P2 Thm ma): p^b ≤ 2c.
fn rule_c21(cs: &Case, qs: &[Group], ctx: &mut Ctx) -> Option<String> {
    for (h, p, b) in ma_quotients(cs, qs, ctx) {
        let c = cs.v / h.order();
        if p.pow(b) > 2 * c {
            return Some(format!("H={} p={} b={} c={}", h.label(), p, b, c));
        }
    }
    None
}

/// C29 (`maCombRule`; P2 Cor macomb): p^b ∏ q^(j_q) ≤ 2c over s.c. primes q ∤ |H| (at least one).
fn rule_c29(cs: &Case, qs: &[Group], ctx: &mut Ctx) -> Option<String> {
    let n = cs.n();
    for (h, p, b) in ma_quotients(cs, qs, ctx) {
        let c = cs.v / h.order();
        let extra: Vec<(u64, u32)> = sc_primes(n as u64, h, ctx).into_iter().filter(|&(q, _)| q != p).collect();
        if extra.is_empty() {
            continue;
        }
        let qprod: u128 = extra.iter().map(|&(q, j)| (q as u128).pow(j)).product();
        if (p as u128).pow(b) * qprod > 2 * c as u128 {
            return Some(format!("H={} p={} b={} Q={} c={}", h.label(), p, b, qprod, c));
        }
    }
    None
}

/// C96 (`General.cube_rule`; P2 Thm cube): n = p m², p ≡ 1 (3), primes of m ≡ 2 (3), 3-rank r ≤ 2w + 1.
fn rule_c96(cs: &Case, _qs: &[Group], _ctx: &mut Ctx) -> Option<String> {
    let n = cs.n();
    let r = cs.g.part(3).len() as u32;
    if n <= 0 || r == 0 {
        return None;
    }
    let fs = factor(n as u64);
    let odd: Vec<_> = fs.iter().filter(|f| f.1 % 2 == 1).collect();
    if odd.len() != 1 || odd[0].1 != 1 {
        return None;
    }
    let p = odd[0].0;
    if p % 3 != 1 || fs.iter().any(|&(q, _)| q != p && q % 3 != 2) {
        return None;
    }
    // every representation p = a² − ab + b² gives a valid bound; take the smallest w
    let lim = 2 * isqrt(p) as i64 + 2;
    let mut wmin = u32::MAX;
    for a in -lim..=lim {
        for b in -lim..=lim {
            if a * a - a * b + b * b == p as i64 {
                let x = (a * b * (a - b)).unsigned_abs();
                if x != 0 {
                    wmin = wmin.min(vp(x, 3));
                }
            }
        }
    }
    if wmin != u32::MAX && r > 2 * wmin + 1 {
        return Some(format!("p={} r={} w={}", p, r, wmin));
    }
    None
}

/// The prime divisors of n.
fn primes_of(n: u64) -> Vec<u64> {
    factor(n).into_iter().map(|f| f.0).collect()
}

/// C27 (`IsSDS.totient_mul_le`; P2 Thm unram): Z_m quotient, gcd(m, n) = 1, every 1 + F u (u < d) a unit and a
/// power of each prime of n mod m: φ(m) n ≤ m F c².
fn rule_c27(cs: &Case, _qs: &[Group], _ctx: &mut Ctx) -> Option<String> {
    let n = cs.n();
    if n <= 0 {
        return None;
    }
    let n = n as u64;
    let ps = primes_of(n);
    for m in divisors(cs.g.exponent()).into_iter().filter(|&m| m > 1 && gcd(m, n) == 1) {
        let c = cs.v / m;
        let lhs = totient(m) as u128 * n as u128;
        let rm = rad(m);
        if lhs <= (m as u128) * (rm as u128) * (c as u128).pow(2) {
            continue; // no F ≥ rad m can kill (1 + F u coprime to m forces rad m | F)
        }
        let sets: Vec<Vec<bool>> = ps
            .iter()
            .map(|&q| {
                let mut s = vec![false; m as usize];
                let mut x = 1u64;
                loop {
                    if s[x as usize] {
                        break;
                    }
                    s[x as usize] = true;
                    x = x * (q % m) % m;
                }
                s
            })
            .collect();
        for f in divisors(m) {
            if lhs <= (m as u128) * (f as u128) * (c as u128).pow(2) {
                break;
            }
            let d = m / f;
            let ok = (0..d).all(|u| {
                let t = (1 + f * u) % m;
                gcd(1 + f * u, m) == 1 && sets.iter().all(|s| s[t as usize])
            });
            if ok {
                return Some(format!("m={} F={} c={}", m, f, c));
            }
        }
    }
    None
}

/// One field-descent step d → d/p in Q(ζ_m) for n (Lean `DescentStep`).
fn descent_step(m: u64, n_primes: &[u64], d: u64, p: u64) -> bool {
    if d % p != 0 {
        return false;
    }
    let d2 = d / p;
    if d2 % p != 0 || !(p % 2 == 1 || (p == 2 && d % 8 == 0)) {
        return false;
    }
    if factor(m).iter().any(|&(r, _)| d2 % r != 0) {
        return false;
    }
    n_primes.iter().all(|&q| {
        // t ≡ 1 + d2 (mod d), t ≡ q^e (mod m'), m' the q-free part of m: solvable iff q^e ≡ 1 + d2 mod gcd(d, m')
        let mq = m / q.pow(vp(m, q));
        let g = gcd(d, mq);
        in_cyclic((1 + d2) % g.max(1), q, g)
    })
}

/// C35 (`IsSDS.totient_mul_le_of_chain`; P2 Thm fbound): smallest F reachable by a descent chain from m.
fn rule_descent(cs: &Case, chain: bool) -> Option<String> {
    let n = cs.n();
    if n <= 0 {
        return None;
    }
    let n = n as u64;
    let ps = primes_of(n);
    for m in divisors(cs.g.exponent()).into_iter().filter(|&m| m > 1) {
        let c = cs.v / m;
        let lhs = totient(m) as u128 * n as u128;
        if lhs <= (m as u128) * (rad(m) as u128) * (c as u128).pow(2) {
            continue; // every chain ends at F with rad m | F
        }
        let mut best = m;
        if chain {
            let mut seen = HashSet::new();
            let mut stack = vec![m];
            while let Some(d) = stack.pop() {
                if !seen.insert(d) {
                    continue;
                }
                best = best.min(d);
                for (p, _) in factor(d) {
                    if descent_step(m, &ps, d, p) {
                        stack.push(d / p);
                    }
                }
            }
        } else {
            for (p, _) in factor(m) {
                if p % 2 == 1 && descent_step(m, &ps, m, p) {
                    best = best.min(m / p);
                }
            }
        }
        if lhs > (m as u128) * (best as u128) * (c as u128).pow(2) {
            return Some(format!("m={} F={} c={}", m, best, c));
        }
    }
    None
}

fn rule_c35(cs: &Case, _qs: &[Group], _ctx: &mut Ctx) -> Option<String> {
    rule_descent(cs, true)
}

/// C32 (`IsSDS.totient_mul_le_of_descent`): one step at an odd prime p, p² | m.
fn rule_c32(cs: &Case, _qs: &[Group], _ctx: &mut Ctx) -> Option<String> {
    rule_descent(cs, false)
}

/// C59 (`IsSDS.wilbrink_two`; P2 Thm wilbrink): v odd, n ≡ 2 (4), gcd(v, n) = 1, 2 ≡ p^f on G: 2k = v ± 1.
fn rule_c59(cs: &Case, _qs: &[Group], _ctx: &mut Ctx) -> Option<String> {
    let n = cs.n();
    if cs.v % 2 == 0 || n <= 0 || n % 4 != 2 || gcd(cs.v, n as u64) != 1 {
        return None;
    }
    let e = cs.g.exponent();
    if !primes_of(n as u64).iter().all(|&p| in_cyclic(2 % e, p, e)) {
        return None;
    }
    let (k, v) = (cs.k as u64, cs.v);
    if 2 * k + 1 != v && 2 * k != v + 1 {
        return Some(format!("2 a multiplier, 2k={} v={}", 2 * k, v));
    }
    None
}

/// C8 (`not_hasSDS_of_supportParity`; P2 Thm parity): v odd, λ even: d(d − 1) ≥ v − 1, d = v − k.
fn rule_c8(cs: &Case, _qs: &[Group], _ctx: &mut Ctx) -> Option<String> {
    if cs.v % 2 == 0 || cs.lam.rem_euclid(2) != 0 {
        return None;
    }
    let d = cs.v as i64 - cs.k;
    if d * (d - 1) < cs.v as i64 - 1 {
        return Some(format!("d={}", d));
    }
    None
}

// C64 (`LineBlocks.not_hasSDS_data`, `excluded`; P2 Thm lineblocks).
fn even_ind(x: i64) -> i64 {
    if x.rem_euclid(2) == 0 { 1 } else { 0 }
}
fn free_ok(q: i64, kc: i64, dl: i64) -> bool {
    dl.abs() <= q && q * dl.abs() <= kc && q * even_ind(dl) <= q * q - kc
}
fn own_ok(q: i64, kc: i64, dl: i64, eta: i64) -> bool {
    let (x, y) = (dl + eta * (1 - q), dl + eta);
    x.abs() <= q && y.abs() <= q && x.abs() + (q - 1) * y.abs() <= kc && even_ind(x) + (q - 1) * even_ind(y) <= q * q - kc
}
fn type_ok(q: i64, dl: i64, a: i64, b: i64) -> bool {
    let kc = dl * dl + (q - 1) * (a + b);
    a + b <= q + 1
        && kc <= q * q
        && (dl + a - b).rem_euclid(q) == 0
        && (a + b >= q + 1 || free_ok(q, kc, dl))
        && (a == 0 || own_ok(q, kc, dl, 1))
        && (b == 0 || own_ok(q, kc, dl, -1))
}
fn rset(q: i64, dl: i64) -> Vec<i64> {
    let mut out = Vec::new();
    for a in 0..q + 2 {
        for b in 0..q + 2 {
            if type_ok(q, dl, a, b) {
                out.push(a + b);
            }
        }
    }
    out
}
/// Lean `reach R m N`: m values from R add up to N.
fn reach(r: &[i64], m: u64, target: i64) -> bool {
    if target < 0 {
        return false;
    }
    let w = target as usize + 1;
    let mut cur = vec![false; w];
    cur[0] = true;
    let has0 = r.contains(&0);
    let minpos = r.iter().copied().filter(|&x| x > 0).min();
    for step in 0..m {
        let mut nx = vec![false; w];
        for (s, &on) in cur.iter().enumerate() {
            if on {
                for &x in r {
                    if s as i64 + x <= target {
                        nx[s + x as usize] = true;
                    }
                }
            }
        }
        if nx == cur && has0 {
            return cur[target as usize]; // monotone and stable
        }
        cur = nx;
        if !has0 && minpos.map_or(true, |mp| (step as i64 + 1) * mp > target) && !cur.iter().any(|&b| b) {
            return false;
        }
        if !cur.iter().any(|&b| b) {
            return false;
        }
    }
    cur[target as usize]
}
fn excluded(q: i64, c: i64, k: i64) -> bool {
    for i in 0..(2 * q + 3) {
        let t = i - (q + 1);
        for eps in [1i64, -1] {
            if k != q * q + c * t * t + 2 * eps * t {
                continue;
            }
            let r = rset(q, t);
            for r0 in rset(q, t + eps) {
                let tgt = (q + 1 - r0).max(0);
                if reach(&r, (c - 1) as u64, tgt) {
                    return false;
                }
            }
        }
    }
    true
}
fn rule_c64(cs: &Case, _qs: &[Group], ctx: &mut Ctx) -> Option<String> {
    let n = cs.n();
    if n <= 0 {
        return None;
    }
    let q = isqrt(n as u64);
    if q * q != n as u64 || q % 2 == 0 || !is_prime(q) || cs.g.part(q) != [1, 1] {
        return None;
    }
    let c = cs.v / (q * q);
    let mut vg = cs.g.clone();
    vg.parts.remove(&q);
    if c < 2 || !self_conj(q, vg.exponent(), &mut ctx.sc) {
        return None;
    }
    if excluded(q as i64, c as i64, cs.k) {
        return Some(format!("q={} |V|={}", q, c));
    }
    None
}

// ---------------------------------------------------------------- Rule Q (C91) on any abelian group

/// Largest v on which Rule Q enumerates the group (env `XCHECK_QVMAX` overrides; none rows: only up to
/// `RULE_Q_NONE_VMAX`, as controls).
const RULE_Q_VMAX: u64 = 5000;
const RULE_Q_NONE_VMAX: u64 = 400;
/// Largest DP box (a, b, t) in bits for the signed form.
const RULE_Q_BOX_BITS: u64 = 1 << 28;

/// G = ⊕ Z_{m_i} by numbered elements, with C9's multiplier group M and its orbits x ↦ M x.
struct QSetup {
    inv: Vec<u64>,
    coords: Vec<Vec<u64>>,
    orbit: Vec<usize>,
    mults: Vec<u64>,
}

impl QSetup {
    fn enc(&self, c: &[u64]) -> usize {
        let mut i = 0u64;
        for (x, m) in c.iter().zip(&self.inv) {
            i = i * m + x;
        }
        i as usize
    }
    fn add(&self, x: usize, y: usize) -> usize {
        let c: Vec<u64> = self.coords[x].iter().zip(&self.coords[y]).zip(&self.inv).map(|((a, b), m)| (a + b) % m).collect();
        self.enc(&c)
    }
    fn scal(&self, t: u64, x: usize) -> usize {
        let c: Vec<u64> = self.coords[x].iter().zip(&self.inv).map(|(a, m)| a * (t % m) % m).collect();
        self.enc(&c)
    }
    /// C9 (`C9List`, `exists_translate_fixed'`): gcd(v, n) = 1, M = {t prime to exp G : t ≡ q^f (mod exp G) for each
    /// prime q | n}; a translate of D is fixed by every t ∈ M.
    fn new(cs: &Case) -> Option<QSetup> {
        let n = cs.n();
        let qmax = std::env::var("XCHECK_QVMAX").ok().and_then(|s| s.parse().ok()).unwrap_or(RULE_Q_VMAX);
        let vmax = if cs.status == Status::None { RULE_Q_NONE_VMAX.min(qmax) } else { qmax };
        if n <= 0 || cs.v > vmax || gcd(cs.v, n as u64) != 1 {
            return None;
        }
        let inv = cs.g.invariants();
        let e = cs.g.exponent();
        let mut inm = vec![true; e as usize];
        for q in primes_of(n as u64) {
            let mut s = vec![false; e as usize];
            let mut x = 1 % e;
            while !s[x as usize] {
                s[x as usize] = true;
                x = x * (q % e) % e;
            }
            for i in 0..e as usize {
                inm[i] &= s[i];
            }
        }
        let mults: Vec<u64> =
            if e == 1 { vec![1] } else { (1..e).filter(|&t| inm[t as usize] && gcd(t, e) == 1).collect() };
        let v = cs.v as usize;
        let mut coords = Vec::with_capacity(v);
        for i in 0..v {
            let mut c = vec![0u64; inv.len()];
            let mut r = i as u64;
            for j in (0..inv.len()).rev() {
                c[j] = r % inv[j];
                r /= inv[j];
            }
            coords.push(c);
        }
        let mut q = QSetup { inv, coords, orbit: vec![usize::MAX; v], mults };
        for x in 0..v {
            if q.orbit[x] == usize::MAX {
                let ys: Vec<usize> = q.mults.iter().map(|&t| q.scal(t, x)).collect();
                for y in ys {
                    q.orbit[y] = x;
                }
            }
        }
        Some(q)
    }
    fn order(&self, g: usize) -> u64 {
        self.coords[g].iter().zip(&self.inv).fold(1, |acc, (&c, &m)| lcm(acc, m / gcd(c, m)))
    }
    /// Aut(G)-invariant key of g: per prime ℓ, the multiset of (ℓ, e_i, v_ℓ(x_i)) over the ℓ-coordinates. Equal keys
    /// give elements in one Aut(G)-orbit (permute equal factors, scale coordinates by units), and the multipliers
    /// commute with Aut(G), so one g per key suffices.
    fn key(&self, g: usize) -> Vec<(u64, u32, u32)> {
        let mut k = Vec::new();
        for (&c, &m) in self.coords[g].iter().zip(&self.inv) {
            for (p, e) in factor(m) {
                let pe = p.pow(e);
                let x = c % pe;
                let vx = if x == 0 { e } else { vp(x, p) };
                k.push((p, e, vx));
            }
        }
        k.sort();
        k
    }
    /// For P = ⟨g⟩ of order m: the M-orbits on the cosets of P, each (member count μ, class sizes of its
    /// representative coset; a class = the positions j < m whose c0 + j g lie in one M-orbit).
    fn coset_groups(&self, g: usize, m: u64) -> Vec<(u64, Vec<u64>)> {
        let v = self.coords.len();
        let mut coset = vec![usize::MAX; v];
        let mut reps = Vec::new();
        for x in 0..v {
            if coset[x] == usize::MAX {
                let id = reps.len();
                reps.push(x);
                let mut y = x;
                for _ in 0..m {
                    coset[y] = id;
                    y = self.add(y, g);
                }
            }
        }
        let mut cgroup = vec![usize::MAX; reps.len()];
        let mut out = Vec::new();
        for (id, &c0) in reps.iter().enumerate() {
            if cgroup[id] != usize::MAX {
                continue;
            }
            let mut mu = 0;
            for &t in &self.mults {
                let cid = coset[self.scal(t, c0)];
                if cgroup[cid] == usize::MAX {
                    cgroup[cid] = id;
                    mu += 1;
                }
            }
            let mut sizes: HashMap<usize, u64> = HashMap::new();
            let mut y = c0;
            for _ in 0..m {
                *sizes.entry(self.orbit[y]).or_insert(0) += 1;
                y = self.add(y, g);
            }
            out.push((mu, sizes.into_values().collect()));
        }
        out
    }
    /// One g of order > 1 per Aut-key.
    fn candidates(&self) -> Vec<(usize, u64)> {
        let mut seen = HashSet::new();
        let mut out = Vec::new();
        for g in 1..self.coords.len() {
            if seen.insert(self.key(g)) {
                out.push((g, self.order(g)));
            }
        }
        out
    }
}

/// C91 L0 (`RuleQ.mul_le_unforced`, `not_hasSDS_of_qRow`; P2 Prop ruleq): g of odd order m, U the unforced
/// elements (a coset is forced iff it is one class): m (m − 1) n ≤ U (m² − 1).
fn rule_c91l0(cs: &Case, _qs: &[Group], _ctx: &mut Ctx) -> Option<String> {
    let q = QSetup::new(cs)?;
    let n = cs.n() as u128;
    for (g, m) in q.candidates().into_iter().filter(|&(_, m)| m % 2 == 1) {
        let u: u64 = q.coset_groups(g, m).iter().filter(|(_, cl)| cl.len() > 1).map(|(mu, _)| mu * m).sum();
        if (m * (m - 1)) as u128 * n > u as u128 * (m * m - 1) as u128 {
            return Some(format!("g={:?} m={} U={} |M|={}", q.coords[g], m, u, q.mults.len()));
        }
    }
    None
}

/// The pairs (a, b) of plus and minus counts on classes of the given sizes, one sign (or 0) per class (Lean
/// `allowed`).
fn allowed(sizes: &[u64]) -> Vec<(u64, u64)> {
    let mut cur: HashSet<(u64, u64)> = HashSet::from([(0, 0)]);
    for &s in sizes {
        let mut nx = HashSet::new();
        for &(a, b) in &cur {
            nx.insert((a, b));
            nx.insert((a + s, b));
            nx.insert((a, b + s));
        }
        cur = nx;
    }
    cur.into_iter().collect()
}

/// Exact reachability of (A, B, T) by Σ μ (a, b, (a − b)²), one option per group (Lean `dpRun` with wide widths).
fn dp_reaches(groups: &[(u64, Vec<(u64, u64)>)], a_t: u64, b_t: u64, t_t: u64) -> bool {
    let w = (t_t as usize + 1).div_ceil(64);
    let bw = b_t as usize + 1;
    let rows = (a_t as usize + 1) * bw;
    let mut cur = vec![0u64; rows * w];
    cur[0] = 1;
    let tail = (t_t as usize + 1) % 64;
    for (mu, opts) in groups {
        let mut nx = vec![0u64; rows * w];
        for &(a, b) in opts {
            let (da, db) = (mu * a, mu * b);
            let dt = mu * a.abs_diff(b).pow(2);
            if da > a_t || db > b_t || dt > t_t {
                continue;
            }
            let (ws, bs) = ((dt / 64) as usize, (dt % 64) as u32);
            for ia in 0..=(a_t - da) as usize {
                for ib in 0..=(b_t - db) as usize {
                    let src = (ia * bw + ib) * w;
                    let dst = ((ia + da as usize) * bw + ib + db as usize) * w;
                    for i in 0..w {
                        let x = cur[src + i];
                        if x == 0 {
                            continue;
                        }
                        if i + ws < w {
                            nx[dst + i + ws] |= x << bs;
                        }
                        if bs > 0 && i + ws + 1 < w {
                            nx[dst + i + ws + 1] |= x >> (64 - bs);
                        }
                    }
                }
            }
        }
        if tail != 0 {
            let mask = (1u64 << tail) - 1;
            for r in 0..rows {
                nx[r * w + w - 1] &= mask;
            }
        }
        if nx.iter().all(|&x| x == 0) {
            return false;
        }
        cur = nx;
    }
    let r = (a_t as usize * bw + b_t as usize) * w;
    (cur[r + t_t as usize / 64] >> (t_t % 64)) & 1 == 1
}

/// C91 signed (`RuleQ.false_of_cert`, `not_hasSDS_of_signRow`): with s ≥ 0, A = (k + s)/2, B = (k − s)/2 and
/// T = n + m λ, the coset counts (a, b) of the groups cannot reach (A, B, T).
fn rule_c91s(cs: &Case, _qs: &[Group], _ctx: &mut Ctx) -> Option<String> {
    let q = QSetup::new(cs)?;
    let (k, s) = (cs.k, cs.s);
    if (k + s) % 2 != 0 {
        return None;
    }
    let (a_t, b_t) = (((k + s) / 2) as u64, ((k - s) / 2) as u64);
    for (g, m) in q.candidates() {
        let t = cs.n() + m as i64 * cs.lam;
        if t < 0 {
            continue;
        }
        let t_t = t as u64;
        if (a_t + 1) * (b_t + 1) * (t_t + 1) > RULE_Q_BOX_BITS {
            continue;
        }
        let groups: Vec<(u64, Vec<(u64, u64)>)> =
            q.coset_groups(g, m).into_iter().map(|(mu, cl)| (mu, allowed(&cl))).collect();
        if !dp_reaches(&groups, a_t, b_t, t_t) {
            return Some(format!("g={:?} m={} groups={} |M|={}", q.coords[g], m, groups.len(), q.mults.len()));
        }
    }
    None
}

/// Largest number of divisors of w for C72's subset check (2^(d(w) − 1) subsets).
const C72_MAX_DIVISORS: usize = 22;

/// C72 (`not_hasSDS_of_confineRow`, `ConfineCert`; P2 Thm confinement, Prop levels) on G = Z_m, m = p² w, p an odd
/// prime, gcd(p, 2w) = gcd(n, w) = 1, t = 1 + p w (t ≡ 1 mod pw, t ≢ 1 mod m) in the decomposition group of every
/// prime r | n at every level (r ≠ p: t ∈ ⟨r⟩ mod m, which implies every level; r = p: a = 2, e = 0), and the level
/// check: every S ∋ 1 of divisors of w with pw | n Σ_g (g ∈ S ? ℓ_g : −c_g) is all of them. Then
/// p (p − 1) n ≤ (m/p)(p² − 1).
fn rule_c72(cs: &Case, _qs: &[Group], _ctx: &mut Ctx) -> Option<String> {
    let n = cs.n();
    if n <= 0 || cs.g.invariants().len() != 1 {
        return None;
    }
    let (m, n) = (cs.v, n as u64);
    for (p, e) in factor(m) {
        if p == 2 || e != 2 {
            continue;
        }
        let w = m / (p * p);
        if gcd(p, 2 * w) != 1 || gcd(n, w) != 1 {
            continue;
        }
        if (m / p) as u128 * (p * p - 1) as u128 >= (p * (p - 1)) as u128 * n as u128 {
            continue;
        }
        let t = (1 + p * w) % m;
        if !primes_of(n).iter().filter(|&&r| r != p).all(|&r| in_cyclic(t, r, m)) {
            continue;
        }
        let ds = divisors(w);
        if ds.len() > C72_MAX_DIVISORS {
            continue;
        }
        let mut ell = vec![0i128; ds.len()];
        let mut cnt = vec![0i128; ds.len()];
        for u in 0..m {
            let g = gcd(u, w);
            let i = ds.binary_search(&g).unwrap();
            if u % p == 0 { cnt[i] += 1 } else { ell[i] += 1 }
        }
        let modulus = (p * w) as i128;
        let i1 = ds.binary_search(&1).unwrap();
        let full = (1u64 << ds.len()) - 1;
        let proper_passes = (0..=full).filter(|mask| mask >> i1 & 1 == 1 && *mask != full).any(|mask| {
            let sum: i128 = (0..ds.len()).map(|i| if mask >> i & 1 == 1 { ell[i] } else { -cnt[i] }).sum();
            (n as i128 * sum).rem_euclid(modulus) == 0
        });
        if !proper_passes {
            return Some(format!("p={} w={} t={}", p, w, t));
        }
    }
    None
}

const RULES: &[(&str, Rule)] = &[
    ("C5", rule_c5),
    ("C8", rule_c8),
    ("C13", rule_c13),
    ("C14", rule_c14),
    ("C21", rule_c21),
    ("C23", rule_c23),
    ("C27", rule_c27),
    ("C29", rule_c29),
    ("C32", rule_c32),
    ("C35", rule_c35),
    ("C59", rule_c59),
    ("C64", rule_c64),
    ("C72", rule_c72),
    ("C91L0", rule_c91l0),
    ("C91S", rule_c91s),
    ("C96", rule_c96),
];

// ---------------------------------------------------------------- parsers

fn parse_list(s: &str) -> Vec<u64> {
    s.trim_matches(|c| c == '[' || c == ']').split(',').filter(|x| !x.trim().is_empty()).map(|x| x.trim().parse().unwrap()).collect()
}

/// Gordon's JSON tables: (key, status) per entry, read line by line (`"KEY": {` then `"status": "X"`).
fn read_gordon(path: &str, prefix: &str) -> Vec<(String, String)> {
    let f = BufReader::new(fs::File::open(path).expect("open json"));
    let mut out = Vec::new();
    let mut key: Option<String> = None;
    for line in f.lines() {
        let line = line.unwrap();
        let t = line.trim();
        if t.starts_with(&format!("\"{}(", prefix)) && t.ends_with("{") {
            key = Some(t[1..t.rfind('"').unwrap()].to_string());
        } else if let Some(rest) = t.strip_prefix("\"status\": \"") {
            if let Some(k) = key.take() {
                out.push((k, rest[..rest.find('"').unwrap()].to_string()));
            }
        }
    }
    out
}

/// DS(v,k,λ,[m..]) -> (v, k, λ, orders).
fn parse_ds_key(key: &str) -> (u64, i64, i64, Vec<u64>) {
    let inner = &key[3..key.len() - 1];
    let b = inner.find('[').unwrap();
    let nums: Vec<i64> = inner[..b].split(',').filter(|x| !x.is_empty()).map(|x| x.parse().unwrap()).collect();
    (nums[0] as u64, nums[1], nums[2], parse_list(&inner[b..]))
}

fn ds_cases(path: &str) -> (Vec<Case>, BTreeMap<String, usize>) {
    let mut out = Vec::new();
    let mut counts = BTreeMap::new();
    for (key, st) in read_gordon(path, "DS") {
        *counts.entry(st.clone()).or_insert(0) += 1;
        let status = match st.as_str() {
            "All" | "Yes" => Status::Exists,
            "Open" => Status::Open,
            _ => Status::None,
        };
        let (v, k, lam, ms) = parse_ds_key(&key);
        let g = Group::from_cyclic(&ms);
        assert_eq!(g.order(), v, "{}", key);
        match Case::new(key.clone(), k, lam, g, status) {
            Some(c) => out.push(c),
            None => eprintln!("DS key without integer s: {}", key),
        }
    }
    (out, counts)
}

/// The fold: DS on Z_2 × H with parameters (v, k, λ) -> SDS(v/2, k − λ, 0) on H. A key exists if a listed DS
/// behind it exists, else it is open if an open DS is behind it. Also returns key -> the DS keys behind it.
fn fold_cases(ds: &[Case]) -> (Vec<Case>, HashMap<String, Vec<String>>) {
    let mut best: BTreeMap<String, (Status, Case)> = BTreeMap::new();
    let mut behind: HashMap<String, Vec<String>> = HashMap::new();
    for c in ds.iter().filter(|c| c.status != Status::None) {
        let Some(h) = c.g.drop_z2() else { continue };
        let key = format!("SDS({},{},0,{})", c.v / 2, c.n(), h.label());
        let Some(f) = Case::new(key.clone(), c.n(), 0, h, c.status) else {
            eprintln!("fold without integer s: {} from {}", key, c.key);
            continue;
        };
        behind.entry(key.clone()).or_default().push(c.key.clone());
        let e = best.entry(key).or_insert((c.status, f));
        if c.status < e.0 {
            e.0 = c.status;
            e.1.status = c.status;
        }
    }
    (best.into_values().map(|(_, c)| c).collect(), behind)
}

fn cw_cases(path: &str) -> Vec<Case> {
    let raw = read_gordon(path, "CW");
    let mut st: HashMap<(u64, u64), String> = HashMap::new();
    for (key, s) in &raw {
        let xs = parse_list(&key[3..key.len() - 1]);
        st.insert((xs[0], xs[1]), s.clone());
    }
    let mut out = Vec::new();
    for (key, s) in &raw {
        let xs = parse_list(&key[3..key.len() - 1]);
        let (n, w) = (xs[0], xs[1]);
        let proper_div_exists = divisors(n)
            .into_iter()
            .any(|d| d < n && matches!(st.get(&(d, w)).map(|x| x.as_str()), Some("All") | Some("Yes")));
        let status = match s.as_str() {
            "All" | "Yes" => Status::Exists,
            "Open" => Status::Open,
            _ if proper_div_exists => Status::Exists,
            _ => Status::None,
        };
        let c = Case::new(key.clone(), (w * w) as i64, 0, Group::from_cyclic(&[n]), status).expect("CW s");
        out.push(c);
    }
    out
}

/// Arasu–Hollon Table 14 as transcribed (G, n, k, mark): Y/+/K exists, ./N none, blank on a non-cyclic group open
/// (blank cyclic cells are settled by Gordon's CW table; 11 of the open ones are Tan's Table 4).
fn ah_cases(path: &str) -> Vec<Case> {
    let f = BufReader::new(fs::File::open(path).expect("open ah"));
    let mut out = Vec::new();
    for line in f.lines().skip(1) {
        let line = line.unwrap();
        let cols: Vec<&str> = line.split('\t').collect();
        let ms = parse_list(cols[0]);
        let k: i64 = cols[2].parse().unwrap();
        let g = Group::from_cyclic(&ms);
        let status = match cols[3].trim() {
            "Y" | "+" | "K" => Status::Exists,
            "" if g.invariants().len() > 1 => Status::Open,
            _ => Status::None,
        };
        if k as u64 > g.order() {
            continue; // the table prints cells with k > |G| too
        }
        let key = format!("AH-[{}]-{}", cols[0], k);
        if let Some(c) = Case::new(key, k, 0, g, status) {
            out.push(c);
        }
    }
    out
}

// ---------------------------------------------------------------- driver

fn run(cases: &[Case], threads: usize) -> Vec<(usize, &'static str, String)> {
    let next = AtomicUsize::new(0);
    let res = Mutex::new(Vec::new());
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| {
                let mut ctx = Ctx { sc: HashMap::new() };
                let mut local = Vec::new();
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    if i >= cases.len() {
                        break;
                    }
                    let cs = &cases[i];
                    let qs = cs.g.quotients();
                    for &(name, rule) in RULES {
                        if let Some(w) = rule(cs, &qs, &mut ctx) {
                            local.push((i, name, w));
                        }
                    }
                }
                res.lock().unwrap().extend(local);
            });
        }
    });
    let mut r = res.into_inner().unwrap();
    r.sort();
    r
}

fn write_target(out_dir: &str, name: &str, cases: &[Case], threads: usize, note: &str) {
    let t0 = std::time::Instant::now();
    // env XCHECK_ONLY: a file of keys, one per line; only those cases run
    let only: Option<Vec<Case>> = std::env::var("XCHECK_ONLY").ok().map(|p| {
        let keys: HashSet<String> = fs::read_to_string(p).unwrap().lines().map(|l| l.trim().to_string()).collect();
        cases.iter().filter(|c| keys.contains(&c.key)).cloned().collect()
    });
    let cases: &[Case] = only.as_deref().unwrap_or(cases);
    let hits = run(cases, threads);
    let mut f = fs::File::create(format!("{}/{}.tsv", out_dir, name)).unwrap();
    writeln!(f, "key\tstatus\trule\twitness").unwrap();
    let mut by: BTreeMap<(&str, Status), usize> = BTreeMap::new();
    let mut hit_cases: BTreeMap<Status, HashSet<usize>> = BTreeMap::new();
    for (i, r, w) in &hits {
        writeln!(f, "{}\t{}\t{}\t{}", cases[*i].key, cases[*i].status.name(), r, w).unwrap();
        *by.entry((r, cases[*i].status)).or_insert(0) += 1;
        hit_cases.entry(cases[*i].status).or_default().insert(*i);
    }
    let mut s = fs::File::create(format!("{}/{}_summary.txt", out_dir, name)).unwrap();
    let mut tot: BTreeMap<Status, usize> = BTreeMap::new();
    for c in cases {
        *tot.entry(c.status).or_insert(0) += 1;
    }
    writeln!(s, "{} {}; {:.1}s, {} threads", name, note, t0.elapsed().as_secs_f64(), threads).unwrap();
    for (st, n) in &tot {
        writeln!(s, "cases {}: {}, hit by some rule: {}", st.name(), n, hit_cases.get(st).map_or(0, |h| h.len())).unwrap();
    }
    for ((r, st), n) in &by {
        writeln!(s, "{:6} {:6} {}", r, st.name(), n).unwrap();
    }
    eprintln!("{} done in {:.1}s", name, t0.elapsed().as_secs_f64());
}

fn selftest() {
    // number theory
    assert!(self_conj(5, 26, &mut HashMap::new())); // 5^2 = 25 ≡ −1
    assert!(!self_conj(5, 104, &mut HashMap::new()));
    assert!(self_conj(3, 34, &mut HashMap::new()));
    assert!(in_cyclic(2, 3, 7) && in_cyclic(2, 3, 5) && !in_cyclic(3, 2, 7)); // ⟨3⟩ mod 7 = all units; 3^3 = 27 ≡ 2 mod 5
    assert!(in_cyclic(2, 2, 7)); // trivial
    assert_eq!(mult_order(2, 7), 3);
    assert_eq!(Group::from_cyclic(&[3, 5, 5]).label(), "[5,15]");
    assert_eq!(Group::from_cyclic(&[2, 2, 104]).quotients().len(), 20); // (3,1,1) at 2: 10 sub-partitions; (1) at 13: 2
    // the hand-checked case
    let c = Case::new("DS(416,166,66,[2,2,104])".into(), 166, 66, Group::from_cyclic(&[2, 2, 104]), Status::Open).unwrap();
    let qs = c.g.quotients();
    let mut ctx = Ctx { sc: HashMap::new() };
    let w = rule_c13(&c, &qs, &mut ctx);
    eprintln!("selftest DS(416,166,66,[2,2,104]) C13: {:?}; C14: {:?}", w, rule_c14(&c, &qs, &mut ctx));
    assert!(w.is_some());
    // Paley-type existing sets must survive every rule
    for (v, k, lam, ms) in [(11u64, 5i64, 2i64, vec![11u64]), (16, 6, 2, vec![2, 2, 2, 2]), (16, 6, 2, vec![4, 4]), (64, 28, 12, vec![8, 8])] {
        let c = Case::new(format!("DS({},{},{})", v, k, lam), k, lam, Group::from_cyclic(&ms), Status::Exists).unwrap();
        let qs = c.g.quotients();
        for &(name, rule) in RULES {
            assert!(rule(&c, &qs, &mut ctx).is_none(), "{} fires on {}", name, c.key);
        }
    }
    eprintln!("selftest ok");
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() < 6 {
        eprintln!("usage: xcheck_tables <ds.json> <cwm.json> <ah_table.tsv> <out_dir> <threads> [targets]");
        std::process::exit(2);
    }
    let threads: usize = a[5].parse().unwrap();
    let targets: Vec<String> =
        a.get(6).map(|s| s.split(',').map(|x| x.to_string()).collect()).unwrap_or(vec!["selftest".into(), "t1".into(), "t2".into(), "t4".into(), "t5".into()]);
    fs::create_dir_all(&a[4]).unwrap();
    if targets.iter().any(|t| t == "selftest") {
        selftest();
    }
    if targets.iter().any(|t| t == "t1") {
        let cs = ah_cases(&a[3]);
        write_target(&a[4], "t1", &cs, threads, "Arasu-Hollon Table 14 (TSV transcription), blanks on non-cyclic groups open");
    }
    if targets.iter().any(|t| t == "t2") {
        let cs = cw_cases(&a[2]);
        write_target(&a[4], "t2", &cs, threads, "Gordon CW table; No with a CW on a proper divisor counts as exists");
    }
    let need_ds = targets.iter().any(|t| t.starts_with("t4") || t == "t5");
    if need_ds {
        let (ds, counts) = ds_cases(&a[1]);
        eprintln!("ds.json: {} entries {:?}", ds.len(), counts);
        if targets.iter().any(|t| t == "t5") {
            let (fold, behind) = fold_cases(&ds);
            let mut f = fs::File::create(format!("{}/t5_fold_map.tsv", a[4])).unwrap();
            for c in &fold {
                writeln!(f, "{}\t{}\t{}", c.key, c.status.name(), behind[&c.key].join(" ")).unwrap();
            }
            let cs: Vec<Case> = fold.into_iter().filter(|c| c.status != Status::None).collect();
            write_target(&a[4], "t5", &cs, threads, "DS table folded to SDS(v/2, n, 0) on H, G = Z2 x H");
        }
        if targets.iter().any(|t| t == "t4") {
            // exists + open, and the No rows with v ≤ 3000 as known-none controls
            let cs: Vec<Case> = ds.into_iter().filter(|c| c.status != Status::None || c.v <= 3000).collect();
            write_target(&a[4], "t4", &cs, threads, "Gordon DS table: exists + open (all v) + No with v <= 3000");
        }
    }
}
