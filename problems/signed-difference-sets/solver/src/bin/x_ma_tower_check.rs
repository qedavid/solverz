//! Exploration (P16): an independent check of `x_ma_tower`. On H = C_{p^j} × K it enumerates every integer Y with
//! |Y| ≤ c meeting C3 (sum ±s, square sum, autocorrelation λc), Ma's congruence Y_t(h + u_t) ≡ Y_t(h) (mod p^b) on every
//! level H_t (coset sums computed from Y) and the marking bounds (Σ|Y| ≤ k, same parity, k ≤ Σ largest count). No tower
//! logic: only the definitions. Usage: `x_ma_tower_check <instances.csv> <max_nodes> <spec file>`; spec lines
//! `id p j si d1,d2,…` (as x_ma_tower prints them). Prints `id NONE nodes` | `id FOUND` | `id CUT`.

use signed_difference_sets::instances::read;
use std::collections::HashMap;

struct S {
    p: usize,
    pb: i64,
    j: u32,
    ko: usize,
    kadd: Vec<Vec<usize>>,
    c: i64,
    k: i64,
    s: i64,
    q: i64,
    target: i64,
    n: usize,
    y: Vec<i64>,
    nodes: u64,
    max_nodes: u64,
}

impl S {
    /// Index of (x, κ) at level 0: x·|K| + κ, x ∈ [0, p^j).
    fn add(&self, a: usize, b: usize) -> usize {
        let pj = self.p.pow(self.j);
        let (xa, ka, xb, kb) = (a / self.ko, a % self.ko, b / self.ko, b % self.ko);
        ((xa + xb) % pj) * self.ko + self.kadd[ka][kb]
    }

    fn leaf(&self) -> bool {
        let y = &self.y;
        let abs: i64 = y.iter().map(|v| v.abs()).sum();
        let top: i64 = y.iter().map(|v| if (self.c - v).rem_euclid(2) == 0 { self.c } else { self.c - 1 }).sum();
        if abs > self.k || (self.k - abs) % 2 != 0 || self.k > top {
            return false;
        }
        for g in 1..self.n {
            let t: i64 = (0..self.n).map(|x| y[x] * y[self.add(x, g)]).sum();
            if t != self.target {
                return false;
            }
        }
        // Ma's congruence on every level.
        let mut cur = y.clone();
        for t in 0..self.j {
            let m = self.p.pow(self.j - t - 1);
            let mut up = vec![0i64; m * self.ko];
            for x in 0..m * self.p {
                for kap in 0..self.ko {
                    let v = cur[x * self.ko + kap];
                    up[(x % m) * self.ko + kap] += v;
                    if (v - cur[(x % m) * self.ko + kap]) % self.pb != 0 {
                        return false;
                    }
                }
            }
            cur = up;
        }
        true
    }

    fn go(&mut self, i: usize, sum: i64, sq: i64) -> bool {
        self.nodes += 1;
        if self.nodes > self.max_nodes {
            return true;
        }
        if i == self.n {
            return sum == self.s && sq == self.q && self.leaf();
        }
        let rem = (self.n - i) as i64;
        let (ls, lq) = (self.s - sum, self.q - sq);
        if lq < 0 || ls * ls > rem * lq || ls.abs() > rem * self.c {
            return false;
        }
        // Level-0 congruence with the first element of the coset (x mod p^(j−1), κ), already set when x ≥ p^(j−1).
        let m0 = self.p.pow(self.j - 1) * self.ko;
        let base = if i >= m0 { Some(self.y[i % m0]) } else { None };
        for x in -self.c..=self.c {
            if x * x > lq {
                continue;
            }
            if let Some(b0) = base {
                if (x - b0) % self.pb != 0 {
                    continue;
                }
            }
            self.y[i] = x;
            if self.go(i + 1, sum + x, sq + x * x) {
                return true;
            }
        }
        self.y[i] = 0;
        false
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let all: HashMap<String, _> = read(&args[0]).into_iter().map(|i| (i.id.clone(), i)).collect();
    let max_nodes: u64 = args[1].parse().unwrap();
    for line in std::fs::read_to_string(&args[2]).unwrap().lines() {
        let t: Vec<&str> = line.split_whitespace().collect();
        if t.len() < 5 {
            continue;
        }
        let inst = &all[t[0]];
        let p: usize = t[1].parse().unwrap();
        let j: u32 = t[2].parse().unwrap();
        let d: Vec<usize> = t[4].split(',').map(|x| x.parse().unwrap()).collect();
        let kshape: Vec<usize> = d.iter().copied().filter(|&x| x > 1).collect();
        let ko: usize = kshape.iter().product();
        // K's addition in mixed radix (first factor most significant), written out directly.
        let coords = |mut x: usize| {
            let mut c = vec![0; kshape.len()];
            for (i, &m) in kshape.iter().enumerate().rev() {
                c[i] = x % m;
                x /= m;
            }
            c
        };
        let kadd: Vec<Vec<usize>> = (0..ko)
            .map(|a| {
                (0..ko)
                    .map(|b| {
                        let (ca, cb) = (coords(a), coords(b));
                        ca.iter().zip(cb.iter()).zip(kshape.iter()).fold(0, |acc, ((x, y), m)| acc * m + (x + y) % m)
                    })
                    .collect()
            })
            .collect();
        let (v, k, lam) = (inst.v as i64, inst.k as i64, inst.lam);
        let n = k - lam;
        let mut e = 0;
        let mut nn = n;
        while nn % p as i64 == 0 {
            nn /= p as i64;
            e += 1;
        }
        let b = e / 2;
        let h = p.pow(j) * ko;
        let c = v / h as i64;
        let total = k + lam * (v - 1);
        let s = (total as f64).sqrt().round() as i64;
        let mut st = S {
            p,
            pb: (p as i64).pow(b),
            j,
            ko,
            kadd,
            c,
            k,
            s,
            q: k + lam * (c - 1),
            target: lam * c,
            n: h,
            y: vec![0; h],
            nodes: 0,
            max_nodes,
        };
        let t0 = std::time::Instant::now();
        let found = st.go(0, 0, 0);
        let verdict = if st.nodes > max_nodes { "CUT" } else if found { "FOUND" } else { "NONE" };
        println!("{} {} H={} c={} b={} {} {} {:.1}s", t[0], inst.key, h, c, b, verdict, st.nodes, t0.elapsed().as_secs_f64());
    }
}
