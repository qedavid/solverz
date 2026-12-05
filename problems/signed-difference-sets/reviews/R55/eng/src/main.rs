//! O4's orbit search on the complement form (independent of transfer B's packsearch).
//! D in {0,+-1}^G constant on given orbits; X = 1 - D in {0 (plus), 1 (zero), 2 (minus)}.
//! D is an SDS (v,k,lam) with sum s >= 0 iff |minus| = m, |zero| = z and for every g != 0:
//! sum_x X(x) X(x+g) = mu = v - 2s + lam. Phase 1 picks minus orbits, phase 2 zero orbits; every partial count
//! only grows, so a count above mu prunes. Input file:
//!   line 1: shape (comma separated)    line 2: m z mu    line 3: mode (first|all) cap_seconds
//!   line 4: forced zero element index or -1
//!   then one orbit per line: element indices (mixed radix, last factor fastest).
use std::io::Read;
use std::time::Instant;

const PLUS: u8 = 0;
const ZERO: u8 = 1;
const MINUS: u8 = 2;

struct Search {
    v: usize,
    diff: Vec<u32>, // diff[a*v+b] = a - b
    orbits: Vec<Vec<u32>>,
    mu: i32,
    cnt: Vec<i32>,
    placed: Vec<(u32, i32)>,
    val: Vec<u8>,
    reach_m: Vec<Vec<bool>>,
    reach_z: Vec<Vec<bool>>,
    nodes: u64,
    sols: u64,
    first: bool,
    cap: f64,
    t0: Instant,
    cut: bool,
    found: Option<Vec<u8>>,
    forced_zero_orbit: Option<usize>,
}

impl Search {
    fn add_elem(&mut self, a: u32, x: i32) -> bool {
        let mut ok = true;
        let v = self.v;
        for i in 0..self.placed.len() {
            let (b, xb) = self.placed[i];
            let w = x * xb;
            let d1 = self.diff[a as usize * v + b as usize] as usize;
            let d2 = self.diff[b as usize * v + a as usize] as usize;
            self.cnt[d1] += w;
            self.cnt[d2] += w;
            if self.cnt[d1] > self.mu || self.cnt[d2] > self.mu {
                ok = false;
            }
        }
        self.placed.push((a, x));
        ok
    }
    fn remove_last(&mut self) {
        let (a, x) = self.placed.pop().unwrap();
        let v = self.v;
        for i in 0..self.placed.len() {
            let (b, xb) = self.placed[i];
            let w = x * xb;
            self.cnt[self.diff[a as usize * v + b as usize] as usize] -= w;
            self.cnt[self.diff[b as usize * v + a as usize] as usize] -= w;
        }
    }
    fn place_orbit(&mut self, o: usize, x: i32) -> bool {
        let n = self.orbits[o].len();
        for j in 0..n {
            let a = self.orbits[o][j];
            if !self.add_elem(a, x) {
                for _ in 0..=j {
                    self.remove_last();
                }
                return false;
            }
        }
        true
    }
    fn unplace_orbit(&mut self, o: usize) {
        for _ in 0..self.orbits[o].len() {
            self.remove_last();
        }
    }
    fn timeout(&mut self) -> bool {
        if self.nodes & 0xfff == 0 && self.t0.elapsed().as_secs_f64() > self.cap {
            self.cut = true;
        }
        self.cut
    }
    fn done(&self) -> bool {
        self.cut || (self.first && self.sols > 0)
    }
    fn phase1(&mut self, i: usize, mrem: usize, zrem: usize) {
        if self.done() {
            return;
        }
        if mrem == 0 {
            self.phase2(0, zrem);
            return;
        }
        if i == self.orbits.len() || !self.reach_m[i][mrem] {
            return;
        }
        self.nodes += 1;
        if self.timeout() {
            return;
        }
        let sz = self.orbits[i].len();
        if sz <= mrem && Some(i) != self.forced_zero_orbit && self.reach_m[i + 1][mrem - sz] {
            if self.place_orbit(i, 2) {
                self.val[i] = MINUS;
                self.phase1(i + 1, mrem - sz, zrem);
                self.val[i] = PLUS;
                self.unplace_orbit(i);
            }
        }
        if self.reach_m[i + 1][mrem] {
            self.phase1(i + 1, mrem, zrem);
        }
    }
    fn phase2(&mut self, i: usize, zrem: usize) {
        if self.done() {
            return;
        }
        if zrem == 0 {
            if let Some(f) = self.forced_zero_orbit {
                if self.val[f] != ZERO {
                    return;
                }
            }
            self.nodes += 1;
            if (1..self.v).all(|g| self.cnt[g] == self.mu) {
                self.sols += 1;
                if self.found.is_none() {
                    self.found = Some(self.val.clone());
                }
            }
            return;
        }
        if i == self.orbits.len() {
            return;
        }
        self.nodes += 1;
        if self.timeout() {
            return;
        }
        let sz = self.orbits[i].len();
        if self.val[i] == PLUS && sz <= zrem && self.zreach(i + 1, zrem - sz) {
            if self.place_orbit(i, 1) {
                self.val[i] = ZERO;
                self.phase2(i + 1, zrem - sz);
                self.val[i] = PLUS;
                self.unplace_orbit(i);
            }
        }
        if Some(i) == self.forced_zero_orbit {
            return;
        }
        if self.zreach(i + 1, zrem) {
            self.phase2(i + 1, zrem);
        }
    }
    fn zreach(&self, i: usize, zrem: usize) -> bool {
        if zrem == 0 {
            return true;
        }
        if !self.reach_z[i][zrem] {
            return false;
        }
        let mut r = vec![false; zrem + 1];
        r[0] = true;
        for o in i..self.orbits.len() {
            if self.val[o] != PLUS {
                continue;
            }
            let s = self.orbits[o].len();
            if s > zrem {
                continue;
            }
            for t in (s..=zrem).rev() {
                if r[t - s] {
                    r[t] = true;
                }
            }
            if r[zrem] {
                return true;
            }
        }
        r[zrem]
    }
}

fn reach_table(orbits: &[Vec<u32>], cap: usize) -> Vec<Vec<bool>> {
    let n = orbits.len();
    let mut t = vec![vec![false; cap + 1]; n + 1];
    t[n][0] = true;
    for i in (0..n).rev() {
        let s = orbits[i].len();
        for c in 0..=cap {
            t[i][c] = t[i + 1][c] || (s <= c && t[i + 1][c - s]);
        }
    }
    t
}

fn main() {
    let path = std::env::args().nth(1).expect("input file");
    let mut txt = String::new();
    std::fs::File::open(&path).unwrap().read_to_string(&mut txt).unwrap();
    let mut lines = txt.lines();
    let shape: Vec<usize> = lines.next().unwrap().split(',').map(|x| x.trim().parse().unwrap()).collect();
    let mzm: Vec<i64> = lines.next().unwrap().split_whitespace().map(|x| x.parse().unwrap()).collect();
    let (m, z, mu) = (mzm[0] as usize, mzm[1] as usize, mzm[2] as i32);
    let md: Vec<String> = lines.next().unwrap().split_whitespace().map(|x| x.to_string()).collect();
    let first = md[0] == "first";
    let cap: f64 = md[1].parse().unwrap();
    let fz: i64 = lines.next().unwrap().trim().parse().unwrap();
    let mut orbits: Vec<Vec<u32>> = Vec::new();
    for l in lines {
        let l = l.trim();
        if l.is_empty() {
            continue;
        }
        orbits.push(l.split_whitespace().map(|x| x.parse().unwrap()).collect());
    }
    let v: usize = shape.iter().product();
    let mut seen = vec![0u8; v];
    for o in &orbits {
        for &a in o {
            seen[a as usize] += 1;
        }
    }
    assert!(seen.iter().all(|&c| c == 1), "orbits must partition G");
    let r = shape.len();
    let coords: Vec<Vec<usize>> = (0..v)
        .map(|mut i| {
            let mut c = vec![0; r];
            for j in (0..r).rev() {
                c[j] = i % shape[j];
                i /= shape[j];
            }
            c
        })
        .collect();
    let mut diff = vec![0u32; v * v];
    for a in 0..v {
        for b in 0..v {
            let mut i = 0usize;
            for j in 0..r {
                i = i * shape[j] + (coords[a][j] + shape[j] - coords[b][j]) % shape[j];
            }
            diff[a * v + b] = i as u32;
        }
    }
    let forced_zero_orbit = if fz >= 0 { orbits.iter().position(|o| o.contains(&(fz as u32))) } else { None };
    let reach_m = reach_table(&orbits, m);
    let reach_z = reach_table(&orbits, z);
    let n_orb = orbits.len();
    let mut s = Search {
        v,
        diff,
        orbits,
        mu,
        cnt: vec![0; v],
        placed: Vec::new(),
        val: vec![PLUS; n_orb],
        reach_m,
        reach_z,
        nodes: 0,
        sols: 0,
        first,
        cap,
        t0: Instant::now(),
        cut: false,
        found: None,
        forced_zero_orbit,
    };
    s.phase1(0, m, z);
    let secs = s.t0.elapsed().as_secs_f64();
    let verdict = if s.sols > 0 && !(s.cut && !first) { "set" } else if s.sols > 0 { "set(cut)" } else if s.cut { "cut" } else { "none" };
    println!("RESULT {} nodes={} sols={} secs={:.2} orbits={} m={} z={} mu={}", verdict, s.nodes, s.sols, secs, n_orb, m, z, mu);
    if let Some(f) = s.found {
        let mut d = vec!['+'; v];
        for (o, &x) in f.iter().enumerate() {
            for &a in &s.orbits[o] {
                d[a as usize] = match x {
                    ZERO => '0',
                    MINUS => '-',
                    _ => '+',
                };
            }
        }
        println!("SET {}", d.iter().collect::<String>());
    }
}
