// xsearch <file>: the depth-first search of xrow.py (brief 4, own code), for speed. Exact: 64-bit integers only.
// Input (whitespace-separated integers):
//   v k first_only tests max_seconds nc mark     (mark = 1: also print, per class, the candidates used by some leaf)
//   per class p: w N, then N*w contributions (row j = contribution of candidate j at the w cosets of its cyclic stage),
//     nsub, then nsub times: q, w indices into class q's contribution vector (the classes inside <chi_p>, all q < p),
//     nchk, then nchk times: size nparts, then nparts times: q, `size` indices (a non-cyclic subgroup completing at p).
// Output: "status complete|cut|found nodes N count C" and up to 100 lines "sol j_0 .. j_{nc-1}".
use std::collections::HashMap;
use std::io::Read;
use std::time::Instant;

struct Class {
    w: usize,
    co: Vec<i64>,
    sub: Vec<(usize, Vec<usize>)>,
    chk: Vec<(usize, Vec<(usize, Vec<usize>)>)>,
    sig: HashMap<Vec<i64>, Vec<u32>>,
}

struct Search {
    v: i64,
    k: i64,
    first: bool,
    tests: bool,
    mark: bool,
    used: Vec<Vec<bool>>,
    cls: Vec<Class>,
    chosen: Vec<usize>,
    nodes: u64,
    count: u64,
    sols: Vec<Vec<usize>>,
    t0: Instant,
    max_seconds: f64,
    cut: bool,
    stop: bool,
}

impl Search {
    // tot[c] = size * (sum of D over coset c of a subgroup of index `size` in the dual sense): fibre f = v / size
    fn ok_sums(&self, tot: &[i64], size: usize) -> bool {
        let sz = size as i64;
        for &t in tot {
            if t.rem_euclid(sz) != 0 {
                return false;
            }
        }
        if !self.tests && sz != self.v {
            return true;
        }
        let f = self.v / sz;
        let mut sum_abs: i64 = 0;
        let mut room: i64 = 0;
        for &t in tot {
            let q = (t / sz).abs();
            if q > f {
                return false;
            }
            sum_abs += q;
            room += 2 * ((f - q) / 2);
        }
        sum_abs <= self.k && (self.k - sum_abs) % 2 == 0 && room >= self.k - sum_abs
    }

    fn rec(&mut self, p: usize) {
        if self.cut || self.stop {
            return;
        }
        if p == self.cls.len() {
            self.count += 1;
            if self.mark {
                for p in 0..self.cls.len() {
                    self.used[p][self.chosen[p]] = true;
                }
            }
            if self.sols.len() < 100 {
                self.sols.push(self.chosen.clone());
            }
            if self.first {
                self.stop = true;
            }
            return;
        }
        let w = self.cls[p].w;
        let mut base = vec![0i64; w];
        for (q, idx) in &self.cls[p].sub {
            let c = &self.cls[*q];
            let row = self.chosen[*q] * c.w;
            for e in 0..w {
                base[e] += c.co[row + idx[e]];
            }
        }
        let key: Vec<i64> = base.iter().map(|&b| (-b).rem_euclid(w as i64)).collect();
        let cands: Vec<u32> = match self.cls[p].sig.get(&key) {
            Some(list) => list.clone(),
            None => return,
        };
        let mut tot = vec![0i64; w];
        for j in cands {
            let j = j as usize;
            self.nodes += 1;
            if self.nodes & 0xffff == 0 && self.t0.elapsed().as_secs_f64() > self.max_seconds {
                self.cut = true;
                return;
            }
            for e in 0..w {
                tot[e] = base[e] + self.cls[p].co[j * w + e];
            }
            if !self.ok_sums(&tot, w) {
                continue;
            }
            self.chosen[p] = j;
            let mut good = true;
            for ci in 0..self.cls[p].chk.len() {
                let size = self.cls[p].chk[ci].0;
                let mut t2 = vec![0i64; size];
                for (q, idx) in &self.cls[p].chk[ci].1 {
                    let c = &self.cls[*q];
                    let row = self.chosen[*q] * c.w;
                    for e in 0..size {
                        t2[e] += c.co[row + idx[e]];
                    }
                }
                if !self.ok_sums(&t2, size) {
                    good = false;
                    break;
                }
            }
            if good {
                self.rec(p + 1);
                if self.cut || self.stop {
                    return;
                }
            }
        }
    }
}

fn main() {
    let path = std::env::args().nth(1).expect("input file");
    let mut text = String::new();
    std::fs::File::open(&path).expect("open").read_to_string(&mut text).expect("read");
    let mut it = text.split_ascii_whitespace().map(|t| t.parse::<i64>().expect("integer"));
    let mut next = || it.next().expect("truncated input");
    let v = next();
    let k = next();
    let first = next() != 0;
    let tests = next() != 0;
    let max_seconds = next() as f64;
    let nc = next() as usize;
    let mark = next() != 0;
    let mut cls = Vec::with_capacity(nc);
    for _ in 0..nc {
        let w = next() as usize;
        let n = next() as usize;
        let co: Vec<i64> = (0..n * w).map(|_| next()).collect();
        let nsub = next() as usize;
        let mut sub = Vec::with_capacity(nsub);
        for _ in 0..nsub {
            let q = next() as usize;
            let idx: Vec<usize> = (0..w).map(|_| next() as usize).collect();
            sub.push((q, idx));
        }
        let nchk = next() as usize;
        let mut chk = Vec::with_capacity(nchk);
        for _ in 0..nchk {
            let size = next() as usize;
            let nparts = next() as usize;
            let mut parts = Vec::with_capacity(nparts);
            for _ in 0..nparts {
                let q = next() as usize;
                let idx: Vec<usize> = (0..size).map(|_| next() as usize).collect();
                parts.push((q, idx));
            }
            chk.push((size, parts));
        }
        let mut sig: HashMap<Vec<i64>, Vec<u32>> = HashMap::new();
        for j in 0..n {
            let key: Vec<i64> = (0..w).map(|e| co[j * w + e].rem_euclid(w as i64)).collect();
            sig.entry(key).or_default().push(j as u32);
        }
        cls.push(Class { w, co, sub, chk, sig });
    }
    let used: Vec<Vec<bool>> = cls.iter().map(|c: &Class| vec![false; c.co.len() / c.w]).collect();
    let mut s = Search { v, k, first, tests, mark, used, chosen: vec![0; nc], cls, nodes: 0, count: 0, sols: vec![], t0: Instant::now(), max_seconds, cut: false, stop: false };
    s.rec(0);
    let status = if s.cut { "cut" } else if s.stop { "found" } else { "complete" };
    println!("status {} nodes {} count {}", status, s.nodes, s.count);
    if s.mark {
        for p in 0..s.cls.len() {
            let line: Vec<String> = (0..s.used[p].len()).filter(|&j| s.used[p][j]).map(|j| j.to_string()).collect();
            println!("used {} {}", p, line.join(" "));
        }
    }
    for sol in &s.sols {
        let line: Vec<String> = sol.iter().map(|x| x.to_string()).collect();
        println!("sol {}", line.join(" "));
    }
}
