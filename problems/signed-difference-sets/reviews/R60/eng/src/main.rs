//! H92 refuter: independent exhaustive lift search (no code shared with O2).
//! Find an M-invariant integer vector y on H~ = prod Z_shape with |y| <= ct, prescribed fibre sums for each given
//! contraction map, sum y^2 = sq, sum_x y(x) y(x+g) = tg for all g != 0, sum |y| <= k with k - sum |y| even.
//! Optional env CAP=1: also k <= sum_x cap(y(x)), cap(y) = ct if ct - y even else ct - 1 (coset nonzero-count parity).
//! Job line: id;label;shape;ct;sq;tg;k;orb;nmaps;fib_1;sums_1;...;fib_m;sums_m (lists comma-separated).
//! Usage: rlcheck <jobs> <max_nodes> <out>. Output: id, label, FOUND|NONE|CUT, nodes, secs, vector (tab-separated).
use std::io::{BufRead, Write};

struct Job { id: String, label: String, shape: Vec<usize>, ct: i64, sq: i64, tg: i64, k: i64, orb: Vec<usize>,
             maps: Vec<(Vec<usize>, Vec<i64>)> }

fn list(s: &str) -> Vec<i64> { s.split(',').filter(|x| !x.trim().is_empty()).map(|x| x.trim().parse().unwrap()).collect() }

fn parse(line: &str) -> Job {
    let a: Vec<&str> = line.trim().split(';').collect();
    let nm: usize = a[8].parse().unwrap();
    let mut maps = Vec::new();
    for m in 0..nm {
        let f: Vec<usize> = list(a[9 + 2 * m]).into_iter().map(|x| x as usize).collect();
        maps.push((f, list(a[10 + 2 * m])));
    }
    Job { id: a[0].into(), label: a[1].into(), shape: list(a[2]).into_iter().map(|x| x as usize).collect(),
          ct: a[3].parse().unwrap(), sq: a[4].parse().unwrap(), tg: a[5].parse().unwrap(), k: a[6].parse().unwrap(),
          orb: list(a[7]).into_iter().map(|x| x as usize).collect(), maps }
}

struct Srch<'a> {
    j: &'a Job, n: usize, add: Vec<Vec<usize>>, sub: Vec<Vec<usize>>, elems: Vec<Vec<usize>>,
    touch: Vec<Vec<Vec<(usize, i64)>>>, // orbit -> map -> (fibre, multiplicity)
    order: Vec<usize>, val: Vec<i64>, asg: Vec<bool>, rslots: Vec<Vec<i64>>, rsum: Vec<Vec<i64>>,
    nodes: u64, maxn: u64, cut: bool, found: Option<Vec<i64>>, cap: bool,
}

impl<'a> Srch<'a> {
    fn new(j: &'a Job, maxn: u64, cap: bool) -> Self {
        let n: usize = j.shape.iter().product();
        assert_eq!(j.orb.len(), n);
        let r = j.shape.len();
        let mut ds: Vec<Vec<usize>> = Vec::new();
        for x0 in 0..n {
            let mut x = x0;
            let mut d = vec![0usize; r];
            for i in (0..r).rev() { d[i] = x % j.shape[i]; x /= j.shape[i]; }
            ds.push(d);
        }
        let enc = |d: &Vec<usize>| -> usize { let mut x = 0; for i in 0..r { x = x * j.shape[i] + d[i]; } x };
        let mut add = vec![vec![0usize; n]; n];
        let mut sub = vec![vec![0usize; n]; n];
        for x in 0..n { for g in 0..n {
            let s: Vec<usize> = (0..r).map(|i| (ds[x][i] + ds[g][i]) % j.shape[i]).collect();
            let t: Vec<usize> = (0..r).map(|i| (ds[x][i] + j.shape[i] - ds[g][i]) % j.shape[i]).collect();
            add[x][g] = enc(&s); sub[x][g] = enc(&t);
        } }
        let norb = j.orb.iter().max().unwrap() + 1;
        let mut elems = vec![Vec::new(); norb];
        for x in 0..n { elems[j.orb[x]].push(x); }
        let mut touch = vec![Vec::new(); norb];
        for o in 0..norb {
            for (f, _) in &j.maps {
                let mut m: Vec<(usize, i64)> = Vec::new();
                for &x in &elems[o] {
                    if let Some(p) = m.iter_mut().find(|p| p.0 == f[x]) { p.1 += 1; } else { m.push((f[x], 1)); }
                }
                touch[o].push(m);
            }
        }
        // order: fibres of map 0, largest |sum - mean| first, then by index; orbits by first appearance
        let f0 = &j.maps[0].0;
        let s0 = &j.maps[0].1;
        let nf = s0.len();
        let tot: i64 = s0.iter().sum();
        let mut fo: Vec<usize> = (0..nf).collect();
        fo.sort_by_key(|&f| (-(s0[f] * nf as i64 - tot).abs(), f));
        let mut seen = vec![false; norb];
        let mut order = Vec::new();
        for &f in &fo { for x in 0..n { if f0[x] == f && !seen[j.orb[x]] { seen[j.orb[x]] = true; order.push(j.orb[x]); } } }
        assert_eq!(order.len(), norb);
        let mut rslots = Vec::new();
        let mut rsum = Vec::new();
        for (f, s) in &j.maps {
            let mut c = vec![0i64; s.len()];
            for x in 0..n { c[f[x]] += 1; }
            rslots.push(c);
            rsum.push(s.clone());
        }
        Srch { j, n, add, sub, elems, touch, order, val: vec![0; n], asg: vec![false; n], rslots, rsum, nodes: 0, maxn,
               cut: false, found: None, cap }
    }

    fn leaf_ok(&self) -> bool {
        let n = self.n;
        let y = &self.val;
        for g in 0..n {
            let mut s = 0i64;
            for x in 0..n { s += y[x] * y[self.add[x][g]]; }
            let want = if g == 0 { self.j.sq } else { self.j.tg };
            if s != want { return false; }
        }
        for (f, sums) in &self.j.maps {
            let mut c = vec![0i64; sums.len()];
            for x in 0..n { c[f[x]] += y[x]; }
            if &c != sums { return false; }
        }
        let mut ab = 0i64;
        let mut capsum = 0i64;
        for x in 0..n {
            if y[x].abs() > self.j.ct { return false; }
            ab += y[x].abs();
            capsum += if (self.j.ct - y[x]).rem_euclid(2) == 0 { self.j.ct } else { self.j.ct - 1 };
        }
        if ab > self.j.k || (self.j.k - ab) % 2 != 0 { return false; }
        if self.cap && capsum < self.j.k { return false; }
        true
    }

    fn go(&mut self, i: usize, acc: &Vec<i64>, ab: i64) {
        if self.found.is_some() || self.cut { return; }
        self.nodes += 1;
        if self.nodes > self.maxn { self.cut = true; return; }
        if i == self.order.len() {
            if self.leaf_ok() { self.found = Some(self.val.clone()); }
            return;
        }
        let o = self.order[i];
        let ct = self.j.ct;
        let es = self.elems[o].clone();
        let sz = es.len() as i64;
        let nm = self.j.maps.len();
        for a in -ct..=ct {
            let nab = ab + sz * a.abs();
            if nab > self.j.k { continue; }
            if acc[0] + sz * a * a > self.j.sq { continue; }
            let mut ok = true;
            for m in 0..nm {
                for &(f, mu) in &self.touch[o][m] {
                    let rs = self.rsum[m][f] - mu * a;
                    let sl = self.rslots[m][f] - mu;
                    if rs.abs() > sl * ct { ok = false; }
                }
            }
            if !ok { continue; }
            for m in 0..nm { for &(f, mu) in &self.touch[o][m] { self.rsum[m][f] -= mu * a; self.rslots[m][f] -= mu; } }
            for &x in &es { self.val[x] = a; self.asg[x] = true; }
            let mut na = acc.clone();
            if a != 0 {
                for &x in &es {
                    for g in 1..self.n {
                        let y = self.add[x][g];
                        if self.asg[y] { na[g] += a * self.val[y]; }
                        let z = self.sub[x][g];
                        if self.asg[z] && self.j.orb[z] != o { na[g] += self.val[z] * a; }
                    }
                }
                na[0] += sz * a * a;
            }
            let mut lb = 0i64;
            for f in 0..self.rsum[0].len() {
                let sl = self.rslots[0][f];
                let rs = self.rsum[0][f];
                if sl > 0 { lb += (rs * rs + sl - 1) / sl; }
            }
            let sa = na[0];
            let mut prune = sa + lb > self.j.sq;
            if !prune {
                let su = (self.j.sq - sa) as i128;
                for g in 1..self.n {
                    let d = ((self.j.tg - na[g]) as i128).abs();
                    if d > su && (d - su) * (d - su) > 4 * (sa as i128) * su { prune = true; break; }
                }
            }
            if !prune { self.go(i + 1, &na, nab); }
            for &x in &es { self.val[x] = 0; self.asg[x] = false; }
            for m in 0..nm { for &(f, mu) in &self.touch[o][m] { self.rsum[m][f] += mu * a; self.rslots[m][f] += mu; } }
            if self.found.is_some() || self.cut { return; }
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let maxn: u64 = args[1].parse().unwrap();
    let cap = std::env::var("CAP").map(|v| v == "1").unwrap_or(false);
    let mut out = std::fs::OpenOptions::new().create(true).append(true).open(&args[2]).unwrap();
    for line in std::io::BufReader::new(std::fs::File::open(&args[0]).unwrap()).lines() {
        let line = line.unwrap();
        if line.trim().is_empty() || line.starts_with('#') { continue; }
        let j = parse(&line);
        let mut s = Srch::new(&j, maxn, cap);
        let acc = vec![0i64; s.n];
        let t = std::time::Instant::now();
        s.go(0, &acc, 0);
        let st = if s.found.is_some() { "FOUND" } else if s.cut { "CUT" } else { "NONE" };
        let v = s.found.as_ref().map(|v| v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")).unwrap_or_default();
        writeln!(out, "{}\t{}\t{}\t{}\t{:.2}s\t{}", j.id, j.label, st, s.nodes, t.elapsed().as_secs_f64(), v).unwrap();
        out.flush().unwrap();
    }
}
