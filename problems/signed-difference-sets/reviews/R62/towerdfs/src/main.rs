//! Independent exact search over the block structure of a rigid SDS row (H95 refuter, std only).
//! Unknowns: per class C (cyclic subgroup of the dual of U, order d) a fibre c and a root eps*zeta_d^u.
//! N*f_c(x) = t_c + m * sum_{C in c} eps * c_d(l_C(x) - u).  Exact checks: for every subgroup B of the dual, once all
//! its classes are assigned, the coset sums of N*f_c over the cosets of B-perp are N*g with g integer, |g| <= |B-perp|,
//! and sum_c sum_y |g| <= k.  Symmetry: translation (roots of basis classes have u = 0), plain fibres in first-use order.
//! Usage: towerdfs search aU aV fac nV m t0 tau v k lam cap_s [nofix]   |   towerdfs check aU aV fac nV m t0 tau v k lam SET
use std::collections::HashSet;
use std::time::Instant;

fn gcd(a: i64, b: i64) -> i64 { if b == 0 { a.abs() } else { gcd(b, a % b) } }
fn phi(n: i64) -> i64 { (1..=n).filter(|&j| gcd(j, n) == 1).count() as i64 }
fn mobius(n: i64) -> i64 {
    let (mut n, mut r, mut p) = (n, 1i64, 2i64);
    while p * p <= n { if n % p == 0 { n /= p; if n % p == 0 { return 0; } r = -r; } p += 1; }
    if n > 1 { r = -r; } r
}
/// von Sterneck: c_d(y) = mu(d/g) phi(d) / phi(d/g), g = gcd(d, y)
fn ramanujan(d: i64, y: i64) -> i64 { let g = gcd(d, y.rem_euclid(d)); let g = if g == 0 { d } else { g }; mobius(d / g) * phi(d) / phi(d / g) }
fn parse_list(s: &str) -> Vec<i64> { s.split(',').map(|x| x.trim().parse().unwrap()).collect() }

struct Grp { a: Vec<i64>, n: usize, e: i64 }
impl Grp {
    fn coords(&self, mut i: usize) -> Vec<i64> {
        let mut c = vec![0; self.a.len()];
        for j in (0..self.a.len()).rev() { c[j] = (i as i64) % self.a[j]; i /= self.a[j] as usize; }
        c
    }
    fn index(&self, c: &[i64]) -> usize { let mut i = 0usize; for j in 0..self.a.len() { i = i * self.a[j] as usize + c[j].rem_euclid(self.a[j]) as usize; } i }
    fn lev(&self, chi: &[i64], x: &[i64]) -> i64 { let mut s = 0; for j in 0..self.a.len() { s += chi[j] * x[j] * (self.e / self.a[j]); } s.rem_euclid(self.e) }
    fn order(&self, c: &[i64]) -> i64 { let mut o = 1; for j in 0..self.a.len() { let q = self.a[j] / gcd(self.a[j], c[j]); o = o / gcd(o, q) * q; } o }
}

struct Class { gen: usize, d: i64, roots: Vec<(i64, i64)>, cont: Vec<Vec<i32>> }
struct Sub { classes: Vec<usize>, coset: Vec<usize>, ncos: usize, perp: i64 }

struct Model { g: Grp, cls: Vec<Class>, subs: Vec<Sub>, order: Vec<usize>, checks_at: Vec<Vec<usize>>, nv: usize, m: i64, k: i64, basis: Vec<bool>, mult: i64 }

fn build(a: Vec<i64>, nv: usize, m: i64, k: i64, fix: bool, mult: i64) -> Model {
    let n: usize = a.iter().product::<i64>() as usize;
    let e = a.iter().fold(1i64, |x, &y| x / gcd(x, y) * y);
    let g = Grp { a: a.clone(), n, e };
    let co: Vec<Vec<i64>> = (0..n).map(|i| g.coords(i)).collect();
    let add = |i: usize, j: usize| -> usize { let c: Vec<i64> = co[i].iter().zip(&co[j]).map(|(x, y)| x + y).collect(); g.index(&c) };
    let mul = |j: i64, i: usize| -> usize { let c: Vec<i64> = co[i].iter().map(|x| x * j).collect(); g.index(&c) };
    let mut seen = vec![false; n]; let mut cls = Vec::new(); let mut cls_of = vec![usize::MAX; n];
    for chi in 1..n {
        if seen[chi] { continue; }
        let d = g.order(&co[chi]);
        for j in 1..d { if gcd(j, d) == 1 { let y = mul(j, chi); seen[y] = true; cls_of[y] = cls.len(); } }
        let mut roots = Vec::new();
        let signs: Vec<i64> = if d % 2 == 0 { vec![1] } else { vec![1, -1] };
        for &s in &signs { for u in 0..d { roots.push((s, u)); } }
        let lv: Vec<i64> = (0..n).map(|x| g.lev(&co[chi], &co[x]) / (e / d)).collect();
        let cont: Vec<Vec<i32>> = roots.iter().map(|&(s, u)| lv.iter().map(|&l| (s * ramanujan(d, l - u)) as i32).collect()).collect();
        cls.push(Class { gen: chi, d, roots, cont });
    }
    let mut basis = vec![false; cls.len()];
    if fix { for j in 0..a.len() { if a[j] > 1 { let mut c = vec![0; a.len()]; c[j] = 1; basis[cls_of[g.index(&c)]] = true; } } }
    let mut all: HashSet<Vec<bool>> = HashSet::new();
    let mut zero = vec![false; n]; zero[0] = true;
    let mut frontier = vec![zero.clone()]; all.insert(zero);
    while let Some(s) = frontier.pop() {
        for x in 0..n {
            if s[x] { continue; }
            let mut t = s.clone(); let mut h = x;
            loop { for y in 0..n { if s[y] { t[add(y, h)] = true; } } h = add(h, x); if s[h] { break; } }
            if all.insert(t.clone()) { frontier.push(t); }
        }
    }
    let mut subs = Vec::new();
    for s in &all {
        let classes: Vec<usize> = (0..cls.len()).filter(|&c| s[cls[c].gen]).collect();
        let els: Vec<usize> = (0..n).filter(|&y| s[y]).collect();
        let perp: Vec<usize> = (0..n).filter(|&x| els.iter().all(|&y| g.lev(&co[y], &co[x]) == 0)).collect();
        let mut coset = vec![usize::MAX; n]; let mut ncos = 0;
        for x in 0..n { if coset[x] == usize::MAX { for &w in &perp { coset[add(x, w)] = ncos; } ncos += 1; } }
        assert_eq!(ncos * perp.len(), n); assert_eq!(ncos, els.len());
        subs.push(Sub { classes, coset, ncos, perp: perp.len() as i64 });
    }
    subs.sort_by_key(|s| (s.ncos, s.classes.clone()));
    let mut placed = vec![false; cls.len()]; let mut order = Vec::new();
    // optional: complete first a subgroup of order bfirst with the largest exponent (a tower through that quotient)
    let bfirst: usize = std::env::var("BFIRST").ok().map(|x| x.parse().unwrap()).unwrap_or(0);
    let inb: Vec<bool> = if bfirst > 0 {
        let b = subs.iter().filter(|s| s.ncos == bfirst).max_by_key(|s| s.classes.iter().map(|&c| cls[c].d).max().unwrap_or(0)).expect("no subgroup of that order");
        eprintln!("bfirst: {} classes, orders {:?}", b.classes.len(), b.classes.iter().map(|&c| cls[c].d).collect::<Vec<_>>());
        (0..cls.len()).map(|c| b.classes.contains(&c)).collect()
    } else { vec![true; cls.len()] };
    while order.len() < cls.len() {
        let bdone = (0..cls.len()).all(|c| !inb[c] || placed[c]);
        let best = subs.iter().filter(|s| s.classes.iter().any(|&c| !placed[c]))
            .filter(|s| bdone || s.classes.iter().all(|&c| inb[c]))
            .min_by_key(|s| (s.classes.iter().filter(|&&c| !placed[c]).count(), s.ncos)).unwrap();
        let mut todo: Vec<usize> = best.classes.iter().cloned().filter(|&c| !placed[c]).collect();
        todo.sort_by_key(|&c| (cls[c].d, c));
        for c in todo { placed[c] = true; order.push(c); }
    }
    let mut pos = vec![0; cls.len()]; for (i, &c) in order.iter().enumerate() { pos[c] = i; }
    let mut checks_at = vec![Vec::new(); cls.len()];
    for (si, s) in subs.iter().enumerate() { if let Some(mx) = s.classes.iter().map(|&c| pos[c]).max() { checks_at[mx].push(si); } }
    Model { g, cls, subs, order, checks_at, nv, m, k, basis, mult }
}

struct Search<'a> { md: &'a Model, f: Vec<Vec<i64>>, choice: Vec<(usize, usize)>, nodes: u64, start: Instant, cap: f64, cut: bool, found: Option<Vec<(usize, usize)>> }

impl<'a> Search<'a> {
    fn ok_at(&self, pos: usize) -> bool {
        let md = self.md; let n = md.g.n as i64;
        for &si in &md.checks_at[pos] {
            let s = &md.subs[si]; let mut tot = 0i64;
            for c in 0..md.nv {
                let mut sums = vec![0i64; s.ncos];
                for x in 0..md.g.n { sums[s.coset[x]] += self.f[c][x]; }
                for &v in &sums { if v % n != 0 { return false; } let gv = (v / n).abs(); if gv > s.perp * md.mult { return false; } tot += gv; }
            }
            if tot > md.k { return false; }
        }
        true
    }
    fn rec(&mut self, pos: usize, used: usize) {
        if self.found.is_some() || self.cut { return; }
        self.nodes += 1;
        if self.nodes & 0xFFFF == 0 && self.start.elapsed().as_secs_f64() > self.cap { self.cut = true; return; }
        let md = self.md;
        if pos == md.order.len() { self.found = Some(self.choice.clone()); return; }
        let ci = md.order[pos]; let cl = &md.cls[ci];
        let maxf = if md.nv > 1 { (used + 1).min(md.nv - 1) } else { 0 };
        for c in 0..=maxf {
            for (ri, &(_s, u)) in cl.roots.iter().enumerate() {
                if md.basis[ci] && u != 0 { continue; }
                let mm = md.m;
                for x in 0..md.g.n { self.f[c][x] += mm * cl.cont[ri][x] as i64; }
                self.choice[ci] = (c, ri);
                if self.ok_at(pos) { self.rec(pos + 1, used.max(c)); }
                for x in 0..md.g.n { self.f[c][x] -= mm * cl.cont[ri][x] as i64; }
                if self.found.is_some() || self.cut { return; }
            }
        }
    }
}

/// D on G = prod Z_fac (row-major) from fibres f[c][x]; V element j <-> fibre j.
fn assemble(md: &Model, av: &[i64], fac: &[i64], f: &[Vec<i64>]) -> Vec<i64> {
    let gg = Grp { a: fac.to_vec(), n: fac.iter().product::<i64>() as usize, e: 1 };
    let gv = Grp { a: av.to_vec(), n: av.iter().product::<i64>() as usize, e: 1 };
    (0..gg.n).map(|i| { let c = gg.coords(i);
        let xu: Vec<i64> = c.iter().zip(&md.g.a).map(|(x, a)| x % a).collect();
        let xv: Vec<i64> = c.iter().zip(av).map(|(x, a)| x % a).collect();
        f[gv.index(&xv)][md.g.index(&xu)] }).collect()
}
fn check_sds(fac: &[i64], d: &[i64], k: i64, lam: i64) -> bool {
    let gg = Grp { a: fac.to_vec(), n: d.len(), e: 1 };
    if d.iter().map(|x| x.abs()).sum::<i64>() != k || d.iter().any(|x| x.abs() > 1) { return false; }
    let co: Vec<Vec<i64>> = (0..gg.n).map(|i| gg.coords(i)).collect();
    for h in 1..gg.n { let mut s = 0; for x in 0..gg.n { let y: Vec<i64> = co[x].iter().zip(&co[h]).map(|(a, b)| a + b).collect(); s += d[x] * d[gg.index(&y)]; } if s != lam { return false; } }
    true
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let mode = a[1].as_str();
    let au = parse_list(&a[2]); let av = parse_list(&a[3]); let fac = parse_list(&a[4]);
    let nv: usize = a[5].parse().unwrap(); let m: i64 = a[6].parse().unwrap();
    let t0: i64 = a[7].parse().unwrap(); let tau: i64 = a[8].parse().unwrap();
    let k: i64 = a[10].parse().unwrap(); let lam: i64 = a[11].parse().unwrap();
    let mut t = vec![tau; nv]; t[0] = t0;
    let fix = !a.iter().skip(13).any(|x| x == "nofix");
    // mult = |W|: search the pushforward to the quotient U/W (U given here as the quotient's type); values in [-W, W]
    let mult: i64 = a.iter().skip(13).find_map(|x| x.strip_prefix("mult=").map(|y| y.parse().unwrap())).unwrap_or(1);
    let md = build(au.clone(), nv, m, k, fix, mult);
    let n = md.g.n;
    eprintln!("classes {} subgroups {} fix {}", md.cls.len(), md.subs.len(), fix);
    if mode == "supports" {
        // print the class orders, then the supports for t0 and for tau (exact cover is done by the caller)
        let cap: f64 = a[12].parse().unwrap();
        println!("CLASSES {}", md.cls.iter().map(|c| c.d.to_string()).collect::<Vec<_>>().join(","));
        for (name, tt) in [("T0", t0), ("TAU", tau)] {
            let (cut, out, funcs, nodes) = supports(&md, tt, cap);
            let mut v: Vec<u64> = out.into_iter().collect(); v.sort();
            println!("{} t={} cut={} funcs={} nodes={} supports={}", name, tt, cut, funcs, nodes, v.iter().map(|x| format!("{:x}", x)).collect::<Vec<_>>().join(","));
        }
        return;
    }
    if mode == "search" {
        let cap: f64 = a[12].parse().unwrap();
        let f0: Vec<Vec<i64>> = (0..nv).map(|c| vec![t[c]; n]).collect();
        let mut s = Search { md: &md, f: f0, choice: vec![(0, 0); md.cls.len()], nodes: 0, start: Instant::now(), cap, cut: false, found: None };
        s.rec(0, 0);
        let secs = s.start.elapsed().as_secs_f64();
        if s.found.is_some() && mult > 1 { println!("QFEAS nodes={} secs={:.1}", s.nodes, secs); return; }
        if let Some(ch) = s.found.clone() {
            let mut f: Vec<Vec<i64>> = (0..nv).map(|c| vec![t[c]; n]).collect();
            for (ci, &(c, ri)) in ch.iter().enumerate() { for x in 0..n { f[c][x] += m * md.cls[ci].cont[ri][x] as i64; } }
            let ok = f.iter().all(|r| r.iter().all(|&y| y % n as i64 == 0));
            let fd: Vec<Vec<i64>> = f.iter().map(|r| r.iter().map(|&y| y / n as i64).collect()).collect();
            let d = assemble(&md, &av, &fac, &fd);
            let good = ok && check_sds(&fac, &d, k, lam);
            let st: String = d.iter().map(|&x| if x == 1 { '+' } else if x == -1 { '-' } else { '0' }).collect();
            println!("{} nodes={} secs={:.1} set={}", if good { "SET" } else { "BADSET" }, s.nodes, secs, st);
        } else if s.cut { println!("CUT nodes={} secs={:.1}", s.nodes, secs); }
        else { println!("NONE nodes={} secs={:.1}", s.nodes, secs); }
        return;
    }
    // check mode: a known set must have a normal form (translation, labels) that every check accepts
    let st: Vec<i64> = a[12].chars().map(|ch| if ch == '+' { 1 } else if ch == '-' { -1 } else { 0 }).collect();
    if !check_sds(&fac, &st, k, lam) { println!("INPUT-NOT-SDS"); return; }
    let gg = Grp { a: fac.clone(), n: st.len(), e: 1 }; let gv = Grp { a: av.clone(), n: nv, e: 1 };
    let sgn = if st.iter().sum::<i64>() < 0 { -1 } else { 1 };
    let mut base = vec![vec![0i64; n]; nv];
    for i in 0..gg.n { let c = gg.coords(i);
        let xu: Vec<i64> = c.iter().zip(&au).map(|(x, q)| x % q).collect(); let xv: Vec<i64> = c.iter().zip(&av).map(|(x, q)| x % q).collect();
        base[gv.index(&xv)][md.g.index(&xu)] = sgn * st[i]; }
    let sums: Vec<i64> = base.iter().map(|r| r.iter().sum()).collect();
    let sp: Vec<usize> = (0..nv).filter(|&c| sums[c] == t0 && (0..nv).filter(|&d| d != c).all(|d| sums[d] == tau)).collect();
    if sp.is_empty() { println!("SUMS-MISMATCH {:?}", sums); return; }
    let co: Vec<Vec<i64>> = (0..n).map(|i| md.g.coords(i)).collect();
    let pi2 = 2.0 * std::f64::consts::PI;
    let mut why = String::from("no translation fixes the basis roots");
    for x0 in 0..n {
        let fib: Vec<Vec<i64>> = (0..nv).map(|c| (0..n).map(|x| { let y: Vec<i64> = co[x].iter().zip(&co[x0]).map(|(p, q)| p + q).collect(); base[c][md.g.index(&y)] }).collect()).collect();
        let mut assign = vec![(usize::MAX, usize::MAX); md.cls.len()];
        for (ci, cl) in md.cls.iter().enumerate() {
            let mut hits = 0;
            for c in 0..nv {
                let (mut re, mut im) = (0.0f64, 0.0f64);
                for x in 0..n { let l = md.g.lev(&co[cl.gen], &co[x]) as f64 * pi2 / md.g.e as f64; re += fib[c][x] as f64 * l.cos(); im += fib[c][x] as f64 * l.sin(); }
                if (re * re + im * im).sqrt() > 0.5 {
                    hits += 1;
                    for (ri, &(s, u)) in cl.roots.iter().enumerate() { let ang = pi2 * u as f64 / cl.d as f64;
                        if (re - (m * s) as f64 * ang.cos()).abs() < 1e-6 && (im - (m * s) as f64 * ang.sin()).abs() < 1e-6 { assign[ci] = (c, ri); } }
                }
            }
            if hits != 1 || assign[ci].0 == usize::MAX { println!("NOT-A-SPIKE class {} hits {}", ci, hits); return; }
        }
        let mut f: Vec<Vec<i64>> = (0..nv).map(|c| vec![sums[c]; n]).collect();
        for (ci, &(c, ri)) in assign.iter().enumerate() { for x in 0..n { f[c][x] += m * md.cls[ci].cont[ri][x] as i64; } }
        for c in 0..nv { for x in 0..n { if f[c][x] != n as i64 * fib[c][x] { println!("REBUILD-FAIL"); return; } } }
        if md.basis.iter().enumerate().any(|(ci, &b)| b && md.cls[ci].roots[assign[ci].1].1 != 0) { continue; }
        for &spc in &sp {
            let mut lab = vec![usize::MAX; nv]; lab[spc] = 0; let mut next = 1;
            for &ci in &md.order { let c = assign[ci].0; if lab[c] == usize::MAX { lab[c] = next; next += 1; } }
            for c in 0..nv { if lab[c] == usize::MAX { lab[c] = next; next += 1; } }
            let mut s = Search { md: &md, f: (0..nv).map(|c| vec![t[c]; n]).collect(), choice: vec![(0, 0); md.cls.len()], nodes: 0, start: Instant::now(), cap: 1e9, cut: false, found: None };
            let mut used = 0; let mut okall = true;
            for (p, &ci) in md.order.iter().enumerate() {
                let (c0, ri) = assign[ci]; let c = lab[c0];
                if c != 0 && c > (used + 1).min(nv - 1) { why = format!("first-use violation at {}", p); okall = false; break; }
                for x in 0..n { s.f[c][x] += m * md.cls[ci].cont[ri][x] as i64; }
                if !s.ok_at(p) { println!("CHECK-REJECTS-REAL-SET pos {} x0 {}", p, x0); return; }
                used = used.max(c);
            }
            if okall { println!("ACCEPTED x0={} special={}", x0, spc); return; }
        }
    }
    println!("NO-NORMAL-FORM {}", why);
}

/// Per-fibre enumeration: every function on U (values in [-mult, mult]) with sum t whose nontrivial spectrum is
/// 0 or m*root on each class, collected by support (bitmask of class indices).  Translation: the first present class
/// in DFS order has u = 0.  Pruning: coset checks of completed subgroups, sum |g| <= the largest possible k_c.
pub struct Sup<'a> { pub md: &'a Model, pub t: i64, pub f: Vec<i64>, pub mask: u64, pub ssize: i64, pub rest: Vec<i64>, pub nodes: u64, pub start: Instant, pub cap: f64, pub cut: bool, pub out: HashSet<u64>, pub funcs: u64 }
impl<'a> Sup<'a> {
    fn ok_at(&self, pos: usize) -> bool {
        let md = self.md; let n = md.g.n as i64;
        let kmax = (self.t * self.t + md.m * md.m * (self.ssize + self.rest[pos + 1])) / n;
        for &si in &md.checks_at[pos] {
            let s = &md.subs[si]; let mut sums = vec![0i64; s.ncos]; let mut tot = 0;
            for x in 0..md.g.n { sums[s.coset[x]] += self.f[x]; }
            for &v in &sums { if v % n != 0 { return false; } let gv = (v / n).abs(); if gv > s.perp * md.mult { return false; } tot += gv; }
            if tot > kmax { return false; }
        }
        true
    }
    pub fn rec(&mut self, pos: usize, anyp: bool) {
        if self.cut { return; }
        self.nodes += 1;
        if self.nodes & 0xFFFF == 0 && self.start.elapsed().as_secs_f64() > self.cap { self.cut = true; return; }
        let md = self.md;
        if pos == md.order.len() { self.out.insert(self.mask); self.funcs += 1; return; }
        let ci = md.order[pos]; let cl = &md.cls[ci]; let ph = phi(cl.d);
        if self.ok_at(pos) { self.rec(pos + 1, anyp); }            // class absent from this fibre
        for (ri, &(_s, u)) in cl.roots.iter().enumerate() {
            if !anyp && u != 0 { continue; }
            for x in 0..md.g.n { self.f[x] += md.m * cl.cont[ri][x] as i64; }
            self.mask |= 1u64 << ci; self.ssize += ph;
            if self.ok_at(pos) { self.rec(pos + 1, true); }
            for x in 0..md.g.n { self.f[x] -= md.m * cl.cont[ri][x] as i64; }
            self.mask &= !(1u64 << ci); self.ssize -= ph;
            if self.cut { return; }
        }
    }
}

pub fn supports(md: &Model, t: i64, cap: f64) -> (bool, HashSet<u64>, u64, u64) {
    let nc = md.order.len(); let mut rest = vec![0i64; nc + 1];
    for p in (0..nc).rev() { rest[p] = rest[p + 1] + phi(md.cls[md.order[p]].d); }
    let mut s = Sup { md, t, f: vec![t; md.g.n], mask: 0, ssize: 0, rest, nodes: 0, start: Instant::now(), cap, cut: false, out: HashSet::new(), funcs: 0 };
    s.rec(0, false);
    (s.cut, s.out, s.funcs, s.nodes)
}
