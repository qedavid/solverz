//! Exploration (P16, Ma's edge with n = p^(2b)): the Ma tower. On a Ma quotient H = C_{p^j} × K (p^i = −1 on K), the
//! coset sums Y_t on H_t = C_{p^(j−t)} × K (fibres p^t c) satisfy Ma's step Y_t(h + u_t) ≡ Y_t(h) (mod p^b), and C3's square
//! sums at H_t and H_{t+1} give Σ_cosets Σ_{x<y} (Y_t(x) − Y_t(y))² = (p − 1)n. With n = p^(2b) exactly one u_t-coset is not
//! constant, with p − 1 values a and one a ± p^b. So Y_0 is Y_j (a C3 vector on K) and j choices (coset, point, sign); a
//! row dies when no tower meets |Y_t| ≤ p^t c, Σ|Y_t| ≤ k and Y_0's marking bounds.
//! Usage: `x_ma_tower <instances.csv> <objects dir> <max_nodes> <threads> <out> [<id file>]`: checks the tower facts on
//! every known set, validates on every `exists` row (none may be killed), then runs the id file's rows or every open one.
//! Line: id key v `KILL p j K e nodes` | `open p:j:K:found|cut …` | `skip`.

use signed_difference_sets::instances::{read, Instance};
use signed_difference_sets::Group;
use std::collections::HashSet;
use std::io::Write;
use std::sync::{Arc, Mutex};

fn vp(mut x: i64, p: i64) -> u32 {
    let mut c = 0;
    while x != 0 && x % p == 0 {
        x /= p;
        c += 1;
    }
    c
}

fn primes_of(mut n: i64) -> Vec<i64> {
    let (mut out, mut d) = (Vec::new(), 2);
    n = n.abs();
    while d * d <= n {
        if n % d == 0 {
            out.push(d);
            while n % d == 0 {
                n /= d;
            }
        }
        d += 1;
    }
    if n > 1 {
        out.push(n);
    }
    out
}

fn gcd(a: i64, b: i64) -> i64 {
    if b == 0 { a } else { gcd(b, a % b) }
}

/// p^i ≡ −1 (mod m) for some i ≥ 1 (m = 1 always).
fn self_conjugate(p: i64, m: i64) -> bool {
    if m == 1 {
        return true;
    }
    let mut x = p % m;
    for _ in 0..m {
        if (x + 1) % m == 0 {
            return true;
        }
        x = x * p % m;
    }
    false
}

fn divisors(n: i64) -> Vec<i64> {
    (1..=n).filter(|d| n % d == 0).collect()
}

/// Every divisor tuple d (dₜ ∣ oₜ).
fn tuples(o: &[i64]) -> Vec<Vec<i64>> {
    let mut out = vec![vec![]];
    for &x in o {
        out = out.into_iter().flat_map(|t| divisors(x).into_iter().map(move |d| [t.clone(), vec![d]].concat())).collect();
    }
    out
}

/// A Ma quotient: p, the factor carrying C_{p^j}, j, and K's divisor tuple (one entry per factor of G).
#[derive(Clone, Debug)]
struct MaQuotient {
    p: i64,
    si: usize,
    j: u32,
    d: Vec<i64>,
}

/// The Ma quotients of G with the largest j per factor and the maximal K tuples (the others are contractions of these).
fn ma_quotients(shape: &[i64], p: i64) -> Vec<MaQuotient> {
    let odd: Vec<i64> = shape.iter().map(|&m| m / p.pow(vp(m, p))).collect();
    let valid: Vec<Vec<i64>> =
        tuples(&odd).into_iter().filter(|d| self_conjugate(p, d.iter().fold(1, |a, &x| a / gcd(a, x) * x))).collect();
    let maximal: Vec<Vec<i64>> = valid
        .iter()
        .filter(|d| !valid.iter().any(|e| e != *d && e.iter().zip(d.iter()).all(|(x, y)| x % y == 0)))
        .cloned()
        .collect();
    let mut out = Vec::new();
    for (si, &m) in shape.iter().enumerate() {
        let j = vp(m, p);
        if j == 0 {
            continue;
        }
        for d in &maximal {
            out.push(MaQuotient { p, si, j, d: d.clone() });
        }
    }
    out
}

/// The tower search on one quotient. Levels are indexed by x·|K| + κ, x ∈ [0, p^(j−t)).
struct Tower<'a> {
    p: i64,
    pb: i64,
    j: u32,
    c: i64,
    k: i64,
    kgrp: &'a Group,
    nodes: u64,
    max_nodes: u64,
    cut: bool,
}

impl Tower<'_> {
    /// Some tower from Y_{t+1} = `y` down to Y_0 (t + 1 = `level`) meets every constraint.
    fn descend(&mut self, level: u32, y: &[i64]) -> bool {
        self.nodes += 1;
        if self.nodes > self.max_nodes {
            self.cut = true;
            return true;
        }
        if y.iter().map(|v| v.abs()).sum::<i64>() > self.k {
            return false;
        }
        if level == 0 {
            return self.leaf(y);
        }
        let (p, pb) = (self.p, self.pb);
        let t = level - 1;
        let ct = p.pow(t) * self.c;
        if y.iter().any(|v| v % p != 0) {
            return false;
        }
        let ko = self.kgrp.order;
        let m = p.pow(self.j - level) as usize; // x-range at level t + 1
        let n_up = m * ko;
        let bad: Vec<usize> = (0..n_up)
            .filter(|&q| {
                let z = y[q] / p;
                z.abs() > ct || (t >= 1 && z % p != 0)
            })
            .collect();
        if bad.len() > 1 {
            return false;
        }
        let cands: Vec<usize> = if bad.len() == 1 { bad } else { (0..n_up).collect() };
        let mut next = vec![0i64; n_up * p as usize];
        for q in cands {
            for eps in [1i64, -1] {
                let a = (y[q] - eps * pb) / p;
                let hi = a + eps * pb;
                if a.abs() > ct || hi.abs() > ct || (t >= 1 && a % p != 0) {
                    continue;
                }
                for i in 0..p as usize {
                    for up in 0..n_up {
                        let (xb, kap) = (up / ko, up % ko);
                        for i2 in 0..p as usize {
                            let idx = (xb + i2 * m) * ko + kap;
                            next[idx] = if up != q { y[up] / p } else if i2 == i { hi } else { a };
                        }
                    }
                    if self.descend(t, &next) {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Y_0's marking bounds: Σ|Y| ≤ k, k − Σ|Y| even, k ≤ Σ (largest count ≤ c with the parity of Y(h)).
    fn leaf(&self, y: &[i64]) -> bool {
        let abs: i64 = y.iter().map(|v| v.abs()).sum();
        let top: i64 = y.iter().map(|v| if (self.c - v).rem_euclid(2) == 0 { self.c } else { self.c - 1 }).sum();
        abs <= self.k && (self.k - abs) % 2 == 0 && self.k <= top
    }
}

/// Every C3 vector on K with fibres f: |y| ≤ f, y ≡ 0 mod `step`, Σy = s, Σy² = q, autocorrelation `target`.
fn k_vectors(kgrp: &Group, f: i64, step: i64, s: i64, q: i64, target: i64, cap: u64) -> Option<Vec<Vec<i64>>> {
    struct E<'a> {
        g: &'a Group,
        f: i64,
        step: i64,
        s: i64,
        q: i64,
        target: i64,
        a: Vec<i64>,
        out: Vec<Vec<i64>>,
        nodes: u64,
        cap: u64,
    }
    impl E<'_> {
        fn go(&mut self, i: usize, sum: i64, sq: i64) -> bool {
            self.nodes += 1;
            if self.nodes > self.cap {
                return false;
            }
            let n = self.g.order;
            if i == n {
                if sum == self.s
                    && sq == self.q
                    && (1..n).all(|g| (0..n).map(|x| self.a[x] * self.a[self.g.add[x][g]]).sum::<i64>() == self.target)
                {
                    self.out.push(self.a.clone());
                }
                return true;
            }
            let rem = (n - i) as i64;
            let (ls, lq) = (self.s - sum, self.q - sq);
            if lq < 0 || ls * ls > rem * lq || ls.abs() > rem * self.f {
                return true;
            }
            let lim = self.f / self.step;
            for x in -lim..=lim {
                let v = x * self.step;
                if v * v > lq {
                    continue;
                }
                self.a[i] = v;
                if !self.go(i + 1, sum + v, sq + v * v) {
                    return false;
                }
            }
            self.a[i] = 0;
            true
        }
    }
    let mut e = E { g: kgrp, f, step, s, q, target, a: vec![0; kgrp.order], out: Vec::new(), nodes: 0, cap };
    if e.go(0, 0, 0) { Some(e.out) } else { None }
}

/// Outcome of the tower search on one quotient.
enum Verdict {
    Kill(u64),
    Found,
    Cut,
}

fn tower_search(inst: &Instance, mq: &MaQuotient, b: u32, s: i64, max_nodes: u64) -> Verdict {
    let (v, k, lam) = (inst.v as i64, inst.k as i64, inst.lam);
    let p = mq.p;
    let kshape: Vec<usize> = mq.d.iter().filter(|&&x| x > 1).map(|&x| x as usize).collect();
    let kgrp = Group::new(&kshape);
    let h = p.pow(mq.j) * kgrp.order as i64;
    let c = v / h;
    let f = p.pow(mq.j) * c;
    let q = k + lam * (f - 1);
    let step = p.pow(mq.j.min(b));
    let Some(roots) = k_vectors(&kgrp, f, step, s, q, lam * f, max_nodes) else { return Verdict::Cut };
    let mut tw = Tower { p, pb: p.pow(b), j: mq.j, c, k, kgrp: &kgrp, nodes: 0, max_nodes, cut: false };
    for y in roots {
        if tw.descend(mq.j, &y) {
            return if tw.cut { Verdict::Cut } else { Verdict::Found };
        }
    }
    Verdict::Kill(tw.nodes)
}

fn params(inst: &Instance) -> Option<(i64, u32, i64)> {
    let (v, k, lam) = (inst.v as i64, inst.k as i64, inst.lam);
    let n = k - lam;
    let total = k + lam * (v - 1);
    let s = (total as f64).sqrt().round() as i64;
    if n <= 1 || s * s != total {
        return None;
    }
    let ps = primes_of(n);
    if ps.len() != 1 || vp(n, ps[0]) % 2 != 0 || v % ps[0] != 0 {
        return None;
    }
    Some((ps[0], vp(n, ps[0]) / 2, s))
}

fn run(inst: &Instance, max_nodes: u64) -> (bool, String) {
    let Some((p, b, s)) = params(inst) else { return (false, "skip".into()) };
    let shape: Vec<i64> = inst.shape.iter().map(|&m| m as i64).collect();
    let mut notes = Vec::new();
    for mq in ma_quotients(&shape, p) {
        let name = format!("{}:{}:{:?}", p, mq.j, mq.d).replace(' ', "");
        match tower_search(inst, &mq, b, s, max_nodes) {
            Verdict::Kill(nodes) => return (true, format!("KILL {name} si{} {nodes}", mq.si)),
            Verdict::Found => notes.push(format!("{name}:found")),
            Verdict::Cut => notes.push(format!("{name}:cut")),
        }
    }
    (false, format!("open {}", notes.join(" ")))
}

/// A known set: shape, (v, k, λ) and D as a sign per element (mixed radix, first factor most significant).
struct Known {
    name: String,
    shape: Vec<usize>,
    k: i64,
    lam: i64,
    d: Vec<i64>,
}

fn read_objects(dir: &str) -> Vec<Known> {
    let mut out = Vec::new();
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        let name = path.file_name().unwrap().to_string_lossy().to_string();
        if !name.starts_with('O') || !name.ends_with(".txt") {
            continue;
        }
        let text = std::fs::read_to_string(&path).unwrap();
        let mut lines = text.lines();
        let head = lines.next().unwrap();
        let (gs, ps) = head.split_once(' ').unwrap();
        let shape: Vec<usize> = gs.split('x').map(|x| x.trim_start_matches('C').parse().unwrap()).collect();
        let nums: Vec<i64> = ps.trim_matches(|c| c == '(' || c == ')').split(',').map(|x| x.trim().parse().unwrap()).collect();
        let v: usize = shape.iter().product();
        let mut d = vec![0i64; v];
        for l in lines {
            let t: Vec<&str> = l.split_whitespace().collect();
            if t.is_empty() {
                continue;
            }
            let coords: Vec<usize> = t[..t.len() - 1].iter().map(|x| x.parse().unwrap()).collect();
            let idx = coords.iter().zip(shape.iter()).fold(0, |acc, (&x, &m)| acc * m + x);
            d[idx] = if t[t.len() - 1] == "+" { 1 } else { -1 };
        }
        out.push(Known { name, shape, k: nums[1], lam: nums[2], d });
    }
    out
}

/// The tower facts on a known set: on every Ma quotient (n = p^(2b)), at every level exactly one u_t-coset is not
/// constant, with p − 1 values a and one a ± p^b, and |Y_t| ≤ p^t c. Returns (quotients checked, violations).
fn check_known(o: &Known) -> (usize, Vec<String>) {
    let v: usize = o.shape.iter().product();
    let inst = Instance {
        id: o.name.clone(),
        key: String::new(),
        status: "exists".into(),
        v,
        k: o.k as usize,
        lam: o.lam,
        shape: o.shape.clone(),
    };
    let Some((p, b, s)) = params(&inst) else { return (0, vec![]) };
    let g = Group::new(&o.shape);
    let shape: Vec<i64> = o.shape.iter().map(|&m| m as i64).collect();
    let (mut checked, mut bad) = (0, Vec::new());
    let pb = p.pow(b);
    for mq in ma_quotients(&shape, p) {
        // Every quotient with j' ≤ j and the given K tuple: the facts hold at every level, so check the top one.
        let kshape: Vec<usize> = mq.d.iter().filter(|&&x| x > 1).map(|&x| x as usize).collect();
        let kgrp = Group::new(&kshape);
        let ko = kgrp.order;
        // Y_0 on H: x = g_si mod p^j, κ = (g_i mod d_i) over the factors with d_i > 1, mixed radix as in kshape.
        let pj = p.pow(mq.j) as usize;
        let mut y0 = vec![0i64; pj * ko];
        for (gi, &dv) in o.d.iter().enumerate() {
            if dv == 0 {
                continue;
            }
            let co = g.coords(gi);
            let x = co[mq.si] % pj;
            let mut kap = 0;
            for (i, &di) in mq.d.iter().enumerate() {
                if di > 1 {
                    kap = kap * di as usize + co[i] % di as usize;
                }
            }
            y0[x * ko + kap] += dv;
        }
        checked += 1;
        let c = (v / (pj * ko)) as i64;
        let mut y = y0;
        for t in 0..mq.j {
            let m = (p.pow(mq.j - t - 1)) as usize;
            let ct = p.pow(t) * c;
            if y.iter().any(|x| x.abs() > ct) {
                bad.push(format!("{} {:?} level {t}: box", o.name, mq));
            }
            let mut nonconst = 0;
            let mut up = vec![0i64; m * ko];
            for xb in 0..m {
                for kap in 0..ko {
                    let vals: Vec<i64> = (0..p as usize).map(|i| y[(xb + i * m) * ko + kap]).collect();
                    up[xb * ko + kap] = vals.iter().sum();
                    if vals.iter().any(|&z| z != vals[0]) {
                        nonconst += 1;
                        let mut sorted = vals.clone();
                        sorted.sort();
                        let lo_run = sorted.iter().filter(|&&z| z == sorted[0]).count();
                        let hi_run = sorted.iter().filter(|&&z| z == sorted[sorted.len() - 1]).count();
                        let ok = sorted[sorted.len() - 1] - sorted[0] == pb && (lo_run == 1 || hi_run == 1)
                            && lo_run + hi_run == p as usize;
                        if !ok {
                            bad.push(format!("{} {:?} level {t}: coset {vals:?}", o.name, mq));
                        }
                    }
                }
            }
            if nonconst != 1 {
                bad.push(format!("{} {:?} level {t}: {nonconst} non-constant cosets", o.name, mq));
            }
            y = up;
        }
        let _ = s;
    }
    (checked, bad)
}

fn parallel(todo: Vec<Instance>, threads: usize, max_nodes: u64, out: Option<&str>) -> Vec<String> {
    let queue = Arc::new(Mutex::new(todo.into_iter().rev().collect::<Vec<_>>()));
    let kills = Arc::new(Mutex::new(Vec::new()));
    let file = out.map(|p| {
        Arc::new(Mutex::new(std::fs::OpenOptions::new().create(true).append(true).open(p).unwrap()))
    });
    let workers: Vec<_> = (0..threads)
        .map(|_| {
            let (queue, kills, file) = (Arc::clone(&queue), Arc::clone(&kills), file.clone());
            std::thread::spawn(move || loop {
                let next = queue.lock().unwrap().pop();
                let Some(inst) = next else { break };
                let t = std::time::Instant::now();
                let (killed, text) = run(&inst, max_nodes);
                let line = format!("{} {} {} {text} {:.2}s", inst.id, inst.key, inst.v, t.elapsed().as_secs_f64());
                if let Some(f) = &file {
                    let mut f = f.lock().unwrap();
                    writeln!(f, "{line}").unwrap();
                    f.flush().unwrap();
                }
                if killed {
                    kills.lock().unwrap().push(line);
                }
            })
        })
        .collect();
    for w in workers {
        w.join().unwrap();
    }
    Arc::try_unwrap(kills).unwrap().into_inner().unwrap()
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let max_nodes: u64 = args[2].parse().unwrap();
    let threads: usize = args[3].parse().unwrap();
    let out = &args[4];
    let (mut checked, mut sets) = (0, 0);
    for o in read_objects(&args[1]) {
        let (c, bad) = check_known(&o);
        assert!(bad.is_empty(), "tower facts fail on a known set: {bad:?}");
        if c > 0 {
            sets += 1;
        }
        checked += c;
    }
    eprintln!("tower facts hold on {sets} known sets ({checked} quotients)");
    let all = read(&args[0]);
    let t = std::time::Instant::now();
    let exists: Vec<Instance> = read(&args[0]).into_iter().filter(|i| i.status == "exists").collect();
    let n_exists = exists.len();
    let wrong = parallel(exists, threads, max_nodes, None);
    assert!(wrong.is_empty(), "kills an Instance that exists: {wrong:?}");
    eprintln!("validation passed: {n_exists} existing Instances survive ({:.1?})", t.elapsed());
    let wanted: Option<HashSet<String>> = args
        .get(5)
        .map(|p| std::fs::read_to_string(p).unwrap().lines().map(|l| l.trim().to_string()).collect());
    let done: HashSet<String> = std::fs::read_to_string(out)
        .unwrap_or_default()
        .lines()
        .filter_map(|l| l.split(' ').next().map(str::to_string))
        .collect();
    let todo: Vec<Instance> = all
        .into_iter()
        .filter(|i| match &wanted {
            Some(w) => w.contains(&i.id),
            None => i.status == "open",
        })
        .filter(|i| !done.contains(&i.id))
        .collect();
    eprintln!("{} to do, {} already done", todo.len(), done.len());
    let t = std::time::Instant::now();
    let kills = parallel(todo, threads, max_nodes, Some(out));
    eprintln!("pass done in {:.1?}: {} kills", t.elapsed(), kills.len());
}
