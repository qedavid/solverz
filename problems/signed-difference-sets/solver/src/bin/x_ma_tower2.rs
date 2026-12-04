//! Exploration (P16, Ma's edge, any n′ = n/p^(2b)): the Ma tower with defects. On a Ma quotient H = C_{p^j} × K the coset
//! sums Y_t on H_t = C_{p^(j−t)} × K (fibres c_t = p^t c) take on each u_t-coset Q values a_Q + p^b e_i (Ma's step), and
//! C3's square sums at H_t and H_{t+1} give Σ_Q Σ_{i<i′} (e_i − e_i′)² = (p − 1)n′. Going down from Y_j (a C3 vector on K),
//! each level picks a pattern e per coset within that budget, |Y_t| ≤ c_t, p ∣ Y_t (t ≥ 1), Σ|Y_t| ≤ k, and Y_t must meet
//! C3's autocorrelation on H_t (exact: then Y_0 is a C3 vector on H with Ma's step on every level). A row dies when no Y_0
//! also meets the marking bounds. Usage: `x_ma_tower2 <instances.csv> <max_nodes> <threads> <out> [<id file>]`: validates
//! on every `exists` row (none may be killed), then the id file's rows or every open one.
//! Line: id key v `KILL p:j:d si nodes` | `open p:j:d:found|cut …` | `skip`; `c3fail` counts n′ = 1 leaves failing C3.

use signed_difference_sets::instances::{read, Instance};
use signed_difference_sets::Group;
use std::collections::HashSet;
use std::io::Write;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

static C3FAIL_N1: AtomicU64 = AtomicU64::new(0);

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

fn tuples(o: &[i64]) -> Vec<Vec<i64>> {
    let mut out = vec![vec![]];
    for &x in o {
        out = out.into_iter().flat_map(|t| divisors(x).into_iter().map(move |d| [t.clone(), vec![d]].concat())).collect();
    }
    out
}

#[derive(Clone, Debug)]
struct MaQuotient {
    p: i64,
    si: usize,
    j: u32,
    d: Vec<i64>,
}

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

/// H_t = C_{p^(j−t)} × K with index x·|K| + κ, and its addition.
fn level_add(pm: usize, kgrp: &Group, a: usize, b: usize) -> usize {
    let ko = kgrp.order;
    ((a / ko + b / ko) % pm) * ko + kgrp.add[a % ko][b % ko]
}

struct Tower<'a> {
    p: i64,
    pb: i64,
    j: u32,
    c: i64,
    k: i64,
    lam: i64,
    budget: i64,
    nprime: i64,
    kgrp: &'a Group,
    /// Patterns e ∈ ℕ^p with min 0, weight Σ_{i<i′}(e_i − e_i′)² ≤ budget: (e, Σe, max e, weight).
    patterns: Vec<(Vec<i64>, i64, i64, i64)>,
    nodes: u64,
    max_nodes: u64,
    cut: bool,
}

impl Tower<'_> {
    fn c3_ok(&self, t: u32, y: &[i64]) -> bool {
        let pm = self.p.pow(self.j - t) as usize;
        let n = y.len();
        let target = self.lam * self.p.pow(t) * self.c;
        (1..n).all(|g| (0..n).map(|x| y[x] * y[level_add(pm, self.kgrp, x, g)]).sum::<i64>() == target)
    }

    fn leaf(&self, y: &[i64]) -> bool {
        let abs: i64 = y.iter().map(|v| v.abs()).sum();
        let top: i64 = y.iter().map(|v| if (self.c - v).rem_euclid(2) == 0 { self.c } else { self.c - 1 }).sum();
        abs <= self.k && (self.k - abs) % 2 == 0 && self.k <= top
    }

    /// Y_{t+1} = `y` (level = t + 1) to Y_0.
    fn descend(&mut self, level: u32, y: &[i64]) -> bool {
        if level == 0 {
            return self.leaf(y);
        }
        let p = self.p;
        let t = level - 1;
        let ct = p.pow(t) * self.c;
        if y.iter().any(|v| v % p != 0) {
            return false;
        }
        let ko = self.kgrp.order;
        let m = p.pow(self.j - level) as usize;
        let n_up = m * ko;
        // Feasible patterns per coset (index into self.patterns), constant pattern first.
        let mut opts: Vec<Vec<usize>> = Vec::with_capacity(n_up);
        for q in 0..n_up {
            let mut o = Vec::new();
            for (pi, (_, se, me, _)) in self.patterns.iter().enumerate() {
                let num = y[q] - self.pb * se;
                if num % p != 0 {
                    continue;
                }
                let a = num / p;
                if a < -ct || a + self.pb * me > ct || (t >= 1 && a % p != 0) {
                    continue;
                }
                o.push(pi);
            }
            if o.is_empty() {
                return false;
            }
            opts.push(o);
        }
        // Order: cosets without the constant pattern first.
        let mut order: Vec<usize> = (0..n_up).collect();
        order.sort_by_key(|&q| (self.patterns[opts[q][0]].3 == 0, opts[q].len()));
        let min_w: Vec<i64> = order.iter().map(|&q| self.patterns[opts[q][0]].3).collect();
        let mut suffix = vec![0i64; n_up + 1];
        for i in (0..n_up).rev() {
            suffix[i] = suffix[i + 1] + min_w[i];
        }
        let mut next = vec![0i64; n_up * p as usize];
        self.assign(t, y, &order, &opts, &suffix, 0, self.budget, 0, &mut next)
    }

    #[allow(clippy::too_many_arguments)]
    fn assign(
        &mut self,
        t: u32,
        y: &[i64],
        order: &[usize],
        opts: &[Vec<usize>],
        suffix: &[i64],
        i: usize,
        left: i64,
        abs: i64,
        next: &mut Vec<i64>,
    ) -> bool {
        self.nodes += 1;
        if self.nodes > self.max_nodes {
            self.cut = true;
            return true;
        }
        if left < suffix[i] || abs > self.k {
            return false;
        }
        let p = self.p as usize;
        let ko = self.kgrp.order;
        let m = self.p.pow(self.j - t - 1) as usize;
        if i == order.len() {
            if left != 0 {
                return false;
            }
            let ok = self.c3_ok(t, next);
            if self.nprime == 1 && !ok {
                C3FAIL_N1.fetch_add(1, Ordering::Relaxed);
            }
            if !ok {
                return false;
            }
            let snapshot = next.clone();
            return self.descend(t, &snapshot);
        }
        let q = order[i];
        let (xb, kap) = (q / ko, q % ko);
        for &pi in &opts[q] {
            let (e, se, _, w) = &self.patterns[pi];
            if *w > left {
                continue;
            }
            let a = (y[q] - self.pb * se) / self.p;
            let mut s = 0;
            for i2 in 0..p {
                let val = a + self.pb * e[i2];
                next[(xb + i2 * m) * ko + kap] = val;
                s += val.abs();
            }
            if self.assign(t, y, order, opts, suffix, i + 1, left - w, abs + s, next) {
                return true;
            }
        }
        false
    }
}

fn patterns(p: i64, budget: i64) -> Vec<(Vec<i64>, i64, i64, i64)> {
    // e_i ∈ [0, E] with min 0; (e_i − e_i′)² ≤ budget bounds E.
    let emax = (budget as f64).sqrt().floor() as i64;
    let mut out = Vec::new();
    let mut e = vec![0i64; p as usize];
    loop {
        if *e.iter().min().unwrap() == 0 {
            let mut w = 0;
            for a in 0..e.len() {
                for b in a + 1..e.len() {
                    w += (e[a] - e[b]).pow(2);
                }
            }
            if w <= budget {
                out.push((e.clone(), e.iter().sum(), *e.iter().max().unwrap(), w));
            }
        }
        let mut i = 0;
        loop {
            if i == e.len() {
                out.sort_by_key(|x| x.3);
                return out;
            }
            e[i] += 1;
            if e[i] <= emax {
                break;
            }
            e[i] = 0;
            i += 1;
        }
    }
}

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

enum Verdict {
    Kill(u64),
    Found,
    Cut,
}

fn tower_search(inst: &Instance, mq: &MaQuotient, b: u32, s: i64, max_nodes: u64) -> Verdict {
    let (v, k, lam) = (inst.v as i64, inst.k as i64, inst.lam);
    let p = mq.p;
    let n = k - lam;
    let nprime = n / p.pow(2 * b);
    let kshape: Vec<usize> = mq.d.iter().filter(|&&x| x > 1).map(|&x| x as usize).collect();
    let kgrp = Group::new(&kshape);
    let h = p.pow(mq.j) * kgrp.order as i64;
    let c = v / h;
    let f = p.pow(mq.j) * c;
    let step = p.pow(mq.j.min(b));
    let Some(roots) = k_vectors(&kgrp, f, step, s, k + lam * (f - 1), lam * f, max_nodes) else { return Verdict::Cut };
    let budget = (p - 1) * nprime;
    let mut tw = Tower {
        p,
        pb: p.pow(b),
        j: mq.j,
        c,
        k,
        lam,
        budget,
        nprime,
        kgrp: &kgrp,
        patterns: patterns(p, budget),
        nodes: 0,
        max_nodes,
        cut: false,
    };
    for y in roots {
        if tw.descend(mq.j, &y) {
            return if tw.cut { Verdict::Cut } else { Verdict::Found };
        }
    }
    Verdict::Kill(tw.nodes)
}

fn run(inst: &Instance, max_nodes: u64, only_p: Option<i64>) -> (bool, String) {
    let (v, k, lam) = (inst.v as i64, inst.k as i64, inst.lam);
    let n = k - lam;
    let total = k + lam * (v - 1);
    let s = (total as f64).sqrt().round() as i64;
    if n <= 1 || s * s != total {
        return (false, "skip".into());
    }
    let shape: Vec<i64> = inst.shape.iter().map(|&m| m as i64).collect();
    let mut notes = Vec::new();
    for p in primes_of(n) {
        if only_p.is_some_and(|q| q != p) {
            continue;
        }
        let b = vp(n, p) / 2;
        if b == 0 || v % p != 0 {
            continue;
        }
        for mq in ma_quotients(&shape, p) {
            let name = format!("{}:{}:{:?}", p, mq.j, mq.d).replace(' ', "");
            match tower_search(inst, &mq, b, s, max_nodes) {
                Verdict::Kill(nodes) => return (true, format!("KILL {name} si{} {nodes}", mq.si)),
                Verdict::Found => notes.push(format!("{name}:found")),
                Verdict::Cut => notes.push(format!("{name}:cut")),
            }
        }
    }
    (false, format!("open {}", notes.join(" ")))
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
                let (killed, text) = run(&inst, max_nodes, None);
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
    let max_nodes: u64 = args[1].parse().unwrap();
    let threads: usize = args[2].parse().unwrap();
    let out = &args[3];
    let all = read(&args[0]);
    let t = std::time::Instant::now();
    // Optional sixth argument: validate only on these `exists` ids (default: every `exists` row).
    let vids: Option<HashSet<String>> = args
        .get(5)
        .map(|p| std::fs::read_to_string(p).unwrap().lines().map(|l| l.trim().to_string()).collect());
    let exists: Vec<Instance> = read(&args[0])
        .into_iter()
        .filter(|i| i.status == "exists" && vids.as_ref().is_none_or(|v| v.contains(&i.id)))
        .collect();
    let n_exists = exists.len();
    let wrong = parallel(exists, threads, max_nodes, None);
    assert!(wrong.is_empty(), "kills an Instance that exists: {wrong:?}");
    eprintln!("validation passed: {n_exists} existing Instances survive ({:.1?})", t.elapsed());
    let wanted: Option<HashSet<String>> = args
        .get(4)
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
    eprintln!(
        "pass done in {:.1?}: {} kills; n′ = 1 leaves failing C3: {}",
        t.elapsed(),
        kills.len(),
        C3FAIL_N1.load(Ordering::Relaxed)
    );
}
