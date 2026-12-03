//! Exploration (P17, I25's second engine): A7's coset search, node for node the Lean
//! `CosetSearch.valSearch` (and `a7rows.py`'s `Search`): values constant on the cycles of
//! y ↦ t·y on H = ∏ ℤ_dᵢ, classes largest first, shifted values u = x + c tried low to high,
//! cut by `spanN`/`keepN`, leaves by `leafOK` and the correlation at every nonzero root.
//! With `q res` the values are filtered by u ≡ res (mod q) (`valSearchR`).
//!
//! Usage:
//!   x_a7_coset search <instances.csv> <tasks> <max_nodes> [threads]
//!     tasks: lines `id d1,d2,… t [q res]`; prints
//!     `id ds t r nodes iters leaves NONE|CUT|FOUND <class values>`.
//!     With A7_FOURIER=1 (exploration only, not the Lean search): nodes are also cut when a character
//!     sum cannot reach |χ(a)|² = n (`Fourier`); node counts then differ from the Lean search's.
//!   x_a7_coset split <instances.csv> <tasks> <node_cap> [threads]
//!     for NONE tasks: the depth and slice cuts `a7rows.split` would choose (cost per frontier node
//!     nodes + iters/2 + leaves·r²/20 ≤ node_cap); prints `id ds t d cuts total_cost`.

use signed_difference_sets::instances::read;
use std::sync::{Arc, Mutex};

fn digits(mut x: usize, ds: &[usize]) -> Vec<usize> {
    let mut out = vec![0; ds.len()];
    for i in (0..ds.len()).rev() {
        out[i] = x % ds[i];
        x /= ds[i];
    }
    out
}

fn number(dg: &[usize], ds: &[usize]) -> usize {
    dg.iter().zip(ds).fold(0, |x, (&a, &d)| x * d + a)
}

struct Search {
    cls: Vec<(usize, i64)>,
    ws: Vec<Vec<Vec<i64>>>,
    c: i64,
    t: i64,
    k: i64,
    qn: i64,
    st: i64,
    r: usize,
    filt: Option<(i64, i64)>,
    nodes: u64,
    iters: u64,
    leaves: u64,
    cap: u64,
    found: Option<Vec<i64>>,
    four: Option<Fourier>,
}

/// Exploration-only pruning (`fsearch`): for every nontrivial character χ of H a vector meeting the
/// demands has |χ(a)|² = n; the unassigned classes j ≥ i add at most √((QN − sq)·Σ_{j≥i} |χ(C_j)|²/z_j)
/// (Cauchy–Schwarz), so a node whose partial |χ| is farther than that from √n is cut.
struct Fourier {
    nch: usize,
    cv: Vec<f64>,   // [class][char][re, im]: χ(class) = Σ_{y ∈ class} χ(y)
    wsuf: Vec<f64>, // [i][char]: Σ_{j ≥ i} |χ(C_j)|² / z_j
    part: Vec<f64>, // [depth][char][re, im]
    rootn: f64,
    cuts: u64,
}

fn sub(a: i64, b: i64) -> i64 {
    (a - b).max(0)
}

impl Search {
    fn new(ds: &[usize], v: usize, k: usize, lam: i64, t: usize, s: i64, filt: Option<(i64, i64)>) -> Self {
        let h: usize = ds.iter().product();
        let c = (v / h) as i64;
        let sc: Vec<usize> = (0..h)
            .map(|y| number(&digits(y, ds).iter().zip(ds).map(|(&a, &d)| a * (t % d) % d).collect::<Vec<_>>(), ds))
            .collect();
        let mut lab = vec![usize::MAX; h];
        for x in 0..h {
            if lab[x] != usize::MAX {
                continue;
            }
            lab[x] = x;
            let mut y = sc[x];
            while y != x {
                lab[y] = x;
                y = sc[y];
            }
        }
        let roots: Vec<usize> = (0..h).filter(|&y| lab[y] == y).collect();
        let mut size = vec![0i64; h];
        for y in 0..h {
            size[lab[y]] += 1;
        }
        let mut cls: Vec<(usize, i64)> = roots.iter().map(|&r| (r, size[r])).collect();
        cls.sort_by_key(|&(_, z)| std::cmp::Reverse(z)); // stable: `insertion_sort`
        let mut pos = vec![usize::MAX; h];
        for (i, &(r, _)) in cls.iter().enumerate() {
            pos[r] = i;
        }
        let rr = cls.len();
        let add = |y: usize, g: usize| {
            let (a, b) = (digits(y, ds), digits(g, ds));
            number(&a.iter().zip(&b).zip(ds).map(|((&x, &y), &d)| (x + y) % d).collect::<Vec<_>>(), ds)
        };
        let mut ws = Vec::new();
        for &g in &roots {
            if g == 0 {
                continue;
            }
            let mut w = vec![vec![0i64; rr]; rr];
            for y in 0..h {
                w[pos[lab[y]]][pos[lab[add(y, g)]]] += 1;
            }
            ws.push(w);
        }
        let four = if std::env::var("A7_FOURIER").is_ok() {
            let nch = h - 1;
            let mut cv = vec![0f64; rr * nch * 2];
            for y in 0..h {
                let j = pos[lab[y]];
                let dy = digits(y, ds);
                for g in 1..h {
                    let dg = digits(g, ds);
                    let ph: f64 = dy.iter().zip(&dg).zip(ds).map(|((&a, &b), &d)| (a * b % d) as f64 / d as f64).sum();
                    let ang = 2.0 * std::f64::consts::PI * ph;
                    cv[(j * nch + g - 1) * 2] += ang.cos();
                    cv[(j * nch + g - 1) * 2 + 1] += ang.sin();
                }
            }
            let mut wsuf = vec![0f64; (rr + 1) * nch];
            for i in (0..rr).rev() {
                for ch in 0..nch {
                    let (re, im) = (cv[(i * nch + ch) * 2], cv[(i * nch + ch) * 2 + 1]);
                    wsuf[i * nch + ch] = wsuf[(i + 1) * nch + ch] + (re * re + im * im) / cls[i].1 as f64;
                }
            }
            let n = (k as i64 + lam * (c - 1)) - lam * c;
            Some(Fourier { nch, cv, wsuf, part: vec![0f64; (rr + 1) * nch * 2], rootn: (n as f64).sqrt(), cuts: 0 })
        } else {
            None
        };
        Search {
            four,
            cls,
            ws,
            c,
            t: lam * c,
            k: k as i64,
            qn: (k as i64 + lam * (c - 1)).max(0),
            st: (s + c * h as i64).max(0),
            r: rr,
            filt,
            nodes: 0,
            iters: 0,
            leaves: 0,
            cap: u64::MAX,
            found: None,
        }
    }

    fn span(&self, z: i64, rem: i64, su: i64) -> (i64, i64) {
        let c = self.c;
        let a = sub(sub(self.st, su), 2 * c * sub(rem, z));
        let lo = (a + z - 1) / z;
        let hi = (2 * c).min(sub(self.st, su) / z);
        (lo, sub(hi + 1, lo))
    }

    fn keep(&self, z: i64, rem: i64, su: i64, sq: i64, u: i64) -> bool {
        let c = self.c;
        let su2 = su + z * u;
        let d = (c - u).abs();
        let sq2 = sq + z * d * d;
        let r = sub(rem, z);
        let e = (c * r - sub(self.st, su2)).abs();
        let ok = sq2 <= self.qn && su2 <= self.st && self.st <= su2 + 2 * c * r && e * e <= r * sub(self.qn, sq2);
        ok && self.filt.map_or(true, |(q, res)| u % q == res)
    }

    /// Fourier test for the child of depth `i` with value `x` on class `i` and squares `sq2` so far:
    /// writes the partial character sums of depth i + 1; false when some χ cannot reach |χ(a)| = √n.
    fn fourier_ok(&mut self, i: usize, x: i64, sq2: i64) -> bool {
        let qn = self.qn;
        let Some(f) = self.four.as_mut() else { return true };
        let rest = ((qn - sq2).max(0)) as f64;
        let xf = x as f64;
        let mut ok = true;
        for ch in 0..f.nch {
            let a = (i * f.nch + ch) * 2;
            let b = ((i + 1) * f.nch + ch) * 2;
            let re = f.part[a] + xf * f.cv[a];
            let im = f.part[a + 1] + xf * f.cv[a + 1];
            f.part[b] = re;
            f.part[b + 1] = im;
            let m = (re * re + im * im).sqrt();
            let bound = (rest * f.wsuf[(i + 1) * f.nch + ch]).sqrt();
            let eps = 1e-7 * (1.0 + m + bound + f.rootn);
            if m > f.rootn + bound + eps || m + bound < f.rootn - eps {
                ok = false;
                break;
            }
        }
        if !ok {
            f.cuts += 1;
        }
        ok
    }

    /// `valSearch` from the node; true when every leaf below is killed. Stops at the cap.
    #[allow(clippy::too_many_arguments)]
    fn run(&mut self, i: usize, rem: i64, pre: &mut Vec<i64>, su: i64, sq: i64, ab: i64, mm: i64) -> bool {
        self.nodes += 1;
        if self.nodes > self.cap {
            return true;
        }
        if i == self.r {
            let k = self.k;
            if !(su == self.st && sq == self.qn && ab <= k && k <= mm && (k - ab) % 2 == 0) {
                return true;
            }
            self.leaves += 1;
            let xs: Vec<i64> = pre.iter().map(|&u| u - self.c).collect();
            let killed = self.ws.iter().any(|w| {
                let corr: i64 = (0..self.r).map(|a| xs[a] * (0..self.r).map(|b| w[a][b] * xs[b]).sum::<i64>()).sum();
                corr != self.t
            });
            if !killed && self.found.is_none() {
                self.found = Some(xs);
            }
            return killed;
        }
        let z = self.cls[i].1;
        let (lo, m) = self.span(z, rem, su);
        let c = self.c;
        for u in lo..lo + m {
            self.iters += 1;
            if !self.keep(z, rem, su, sq, u) {
                continue;
            }
            let d = (c - u).abs();
            let mmv = if u % 2 == 0 { c } else { (c - 1).max(0) };
            if self.four.is_some() && !self.fourier_ok(i, u - c, sq + z * d * d) {
                continue;
            }
            pre.push(u);
            let ok = self.run(i + 1, sub(rem, z), pre, su + z * u, sq + z * d * d, ab + z * d, mm + z * mmv);
            pre.pop();
            if !ok || self.nodes > self.cap {
                return ok;
            }
        }
        true
    }

    fn root_rem(&self) -> i64 {
        self.cls.iter().map(|&(_, z)| z).sum()
    }

    /// `frontier`: the uncut nodes `d` levels down, as (i, rem, pre, su, sq, ab, mm).
    fn frontier(&self, d: usize) -> Vec<(usize, i64, Vec<i64>, i64, i64, i64, i64)> {
        let mut cur = vec![(0usize, self.root_rem(), Vec::new(), 0i64, 0i64, 0i64, 0i64)];
        for _ in 0..d {
            let mut nxt = Vec::new();
            for nd in cur {
                let (i, rem, pre, su, sq, ab, mm) = nd;
                if i == self.r {
                    nxt.push((i, rem, pre, su, sq, ab, mm));
                    continue;
                }
                let z = self.cls[i].1;
                let (lo, m) = self.span(z, rem, su);
                for u in lo..lo + m {
                    if self.keep(z, rem, su, sq, u) {
                        let dd = (self.c - u).abs();
                        let mmv = if u % 2 == 0 { self.c } else { (self.c - 1).max(0) };
                        let mut p = pre.clone();
                        p.push(u);
                        nxt.push((i + 1, sub(rem, z), p, su + z * u, sq + z * dd * dd, ab + z * dd, mm + z * mmv));
                    }
                }
            }
            cur = nxt;
        }
        cur
    }
}

struct Task {
    id: String,
    ds: Vec<usize>,
    t: usize,
    filt: Option<(i64, i64)>,
}

fn tasks(path: &str) -> Vec<Task> {
    std::fs::read_to_string(path)
        .unwrap()
        .lines()
        .filter_map(|l| {
            let f: Vec<&str> = l.split_whitespace().collect();
            (f.len() >= 3).then(|| Task {
                id: f[0].to_string(),
                ds: f[1].split(',').map(|x| x.parse().unwrap()).collect(),
                t: f[2].parse().unwrap(),
                filt: (f.len() >= 5).then(|| (f[3].parse().unwrap(), f[4].parse().unwrap())),
            })
        })
        .collect()
}

fn make(insts: &[signed_difference_sets::instances::Instance], tk: &Task) -> Search {
    let inst = insts.iter().find(|i| i.id == tk.id).expect("id");
    let total = inst.k as i64 + inst.lam * (inst.v as i64 - 1);
    let s = (total as f64).sqrt().round() as i64;
    assert_eq!(s * s, total, "{}: C1", tk.id);
    Search::new(&tk.ds, inst.v, inst.k, inst.lam, tk.t, s, tk.filt)
}

fn head(tk: &Task) -> String {
    let f = tk.filt.map_or(String::new(), |(q, r)| format!(" mod{q}={r}"));
    format!("{} {} {}{f}", tk.id, tk.ds.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","), tk.t)
}

fn cost(n: u64, it: u64, lv: u64, r: usize) -> f64 {
    n as f64 + it as f64 / 2.0 + lv as f64 * (r * r) as f64 / 20.0
}

fn do_search(insts: &[signed_difference_sets::instances::Instance], tk: &Task, cap: u64) -> String {
    let mut s = make(insts, tk);
    s.cap = cap;
    let t0 = std::time::Instant::now();
    let rem = s.root_rem();
    let mut pre = Vec::new();
    let ok = s.run(0, rem, &mut pre, 0, 0, 0, 0);
    let verdict = if s.nodes > cap {
        "CUT".to_string()
    } else if ok {
        "NONE".to_string()
    } else {
        format!("FOUND {:?}", s.found.clone().unwrap()).replace(' ', "").replacen("FOUND", "FOUND ", 1)
    };
    format!(
        "{} r={} nodes={} iters={} leaves={} cost={:.0} {verdict} {:.1?}",
        head(tk),
        s.r,
        s.nodes,
        s.iters,
        s.leaves,
        cost(s.nodes, s.iters, s.leaves, s.r),
        t0.elapsed()
    )
}

fn do_split(insts: &[signed_difference_sets::instances::Instance], tk: &Task, cap: f64) -> String {
    let base = make(insts, tk);
    let r = base.r;
    for d in 1..=r {
        let fr = base.frontier(d);
        let mut costs = Vec::with_capacity(fr.len());
        let mut too_big = false;
        for (i, rem, pre, su, sq, ab, mm) in fr.iter().cloned() {
            let mut s = make(insts, tk);
            let mut p = pre;
            let ok = s.run(i, rem, &mut p, su, sq, ab, mm);
            assert!(ok, "{}: vector below a frontier node", tk.id);
            let c = cost(s.nodes, s.iters, s.leaves, r);
            if c > cap {
                too_big = true;
                break;
            }
            costs.push(c);
        }
        if too_big {
            continue;
        }
        let mut cuts = vec![0usize];
        let mut acc = 0.0;
        for (i, &c) in costs.iter().enumerate() {
            if acc + c > cap && i > *cuts.last().unwrap() {
                cuts.push(i);
                acc = 0.0;
            }
            acc += c;
        }
        cuts.push(costs.len());
        let total: f64 = costs.iter().sum();
        return format!("{} d={d} cuts={:?} total={total:.0}", head(tk), cuts).replace(", ", ",");
    }
    format!("{} NOSPLIT", head(tk))
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let insts = Arc::new(read(&a[2]));
    let todo = tasks(&a[3]);
    let lim: f64 = a[4].parse().unwrap();
    let threads: usize = a.get(5).map(|x| x.parse().unwrap()).unwrap_or(1);
    let mode = a[1].clone();
    let n = todo.len();
    let queue = Arc::new(Mutex::new(todo.into_iter().enumerate().rev().collect::<Vec<_>>()));
    let results = Arc::new(Mutex::new(vec![String::new(); n]));
    let hs: Vec<_> = (0..threads)
        .map(|_| {
            let (queue, results, insts, mode) = (queue.clone(), results.clone(), insts.clone(), mode.clone());
            std::thread::spawn(move || loop {
                let Some((i, tk)) = queue.lock().unwrap().pop() else { break };
                let line = if mode == "split" { do_split(&insts, &tk, lim) } else { do_search(&insts, &tk, lim as u64) };
                eprintln!("{line}");
                results.lock().unwrap()[i] = line;
            })
        })
        .collect();
    for h in hs {
        h.join().unwrap();
    }
    for l in results.lock().unwrap().iter() {
        println!("{l}");
    }
}
