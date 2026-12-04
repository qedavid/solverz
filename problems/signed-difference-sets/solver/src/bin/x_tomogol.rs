//! Mirror of Lean's `Tomography.tomoGoL` with the leaf `leafQ` (TomographyQuotSearch.lean), node for node.
//!
//! Input file (written by `solver/tomolat.py`): `p s c`, `nw`, nw lines of p integers (W), then per depth d = 0..=p:
//! `nr`, and nr rows `t P_d P_{d-1} … P_0` (each P p integers mod p). Modes:
//! `x_tomogol <file> count <cap>`: total nodes and the verdict (KILLED / FOUND / CAP);
//! `x_tomogol <file> front <m> <cap> [i…]`: the nodes m levels below the prefix i… (W indices, oldest first; default
//! empty) in search order, one line each:
//! `<subtree nodes> <index of W per level, oldest first>`, then the top's node count;
//! `x_tomogol <file> sym <reps file> <cap>`: levels 0 and 1 only over the indices in the reps file (scaling orbit
//! representatives), pairs that pass rows 0 and 1, one line `<subtree nodes> <i0> <i1>` each, then `total <nodes>`.

use std::env;
use std::fs;

struct Prob {
    p: usize,
    s: i64,
    c: i64,
    w: Vec<Vec<i64>>,
    rows: Vec<Vec<(i64, Vec<Vec<i64>>)>>, // per depth: (t, [P_d, P_{d-1}, …, P_0])
}

fn line_idx(p: usize, j: usize, x: usize) -> usize {
    let (a, b) = (x / p, x % p);
    if j == 0 { b } else { (a + (j - 1) * b) % p }
}

fn leaf_q(pr: &Prob, cur: &[usize]) -> bool {
    // cur oldest first: cur[j] is line j's vector
    let p = pr.p;
    for x in 0..p * p {
        let mut f: i64 = -pr.s;
        for j in 0..=p {
            f += pr.w[cur[j]][line_idx(p, j, x)];
        }
        if f.rem_euclid(p as i64) != 0 || f.abs() > (p as i64) * pr.c {
            return false;
        }
    }
    true
}

fn dot(a: &[i64], b: &[i64]) -> i64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

struct St {
    nodes: u64,
    cap: u64,
    capped: bool,
}

/// true when no completion passes
fn go(pr: &Prob, cur: &mut Vec<usize>, st: &mut St) -> bool {
    st.nodes += 1;
    if st.nodes > st.cap {
        st.capped = true;
        return true;
    }
    let d = cur.len();
    if d == pr.rows.len() {
        return !leaf_q(pr, cur);
    }
    let p = pr.p as i64;
    // targets: t − Σ_{i<d} P_i · cur[i]
    let tg: Vec<(&Vec<i64>, i64)> = pr.rows[d]
        .iter()
        .map(|(t, ps)| {
            let mut v = *t;
            for (k, pk) in ps.iter().enumerate().skip(1) {
                // ps[k] is P_{d-k}
                v -= dot(pk, &pr.w[cur[d - k]]);
            }
            (&ps[0], v)
        })
        .collect();
    for (yi, y) in pr.w.iter().enumerate() {
        if tg.iter().all(|(pv, t)| (dot(pv, y) - t).rem_euclid(p) == 0) {
            cur.push(yi);
            let r = go(pr, cur, st);
            cur.pop();
            if !r {
                return false;
            }
            if st.capped {
                return true;
            }
        }
    }
    true
}

fn front(pr: &Prob, cur: &mut Vec<usize>, m: usize, out: &mut Vec<Vec<usize>>, top: &mut u64) {
    if m == 0 {
        out.push(cur.clone());
        return;
    }
    *top += 1;
    let d = cur.len();
    if d == pr.rows.len() {
        return;
    }
    let p = pr.p as i64;
    let tg: Vec<(&Vec<i64>, i64)> = pr.rows[d]
        .iter()
        .map(|(t, ps)| {
            let mut v = *t;
            for (k, pk) in ps.iter().enumerate().skip(1) {
                v -= dot(pk, &pr.w[cur[d - k]]);
            }
            (&ps[0], v)
        })
        .collect();
    for (yi, y) in pr.w.iter().enumerate() {
        if tg.iter().all(|(pv, t)| (dot(pv, y) - t).rem_euclid(p) == 0) {
            cur.push(yi);
            front(pr, cur, m - 1, out, top);
            cur.pop();
        }
    }
}

fn read(path: &str) -> Prob {
    let txt = fs::read_to_string(path).expect("input");
    let mut it = txt.split_whitespace().map(|x| x.parse::<i64>().expect("int"));
    let mut nx = || it.next().expect("eof");
    let p = nx() as usize;
    let s = nx();
    let c = nx();
    let nw = nx() as usize;
    let w = (0..nw).map(|_| (0..p).map(|_| nx()).collect()).collect();
    let mut rows = Vec::new();
    for d in 0..=p {
        let nr = nx() as usize;
        let mut rd = Vec::new();
        for _ in 0..nr {
            let t = nx();
            let ps = (0..=d).map(|_| (0..p).map(|_| nx()).collect()).collect();
            rd.push((t, ps));
        }
        rows.push(rd);
    }
    Prob { p, s, c, w, rows }
}

fn main() {
    let a: Vec<String> = env::args().collect();
    let pr = read(&a[1]);
    match a[2].as_str() {
        "count" => {
            let cap: u64 = a[3].parse::<f64>().unwrap() as u64;
            let mut st = St { nodes: 0, cap, capped: false };
            let r = go(&pr, &mut Vec::new(), &mut st);
            let v = if st.capped { "CAP" } else if r { "KILLED" } else { "FOUND" };
            println!("{} {}", st.nodes, v);
        }
        "front" => {
            let m: usize = a[3].parse().unwrap();
            let cap: u64 = a[4].parse::<f64>().unwrap() as u64;
            let mut out = Vec::new();
            let mut top = 0;
            let mut pre: Vec<usize> = a[5..].iter().map(|x| x.parse().unwrap()).collect();
            front(&pr, &mut pre, m, &mut out, &mut top);
            for pre in &out {
                let mut st = St { nodes: 0, cap, capped: false };
                let mut cur = pre.clone();
                let r = go(&pr, &mut cur, &mut st);
                assert!(!st.capped, "subtree over cap");
                assert!(r, "a completion passes");
                let ix: Vec<String> = pre.iter().map(|x| x.to_string()).collect();
                println!("{} {}", st.nodes, ix.join(" "));
            }
            println!("top {}", top);
        }
        "sym" => {
            let reps: Vec<usize> = fs::read_to_string(&a[3]).unwrap().split_whitespace()
                .map(|x| x.parse().unwrap()).collect();
            let cap: u64 = a[4].parse::<f64>().unwrap() as u64;
            let p = pr.p as i64;
            let holds = |d: usize, cur: &[usize], y: usize| -> bool {
                pr.rows[d].iter().all(|(t, ps)| {
                    let mut v = *t;
                    for (k, pk) in ps.iter().enumerate().skip(1) {
                        v -= dot(pk, &pr.w[cur[d - k]]);
                    }
                    (dot(&ps[0], &pr.w[y]) - v).rem_euclid(p) == 0
                })
            };
            let mut total: u64 = 0;
            for &i0 in &reps {
                if !holds(0, &[], i0) { continue; }
                for &i1 in &reps {
                    if !holds(1, &[i0], i1) { continue; }
                    let mut st = St { nodes: 0, cap, capped: false };
                    let mut cur = vec![i0, i1];
                    let r = go(&pr, &mut cur, &mut st);
                    if st.capped { println!("CAP {} {}", i0, i1); println!("total CAP"); return; }
                    if !r { println!("FOUND {} {}", i0, i1); println!("total FOUND"); return; }
                    total += st.nodes;
                    println!("{} {} {}", st.nodes, i0, i1);
                }
            }
            println!("total {}", total);
        }
        _ => panic!("mode"),
    }
}
