//! All alpha in Z[zeta_d] (power basis, phi(d) coordinates) with alpha * conj(alpha) = n (H90 refuter, own code).
//! Fincke-Pohst over the trace form x^T G x (G_ab = c_d(a - b)), f64 pruning with a relaxed radius, exact integer leaf check
//! (x^T G x == phi(d) n, then alpha * conj(alpha) == n mod Phi_d). usage: fpl <d> <n> [node cap]
fn gcd(a: i64, b: i64) -> i64 { if b == 0 { a.abs() } else { gcd(b, a % b) } }
fn phi(n: i64) -> i64 { (1..=n).filter(|&k| gcd(k, n) == 1).count() as i64 }
fn mobius(n: i64) -> i64 {
    let (mut m, mut r, mut p) = (n, 1, 2);
    while p * p <= m { if m % p == 0 { m /= p; if m % p == 0 { return 0; } r = -r; } p += 1; }
    if m > 1 { r = -r; }
    r
}
fn ram(d: i64, m: i64) -> i64 { let m = m.rem_euclid(d); let g = if m == 0 { d } else { gcd(d, m) }; mobius(d / g) * phi(d) / phi(d / g) }
fn cyclo(d: i64) -> Vec<i64> {
    let mut num = vec![0i64; d as usize + 1]; num[0] = -1; num[d as usize] = 1;
    for e in 1..d { if d % e == 0 {
        let den = cyclo(e); let mut q = vec![0i64; num.len() - den.len() + 1];
        for i in (0..q.len()).rev() { q[i] = num[i + den.len() - 1]; for j in 0..den.len() { num[i + j] -= q[i] * den[j]; } }
        num = q;
    } }
    num
}
fn reduce(p: &mut Vec<i128>, c: &[i64]) {
    let m = c.len() - 1;
    for i in (m..p.len()).rev() { let t = p[i]; if t != 0 { for j in 0..=m { p[i - m + j] -= t * c[j] as i128; } } }
    p.truncate(m);
}
/// alpha * conj(alpha) == n in Z[zeta_d], exact; conj(zeta^j) = zeta^(d - j)
fn check(x: &[i64], c: &[i64], n: i64, d: i64) -> bool {
    let (du, mm) = (d as usize, x.len());
    let mut cj = vec![0i128; du];
    for j in 0..mm { cj[(du - j) % du] += x[j] as i128; }
    reduce(&mut cj, c);
    cj.resize(mm, 0);
    let mut pr = vec![0i128; 2 * mm];
    for i in 0..mm { if x[i] != 0 { for j in 0..mm { pr[i + j] += x[i] as i128 * cj[j]; } } }
    reduce(&mut pr, c);
    pr[0] == n as i128 && pr[1..].iter().all(|&t| t == 0)
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let d: i64 = a[1].parse().unwrap(); let n: i64 = a[2].parse().unwrap();
    let cap: u64 = if a.len() > 3 { a[3].parse().unwrap() } else { 20_000_000_000 };
    let m = phi(d) as usize; let c = cyclo(d); assert_eq!(c.len() - 1, m);
    let g: Vec<Vec<i64>> = (0..m).map(|i| (0..m).map(|j| ram(d, i as i64 - j as i64)).collect()).collect();
    // LDL^T: Q(x) = sum_i D_i (x_i + sum_{j>i} U_ij x_j)^2
    let mut dd = vec![0f64; m]; let mut u = vec![vec![0f64; m]; m];
    for i in 0..m {
        dd[i] = g[i][i] as f64 - (0..i).map(|k| dd[k] * u[k][i] * u[k][i]).sum::<f64>();
        assert!(dd[i] > 0.0);
        for j in i + 1..m { u[i][j] = (g[i][j] as f64 - (0..i).map(|k| dd[k] * u[k][i] * u[k][j]).sum::<f64>()) / dd[i]; }
    }
    let target = (m as i64) * n;
    let bound = target as f64 * (1.0 + 1e-9) + 1e-6;
    let mut x = vec![0i64; m]; let mut nodes = 0u64; let mut out: Vec<Vec<i64>> = vec![]; let mut capped = false;
    fn rec(i: usize, r: f64, m: usize, dd: &[f64], u: &[Vec<f64>], g: &[Vec<i64>], c: &[i64], n: i64, d: i64, target: i64,
           x: &mut Vec<i64>, nodes: &mut u64, cap: u64, capped: &mut bool, out: &mut Vec<Vec<i64>>) {
        let ctr: f64 = -(i + 1..m).map(|j| u[i][j] * x[j] as f64).sum::<f64>();
        let w = (r.max(0.0) / dd[i]).sqrt() * (1.0 + 1e-9) + 1e-7;
        let (lo, hi) = ((ctr - w).floor() as i64, (ctr + w).ceil() as i64);
        for xi in lo..=hi {
            *nodes += 1; if *nodes > cap { *capped = true; return; }
            let t = xi as f64 - ctr; let nr = r - dd[i] * t * t;
            if nr < -1e-6 * (1.0 + target as f64) { continue; }
            x[i] = xi;
            if i == 0 {
                let mut q: i64 = 0;
                for p in 0..m { for s in 0..m { q += x[p] * g[p][s] * x[s]; } }
                if q != target { continue; }
                if check(x, c, n, d) { out.push(x.clone()); }
            } else { rec(i - 1, nr, m, dd, u, g, c, n, d, target, x, nodes, cap, capped, out); if *capped { return; } }
        }
        x[i] = 0;
    }
    rec(m - 1, bound, m, &dd, &u, &g, &c, n, d, target, &mut x, &mut nodes, cap, &mut capped, &mut out);
    println!("# d={} n={} phi={} nodes={} count={} {}", d, n, m, nodes, out.len(), if capped { "CAPPED" } else { "COMPLETE" });
    for v in &out { println!("{}", v.iter().map(|t| t.to_string()).collect::<Vec<_>>().join(" ")); }
}
