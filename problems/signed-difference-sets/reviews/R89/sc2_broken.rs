// R5 refuter: independent SC2 recomputation (no ILP, exact arithmetic). U = Z_{2^b} x Z_2^r, c = v/|U|, n = 4^e.
// Slices: Omega = <z> x Z_2^r (z of order 2 in Z_{2^b}), L = 2^(b-1) slices. For each theta on Omega with theta(z) = -1,
// exactly one slice has theta(F_j) = +-2^e, the others 0 (F = c - Dbar, entries 0..2c). Slice masses M on Z_L have
// psi_r(M) = 2^e zeta_L^(r E_d) (d = ord psi_r), exact in Z[zeta_L]. minB(M,h) = least sum (F-c)_+ over all slices
// F: Omega -> [0,2c] (full enumeration) with exactly h active directions; optional P-filter sum (c-F)_+ <= |P|.
// Kill iff no profile admits h_j, sum h_j = 2^r, sum minB <= |N|. Prints the verdict and the number of profiles.
use std::collections::HashMap; use std::io::{self, BufRead};
fn main() {
  let pfilter = std::env::args().nth(1).map(|x| x == "P").unwrap_or(false);
  for line in io::stdin().lock().lines() {
    let line = line.unwrap(); if line.trim().is_empty() || line.starts_with('#') { continue; }
    let f: Vec<&str> = line.split_whitespace().collect();
    let id = f[0]; let p: Vec<i64> = f[1..7].iter().map(|x| x.parse().unwrap()).collect();
    let (v, k, lam, b, r, c) = (p[0], p[1], p[2], p[3] as u32, p[4] as u32, p[5]);
    assert_eq!(v, c << (b + r));
    let n = k - lam; let mut e = 0; while 4i64.pow(e) < n { e += 1; } assert_eq!(4i64.pow(e), n);
    let s2 = n + lam * v; let mut s = (s2 as f64).sqrt() as i64; while s * s > s2 { s -= 1; } while (s + 1) * (s + 1) <= s2 { s += 1; } assert_eq!(s * s, s2);
    let nn = (k - s) / 2 - std::env::var("BROKEN").ok().map(|x| x.parse::<i64>().unwrap()).unwrap_or(0); let pp = (k + s) / 2; assert_eq!((k - s) % 2, 0);
    let two_e = 1i64 << e; let q = 1usize << (r + 1); let nd = 1usize << r; let l = 1usize << (b - 1);
    // theta signs: point x = (x0, x'), bits: x0 = bit 0, x' = bits 1..; direction a in Z_2^r
    let sign = |a: usize, x: usize| -> i64 { let par = (x & 1) as u32 + ((a & (x >> 1)).count_ones()); if par % 2 == 0 { 1 } else { -1 } };
    // enumerate all slices
    let base = (2 * c + 1) as usize; let total = base.pow(q as u32);
    let mut minb: HashMap<(i64, usize), i64> = HashMap::new();
    let mut fv = vec![0i64; q];
    for idx in 0..total {
      let mut t = idx; for i in 0..q { fv[i] = (t % base) as i64; t /= base; }
      let mut h = 0; let mut ok = true;
      for a in 0..nd { let th: i64 = (0..q).map(|x| sign(a, x) * fv[x]).sum(); if th == 0 { } else if th.abs() == two_e { h += 1; } else { ok = false; break; } }
      if !ok { continue; }
      let pb: i64 = fv.iter().map(|&x| (c - x).max(0)).sum(); if pfilter && pb > pp { continue; }
      let nb: i64 = fv.iter().map(|&x| (x - c).max(0)).sum(); let m: i64 = fv.iter().sum();
      let ent = minb.entry((m, h)).or_insert(i64::MAX); if nb < *ent { *ent = nb; }
    }
    // profiles: choose E_d for each d | L, d >= 2
    let ds: Vec<usize> = (1..=b - 1).map(|i| 1usize << i).collect();
    let half = std::cmp::max(l / 2, 1);
    let zpow = |x: usize| -> (usize, i64) { let x = x % l; if l == 1 { (0, 1) } else if x >= l / 2 { (x - l / 2, -1) } else { (x, 1) } };
    let mut profiles: Vec<Vec<i64>> = vec![]; let mut choice = vec![0usize; ds.len()];
    loop {
      // psi_r(M) = 2^e zeta_L^(r E_d), d = L / gcd(r, L)
      let mut mv = vec![0i64; l]; let mut good = true;
      for j in 0..l {
        let mut acc = vec![0i64; half]; acc[0] += v - s;
        for rr in 1..l { let g = gcd(rr, l); let d = l / g; let di = ds.iter().position(|&x| x == d).unwrap();
          let ex = (rr * choice[di] + l * l - (rr * j) % l) % l; let (pos, sg) = zpow(ex); acc[pos] += sg * two_e; }
        if acc[1..].iter().any(|&x| x != 0) || acc[0] % (l as i64) != 0 || acc[0] < 0 { good = false; break; }
        mv[j] = acc[0] / l as i64;
      }
      if good { let mut m2 = mv.clone(); m2.sort(); profiles.push(m2); }
      // next choice: E_2 in {0,1}, E_d in 0..d
      let mut i = 0; loop { if i == ds.len() { break; } choice[i] += 1; if choice[i] < ds[i] { break; } choice[i] = 0; i += 1; }
      if i == ds.len() { break; }
    }
    profiles.sort(); profiles.dedup();
    let mut open = false;
    'pr: for prof in &profiles {
      let mut best: HashMap<usize, i64> = HashMap::new(); best.insert(0, 0);
      for &m in prof { let mut nb: HashMap<usize, i64> = HashMap::new();
        for (&hh, &bb) in &best { for h in 0..=(nd - hh) { if let Some(&x) = minb.get(&(m, h)) { if bb + x <= nn { let e2 = nb.entry(hh + h).or_insert(i64::MAX); if bb + x < *e2 { *e2 = bb + x; } } } } }
        best = nb; }
      if best.contains_key(&nd) { open = true; break 'pr; }
    }
    println!("{}\tv={} k={} lam={} U=Z{}xZ2^{} c={}\te={} |N|={} profiles={} slices(M,h)={}\t{}", id, v, k, lam, 1u64 << b, r, c, e, nn, profiles.len(), minb.len(), if open { "open" } else { "KILL" });
  }
}
fn gcd(a: usize, b: usize) -> usize { if b == 0 { a } else { gcd(b, a % b) } }
