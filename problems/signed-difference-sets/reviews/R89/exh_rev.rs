// R5 refuter: independent orbit exhaust. For each input line "id v k lam ms gens": D = G - X, X = Z + 2N constant on
// orbits of the multiplier group <gens>, X X^(-1) = n + mu G checked at one representative per orbit (it is T-invariant).
// Every solution is re-checked as D D^(-1) = n + lam G on the full group. Prints solutions found (capped) and nodes.
use std::io::{self, BufRead};
fn isqrt(x: i64) -> i64 { let mut r = (x as f64).sqrt() as i64; while r * r > x { r -= 1; } while (r + 1) * (r + 1) <= x { r += 1; } r }
struct S { r: usize, sz: Vec<usize>, c: Vec<i64>, cap: Vec<i64>, reach: Vec<Vec<bool>>, zc: usize, mc: usize,
  w: Vec<i64>, nodes: u64, sols: Vec<Vec<i64>>, maxsol: usize, nodecap: u64 }
impl S {
  fn idx(&self, i: usize, j: usize, q: usize) -> usize { (i * self.r + j) * self.r + q }
  fn rec(&mut self, i: usize, a: &Vec<i64>, zr: usize, mr: usize) {
    if self.sols.len() >= self.maxsol || self.nodes >= self.nodecap { return; }
    self.nodes += 1;
    if !self.reach[i][zr * (self.mc + 1) + mr] { return; }
    if i == self.r { if a.iter().zip(&self.cap).all(|(x, y)| x == y) { self.sols.push(self.w.clone()); } return; }
    let sz = self.sz[i];
    for &wt in &[2i64, 1, 0] {
      let (dz, dm) = match wt { 2 => (0, sz), 1 => (sz, 0), _ => (0, 0) };
      if dz > zr || dm > mr { continue; }
      let mut b = a.clone(); let mut ok = true;
      if wt > 0 {
        for q in 0..self.r {
          let mut add = wt * wt * self.c[self.idx(i, i, q)];
          for j in 0..i { if self.w[j] > 0 { add += wt * self.w[j] * (self.c[self.idx(i, j, q)] + self.c[self.idx(j, i, q)]); } }
          b[q] += add; if b[q] > self.cap[q] { ok = false; break; }
        }
      }
      if !ok { continue; }
      self.w[i] = wt; self.rec(i + 1, &b, zr - dz, mr - dm); self.w[i] = 0;
    }
  }
}
fn main() {
  let args: Vec<String> = std::env::args().collect();
  let nodecap: u64 = args.get(1).map(|x| x.parse().unwrap()).unwrap_or(200_000_000);
  let maxsol: usize = args.get(2).map(|x| x.parse().unwrap()).unwrap_or(1);
  for line in io::stdin().lock().lines() {
    let line = line.unwrap(); if line.starts_with('#') || line.trim().is_empty() { continue; }
    let f: Vec<&str> = line.split_whitespace().collect();
    let id = f[0]; let v: usize = f[1].parse().unwrap(); let k: i64 = f[2].parse().unwrap(); let lam: i64 = f[3].parse().unwrap();
    let ms: Vec<usize> = f[4].split(',').map(|x| x.parse().unwrap()).collect();
    let gens: Vec<usize> = f[5].split(',').map(|x| x.parse().unwrap()).collect();
    assert_eq!(ms.iter().product::<usize>(), v);
    let n = k - lam; let s = isqrt(n + lam * v as i64); assert_eq!(s * s, n + lam * v as i64);
    let mu = v as i64 - 2 * s + lam; assert!((k - s) % 2 == 0);
    let zc = (v as i64 - k) as usize; let mc = ((k - s) / 2) as usize;
    // element <-> tuple, mixed radix, first factor most significant
    let dec = |mut x: usize| -> Vec<usize> { let mut t = vec![0; ms.len()]; for p in (0..ms.len()).rev() { t[p] = x % ms[p]; x /= ms[p]; } t };
    let enc = |t: &Vec<usize>| -> usize { let mut x = 0; for p in 0..ms.len() { x = x * ms[p] + t[p] % ms[p]; } x };
    let sub = |a: usize, b: usize| -> usize { let (ta, tb) = (dec(a), dec(b)); enc(&(0..ms.len()).map(|p| (ta[p] + ms[p] - tb[p]) % ms[p]).collect()) };
    let mulc = |t: usize, a: usize| -> usize { let ta = dec(a); enc(&ta.iter().zip(&ms).map(|(x, m)| (x * (t % m)) % m).collect()) };
    // orbits by BFS
    let mut orb = vec![usize::MAX; v]; let mut orbits: Vec<Vec<usize>> = vec![];
    for x in 0..v { if orb[x] != usize::MAX { continue; } let id_o = orbits.len(); let mut st = vec![x]; let mut o = vec![]; orb[x] = id_o;
      while let Some(y) = st.pop() { o.push(y); for &t in &gens { let z = mulc(t, y); if orb[z] == usize::MAX { orb[z] = id_o; st.push(z); } } }
      o.sort(); orbits.push(o); }
    // order: size descending, ties by smallest element
    let mut ord: Vec<usize> = (0..orbits.len()).collect(); ord.sort_by(|&a, &b| orbits[b].len().cmp(&orbits[a].len()).then(orbits[b][0].cmp(&orbits[a][0]))); if std::env::var("REV").is_ok() { ord.reverse(); }
    let r = orbits.len(); let mut pos = vec![0; r]; for (p, &o) in ord.iter().enumerate() { pos[o] = p; }
    let os: Vec<Vec<usize>> = ord.iter().map(|&o| orbits[o].clone()).collect();
    let reps: Vec<usize> = os.iter().map(|o| o[0]).collect();
    let mut c = vec![0i64; r * r * r];
    for i in 0..r { for &x in &os[i] { for q in 0..r { let y = sub(x, reps[q]); let j = pos[orb[y]]; c[(i * r + j) * r + q] += 1; } } }
    let cap: Vec<i64> = reps.iter().map(|&g| if g == 0 { n + mu } else { mu }).collect();
    let sz: Vec<usize> = os.iter().map(|o| o.len()).collect();
    let mut reach = vec![vec![false; (zc + 1) * (mc + 1)]; r + 1]; reach[r][0] = true;
    for i in (0..r).rev() { for a in 0..=zc { for b in 0..=mc { let p = a * (mc + 1) + b;
      reach[i][p] = reach[i + 1][p] || (a >= sz[i] && reach[i + 1][(a - sz[i]) * (mc + 1) + b]) || (b >= sz[i] && reach[i + 1][a * (mc + 1) + b - sz[i]]); } } }
    let mut st = S { r, sz: sz.clone(), c, cap, reach, zc, mc, w: vec![0; r], nodes: 0, sols: vec![], maxsol, nodecap };
    let t0 = std::time::Instant::now();
    st.rec(0, &vec![0; r], zc, mc);
    // verify solutions on the full group
    let mut verified = 0;
    for w in &st.sols { let mut d = vec![0i64; v]; for i in 0..r { for &x in &os[i] { d[x] = 1 - w[i]; } }
      let mut ok = true; 'g: for g in 0..v { let mut acc = 0; for x in 0..v { if d[x] != 0 { acc += d[x] * d[sub(x, g)]; } }
        let want = if g == 0 { n + lam } else { lam }; if acc != want { ok = false; break 'g; } }
      if ok { verified += 1; } }
    let status = if st.nodes >= nodecap { "CUT" } else if st.sols.len() >= maxsol { "STOPPED" } else { "done" };
    println!("{}\tv={} k={} lam={} ms={:?}\t|T|={}\torbits={}\tsols={}\tverified={}\tnodes={}\t{}\t{:.1}s", id, v, k, lam, ms, gens.len(), r, st.sols.len(), verified, st.nodes, status, t0.elapsed().as_secs_f64());
  }
}
