// E34: join.py's list kernel (enumk.rs) in certified integer arithmetic.
// Every orbit-constant X = sum_i z_i O_i (O_i orbit sums on V, z_i from a value list or 0) with
//   sum_i L_i cost(z_i) = budget,  sum_i L_i supp(z_i) <= kcap,  |phi(X)|^2 = target[phi] for every character phi of V.
// The modulus tests are made on fixed-point integers: every input (orbit sums phi(O_i), values z under one embedding)
// is within 1 unit of 2^-p of its true value, and each character sum carries a proven error bound. A branch is cut
// only when, for some character phi, the bounds put |phi(S)| outside [sqrt(t) - rho, sqrt(t) + rho], where the orbits
// still free add at most rho = sqrt(rem * cells_left / w2) in modulus (Cauchy-Schwarz); a leaf (rem = 0) is kept
// unless the bounds exclude |phi(X)|^2 = t for some phi. So no true solution is lost; survivors are re-checked exactly
// by xlists.py. (enumk.rs: the same tests in f64 with slack 1e-6 / 1e-3, the trivial character only inside the tree.)
// Input (text, whitespace-separated integers): nchar norb nval budget kcap w2 time_ms max_out p allchars,
//   (allchars = 1: every character tested at every node; 0: the trivial one inside the tree, all at the leaves),
//   target[nchar], len[norb], osum[norb][nchar] as (re im), then per value: cost supp re im.
//   w2 = 1 (|z|^2 <= cost) or 2 (|z|^2 <= cost / 2, u >= 3).
// Output: "status complete|cut", "nodes ...", then one line per survivor: "x orbit:value ...".
use std::io::Read;
use std::time::Instant;

fn isqrt_floor(x: u128) -> u128 {
    if x == 0 { return 0; }
    // f64 estimate from above, Newton steps down to floor(sqrt x), then exact correction
    let mut r = (x as f64).sqrt() as u128 + 4096;
    loop { let r1 = (r + x / r) / 2; if r1 >= r { break; } r = r1; }
    while r * r > x { r -= 1; }
    while (r + 1) * (r + 1) <= x { r += 1; }
    r
}
fn isqrt_ceil(x: u128) -> u128 { let r = isqrt_floor(x); if r * r == x { r } else { r + 1 } }

struct Ctx {
    nchar: usize, nint: usize, norb: usize, nval: usize, w2: i128, p: u32,
    tfloor: Vec<i128>, tceil: Vec<i128>, len: Vec<i64>, osum: Vec<(i64, i64)>, cost: Vec<i64>, supp: Vec<i64>,
    z: Vec<(i64, i64)>, words: usize, reach: Vec<u64>, tail: Vec<i64>,
    // per depth i: the character sums of the orbits before i (units 2^-2p) and their error bounds
    sre: Vec<i128>, sim: Vec<i128>, serr: Vec<i128>,
    nodes: u64, time_ms: u128, max_out: usize, cut: bool, start: Instant,
    assign: Vec<(usize, usize)>, out: Vec<Vec<(usize, usize)>>,
}

impl Ctx {
    fn reachable(&self, i: usize, r: i64) -> bool {
        let r = r as usize;
        (self.reach[i * self.words + r / 64] >> (r % 64)) & 1 == 1
    }
    /// Some character's sum at depth i is certainly outside [sqrt t - rho, sqrt t + rho] (rho2 = rho^2, units 2^-4p).
    fn excluded(&self, i: usize, rho2: u128) -> bool {
        let rc = isqrt_ceil(rho2) as i128; // >= rho (units 2^-2p)
        let base = i * self.nchar;
        for c in 0..self.nint {
            let (a, b, e) = (self.sre[base + c].abs(), self.sim[base + c].abs(), self.serr[base + c]);
            let hi = (a + e) * (a + e) + (b + e) * (b + e);
            let lo_inner = self.tfloor[c] - rc; // sqrt t - rho >= this
            if lo_inner > 0 && hi < lo_inner * lo_inner { return true; }
            let x = (a - e).max(0); let y = (b - e).max(0);
            let up = self.tceil[c] + rc; // sqrt t + rho <= this
            if x * x + y * y > up * up { return true; }
        }
        false
    }
    /// the leaf with only the trivial character kept inside the tree: every character's sum from the assignment
    fn full_sums(&mut self, i: usize) {
        let (nc, base) = (self.nchar, i * self.nchar);
        for c in 1..nc {
            let (mut re, mut im, mut er) = (0i128, 0i128, 0i128);
            for &(o, v) in &self.assign {
                let (a, b) = self.osum[o * nc + c];
                let (x, y) = self.z[v];
                let (a, b, x, y) = (a as i128, b as i128, x as i128, y as i128);
                re += a * x - b * y; im += a * y + b * x;
                er += a.abs() + b.abs() + x.abs() + y.abs() + 6;
            }
            self.sre[base + c] = re; self.sim[base + c] = im; self.serr[base + c] = er;
        }
    }
    fn excluded_all(&self, i: usize) -> bool {
        let base = i * self.nchar;
        for c in 0..self.nchar {
            let (a, b, e) = (self.sre[base + c].abs(), self.sim[base + c].abs(), self.serr[base + c]);
            let hi = (a + e) * (a + e) + (b + e) * (b + e);
            if hi < self.tfloor[c] * self.tfloor[c] { return true; }
            let x = (a - e).max(0); let y = (b - e).max(0);
            if x * x + y * y > self.tceil[c] * self.tceil[c] { return true; }
        }
        false
    }
    fn push_child(&mut self, i: usize, o: usize, v: usize) {
        let (nc, bi, bn) = (self.nchar, i * self.nchar, (i + 1) * self.nchar);
        let (x, y) = self.z[v];
        let (x, y) = (x as i128, y as i128);
        for c in 0..self.nint {
            let (a, b) = self.osum[o * nc + c];
            let (a, b) = (a as i128, b as i128);
            // each input within 1 unit of 2^-p: a product within |a| + |x| + 3 units of 2^-2p
            self.sre[bn + c] = self.sre[bi + c] + a * x - b * y;
            self.sim[bn + c] = self.sim[bi + c] + a * y + b * x;
            self.serr[bn + c] = self.serr[bi + c] + a.abs() + b.abs() + x.abs() + y.abs() + 6;
        }
    }
    fn copy_level(&mut self, i: usize) {
        let (nc, bi) = (self.nchar, i * self.nchar);
        for c in 0..self.nint {
            self.sre[bi + nc + c] = self.sre[bi + c];
            self.sim[bi + nc + c] = self.sim[bi + c];
            self.serr[bi + nc + c] = self.serr[bi + c];
        }
    }
    fn rec(&mut self, i: usize, rem: i64, supp: i64) {
        if self.cut { return; }
        self.nodes += 1;
        if self.nodes & 0xffff == 0 && self.start.elapsed().as_millis() > self.time_ms { self.cut = true; return; }
        if rem == 0 {
            if self.nint < self.nchar { self.full_sums(i); }
            if !self.excluded_all(i) {
                if self.out.len() >= self.max_out { self.cut = true; return; }
                self.out.push(self.assign.clone());
            }
            return;
        }
        if i == self.norb || !self.reachable(i, rem) { return; }
        let rho2 = (((rem as u128) * (self.tail[i] as u128)) << (4 * self.p)) / (self.w2 as u128) + 1;
        if self.excluded(i, rho2) { return; }
        self.copy_level(i);
        self.rec(i + 1, rem, supp);
        let li = self.len[i];
        for v in 0..self.nval {
            if li * self.cost[v] > rem { break; }
            if li * self.supp[v] > supp { continue; }
            self.push_child(i, i, v);
            self.assign.push((i, v));
            self.rec(i + 1, rem - li * self.cost[v], supp - li * self.supp[v]);
            self.assign.pop();
            if self.cut { return; }
        }
    }
}

fn main() {
    let path = std::env::args().nth(1).expect("input file");
    let mut txt = String::new();
    std::fs::File::open(&path).expect("open").read_to_string(&mut txt).expect("read");
    let mut it = txt.split_ascii_whitespace().map(|t| t.parse::<i128>().expect("int"));
    let mut next = || it.next().expect("short input");
    let nchar = next() as usize; let norb = next() as usize; let nval = next() as usize;
    let budget = next() as i64; let kcap = next() as i64; let w2 = next();
    let time_ms = next() as u128; let max_out = next() as usize; let p = next() as u32;
    let allchars = next() == 1;
    assert!(p <= 20, "p too large for the i128 bounds");
    let target: Vec<i128> = (0..nchar).map(|_| next()).collect();
    let len: Vec<i64> = (0..norb).map(|_| next() as i64).collect();
    let mut osum = Vec::with_capacity(norb * nchar);
    for _ in 0..norb * nchar { let a = next() as i64; let b = next() as i64; osum.push((a, b)); }
    let (mut cost, mut supp, mut z) = (vec![], vec![], vec![]);
    for _ in 0..nval { cost.push(next() as i64); supp.push(next() as i64); let a = next() as i64; let b = next() as i64; z.push((a, b)); }
    // sqrt(target) in units 2^-2p, rounded down and up
    let tfloor: Vec<i128> = target.iter().map(|&t| isqrt_floor((t as u128) << (4 * p)) as i128).collect();
    let tceil: Vec<i128> = target.iter().map(|&t| isqrt_ceil((t as u128) << (4 * p)) as i128).collect();
    let words = (budget as usize) / 64 + 1;
    let mut reach = vec![0u64; (norb + 1) * words];
    reach[norb * words] = 1;
    let mut costs: Vec<i64> = cost.clone(); costs.sort(); costs.dedup();
    for i in (0..norb).rev() {
        let (lo, hi) = reach.split_at_mut((i + 1) * words);
        let cur = &mut lo[i * words..]; let nxt = &hi[..words];
        cur.copy_from_slice(nxt);
        for &c in &costs {
            let sh = (len[i] * c) as usize;
            if sh > budget as usize { break; }
            let (ws, bs) = (sh / 64, sh % 64);
            for j in (ws..words).rev() {
                let mut x = nxt[j - ws] << bs;
                if bs > 0 && j > ws { x |= nxt[j - ws - 1] >> (64 - bs); }
                cur[j] |= x;
            }
        }
    }
    let mut tail = vec![0i64; norb + 1];
    for i in (0..norb).rev() { tail[i] = tail[i + 1] + len[i]; }
    let lv = (norb + 2) * nchar;
    let nint = if allchars { nchar } else { 1 };
    let mut c = Ctx { nchar, nint, norb, nval, w2, p, tfloor, tceil, len, osum, cost, supp, z, words, reach, tail,
        sre: vec![0; lv], sim: vec![0; lv], serr: vec![0; lv],
        nodes: 0, time_ms, max_out, cut: false, start: Instant::now(), assign: vec![], out: vec![] };
    c.rec(0, budget, kcap);
    use std::io::Write;
    let o = std::io::stdout(); let mut o = std::io::BufWriter::new(o.lock());
    writeln!(o, "status {}", if c.cut { "cut" } else { "complete" }).unwrap();
    writeln!(o, "nodes {} out {} ms {}", c.nodes, c.out.len(), c.start.elapsed().as_millis()).unwrap();
    for a in &c.out {
        writeln!(o, "x {}", a.iter().map(|(i, v)| format!("{}:{}", i, v)).collect::<Vec<_>>().join(" ")).unwrap();
    }
}
