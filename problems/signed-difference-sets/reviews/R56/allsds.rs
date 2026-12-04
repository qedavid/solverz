// Step 3b: every SDS (first nonzero entry +1) on a small abelian group, by plain enumeration of {0,+1,-1}^G.
// Usage: allsds a1 a2 ...   (invariants). Prints every SDS with gcd(v, k - lam) > 1 as "k lam digits" (digits 0,+,-).
use std::env;
use std::io::{self, Write, BufWriter};

fn gcd(a: i64, b: i64) -> i64 { if b == 0 { a.abs() } else { gcd(b, a % b) } }

struct Ctx { v: usize, add: Vec<usize>, shifts: Vec<usize>, d: Vec<i32>, leaves: u64, found: u64, kept: u64, out: BufWriter<io::Stdout> }

impl Ctx {
    fn corr(&self, g: usize) -> i32 {
        let row = &self.add[g * self.v..(g + 1) * self.v];
        let mut s = 0;
        for x in 0..self.v { s += self.d[x] * self.d[row[x]]; }
        s
    }
    fn leaf(&mut self) {
        self.leaves += 1;
        let lam = self.corr(self.shifts[0]);
        for i in 1..self.shifts.len() { if self.corr(self.shifts[i]) != lam { return; } }
        self.found += 1;
        let k: i32 = self.d.iter().map(|x| x * x).sum();
        if gcd(self.v as i64, (k - lam) as i64) > 1 {
            self.kept += 1;
            let s: String = self.d.iter().map(|&x| if x == 0 { '0' } else if x == 1 { '+' } else { '-' }).collect();
            writeln!(self.out, "{} {} {}", k, lam, s).unwrap();
        }
    }
    fn rec(&mut self, p: usize) {
        if p == self.v { self.leaf(); return; }
        for val in [0, 1, -1] { self.d[p] = val; self.rec(p + 1); }
        self.d[p] = 0;
    }
}

fn main() {
    let inv: Vec<usize> = env::args().skip(1).map(|a| a.parse().unwrap()).collect();
    let v: usize = inv.iter().product();
    let coords = |mut x: usize| -> Vec<usize> { let mut c = vec![0; inv.len()]; for i in (0..inv.len()).rev() { c[i] = x % inv[i]; x /= inv[i]; } c };
    let index = |c: &Vec<usize>| -> usize { let mut x = 0; for i in 0..inv.len() { x = x * inv[i] + c[i]; } x };
    let mut add = vec![0usize; v * v];
    for g in 0..v { for x in 0..v {
        let (cg, cx) = (coords(g), coords(x));
        let s: Vec<usize> = (0..inv.len()).map(|i| (cg[i] + cx[i]) % inv[i]).collect();
        add[g * v + x] = index(&s);
    } }
    // one shift per pair {g, -g}
    let mut shifts = vec![];
    for g in 1..v {
        let cg = coords(g);
        let neg: Vec<usize> = (0..inv.len()).map(|i| (inv[i] - cg[i]) % inv[i]).collect();
        if index(&neg) >= g { shifts.push(g); }
    }
    let mut c = Ctx { v, add, shifts, d: vec![0; v], leaves: 0, found: 0, kept: 0, out: BufWriter::new(io::stdout()) };
    for p in 0..v {
        for x in 0..v { c.d[x] = 0; }
        c.d[p] = 1;
        c.rec(p + 1);
    }
    c.out.flush().unwrap();
    eprintln!("group {:?}: leaves {} (expected (3^v-1)/2 = {}), SDS {}, with gcd(v,n)>1 {}", inv, c.leaves, (3u64.pow(v as u32) - 1) / 2, c.found, c.kept);
}
