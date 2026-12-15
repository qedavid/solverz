p = "ind.rs"
s = open(p, encoding="utf-8").read()
def rep(old, new):
    global s
    assert s.count(old) == 1, old
    s = s.replace(old, new, 1)
rep("out: Vec<Vec<Option<usize>>>, ticks: u64, t0: Instant, lsec: f64 }",
    "out: Vec<Vec<Option<usize>>>, ticks: u64, t0: Instant, lsec: f64, orb_of: Vec<usize>, addv: &'a [Vec<usize>], vconj: &'a [Vec<i64>] }")
rep("                if nn == want { st.out.push(st.assign.clone()); }\n                return; }",
"""                if nn != want { return; }
                // exact X X^(-1) = n at every nonzero shift, early exit (reduction mod Phi_u is linear: reduce once per shift)
                let (u, d, nv) = (st.cy.u, st.cy.d, st.orb_of.len());
                let xi: Vec<Option<usize>> = (0..nv).map(|h| st.assign[st.orb_of[h]]).collect();
                let mut raw = vec![0i64; u];
                for e in 1..nv {
                    for r in raw.iter_mut() { *r = 0; }
                    for h in 0..nv { if let (Some(a), Some(b)) = (xi[h], xi[st.addv[h][e]]) {
                        let x = &st.vals[a].r; let y = &st.vconj[b];
                        for i in 0..d { if x[i] != 0 { for j in 0..d { raw[(i + j) % u] += x[i] * y[j]; } } } } }
                    if st.cy.reduce(&raw).iter().any(|&z| z != 0) { return; }
                }
                st.out.push(st.assign.clone());
                return; }""")
rep("cut: false, out: vec![], ticks: 0, t0: t_start, lsec: list_sec };",
    "cut: false, out: vec![], ticks: 0, t0: t_start, lsec: list_sec, orb_of: { let mut ob = vec![0usize; nv]; for (oi, o) in orbs.iter().enumerate() { for &h in o { ob[h] = oi; } } ob }, addv: &addv, vconj: &vconj };")
rep("    let target_norm: Vec<i64> = { let mut z = vec![0i64; d]; z[0] = n; z };",
    "    let target_norm: Vec<i64> = { let mut z = vec![0i64; d]; z[0] = n; z };\n    let addv: Vec<Vec<usize>> = (0..nv).map(|h| (0..nv).map(|e| cx.vg.add(h, e)).collect()).collect();\n    let vconj: Vec<Vec<i64>> = vals.iter().map(|v| cy.conj(&v.r)).collect();")
open(p, "w", encoding="utf-8").write(s)
