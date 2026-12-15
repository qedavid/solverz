p = "ind.rs"
s = open(p, encoding="utf-8").read()
def rep(old, new, cnt=1):
    global s
    assert s.count(old) == cnt, (old, s.count(old))
    s = s.replace(old, new)
rep("struct LStep { fi: usize, p: usize, pg: Grp, cg: Grp, kids: Vec<Vec<usize>>, kchild: i64, splits: HashMap<i8, Vec<Vec<i8>>>, newc: Vec<usize>, exmaps: Vec<Vec<usize>> }",
    "struct LStep { fi: usize, p: usize, pg: Grp, cg: Grp, kids: Vec<Vec<usize>>, kchild: i64, splits: HashMap<i8, Vec<Vec<i8>>>, newc: Vec<usize>, exmaps: Vec<Vec<usize>>, tr: Vec<Vec<usize>> }")
rep("        out.push(LStep { fi, p, pg, cg, kids, kchild, splits, newc, exmaps });",
"""        // translations of the child quotient by K_prev/K_new (they fix the parent image): z -> z + j*dcur[fi]*e_fi
        let tr: Vec<Vec<usize>> = (1..p).map(|j| (0..cg.size).map(|z| { let mut c = cg.co[z].clone(); c[fi] = (c[fi] + j * dcur[fi]) % dn[fi]; cg.idx(&c) }).collect()).collect();
        out.push(LStep { fi, p, pg, cg, kids, kchild, splits, newc, exmaps, tr });""")
rep("nodes: u64, nsol: u64, all: bool, partial: bool, word: String, bad: u64, cut: bool, why: String, cap: usize, maxc: usize }",
    "nodes: u64, nsol: u64, all: bool, partial: bool, word: String, bad: u64, cut: bool, why: String, cap: usize, maxc: usize, lsym: bool, symskip: u64 }")
rep("            let next: Vec<Vec<i8>> = (0..nv).map(|h| cands[h].0[chosen[h].unwrap()].clone()).collect();",
"""            let next: Vec<Vec<i8>> = (0..nv).map(|h| cands[h].0[chosen[h].unwrap()].clone()).collect();
            // U-translation symmetry along the chain: the new image (all columns, in column order) must be the least
            // among its translates by K_prev/K_new; these fix every coarser image, so a solution can be moved to it
            if l.lsym {
                for t in &st.tr {
                    let mut ord = std::cmp::Ordering::Equal;
                    'cmp: for h in 0..nv { for z in 0..next[h].len() { let a = next[h][t[z]]; let b = next[h][z]; if a != b { ord = a.cmp(&b); break 'cmp; } } }
                    if ord == std::cmp::Ordering::Less { l.symskip += 1; return; }
                }
            }""")
rep("fn join_levels(cx: &Ctx, clist: &[Vec<i64>], cls: &[(&Class, &Cyc, &HashMap<Vec<i64>, u32>)], ent: Vec<&Vec<Vec<u32>>>, nvid: &[usize], partial: bool, all: bool, cap: usize) -> (String, String, String) {",
    "fn join_levels(cx: &Ctx, clist: &[Vec<i64>], cls: &[(&Class, &Cyc, &HashMap<Vec<i64>, u32>)], ent: Vec<&Vec<Vec<u32>>>, nvid: &[usize], partial: bool, all: bool, cap: usize, lsym: bool) -> (String, String, String) {")
rep("why: String::new(), cap, maxc: 0 };", "why: String::new(), cap, maxc: 0, lsym, symskip: 0 };")
rep("join_levels(&cx, &clist, &clsref, entrefs, &nvid, partial, all, fcap);", "join_levels(&cx, &clist, &clsref, entrefs, &nvid, partial, all, fcap, !nosym);")
rep('    let stat = format!("levels {} nodes {} maxchildren {} sols {}{}", steps.len(), l.nodes, l.maxc, l.nsol,',
    '    let stat = format!("levels {} nodes {} maxchildren {} symskip {} sols {}{}", steps.len(), l.nodes, l.maxc, l.symskip, l.nsol,')
open(p, "w", encoding="utf-8").write(s)
