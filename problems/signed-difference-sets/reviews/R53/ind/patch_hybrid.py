p = "ind.rs"
s = open(p, encoding="utf-8").read()
def rep(old, new):
    global s
    assert s.count(old) == 1, old
    s = s.replace(old, new, 1)
rep("pick: Vec<(usize, Vec<i8>)>, nodes: u64, nsol: u64, all: bool, nosym: bool, word: String, partial: bool, cut: bool, why: String, bad: u64 }",
    "pick: Vec<(usize, Vec<i8>)>, nodes: u64, nsol: u64, all: bool, nosym: bool, word: String, partial: bool, cut: bool, why: String, bad: u64, decisions: usize, class_branches: u64 }")
rep("        let (_, pos, a0) = best.unwrap();",
"""        let (best_est, pos, a0) = best.unwrap();
        // branch on a class instead when its surviving entries are fewer than the cheapest column's fibres
        if let Some((ca, clen)) = (0..ncl).filter(|&a| alive[a].len() > 1).map(|a| (a, alive[a].len())).min_by_key(|x| x.1) {
            if clen < best_est {
                j.class_branches += 1;
                for &e in &alive[ca] {
                    let mut nal = alive.clone(); nal[ca] = vec![e];
                    j.decisions += 1;
                    dfs(j, &nal, remaining, supp);
                    j.decisions -= 1;
                    if j.cut || (!j.all && j.nsol > 0) { return; }
                }
                return;
            }
        }""")
rep("            if depth == 0 && !j.nosym && !canon_min(&fb.f[fi], j.cx) { continue; }",
    "            // U-translation symmetry only when this column is the very first decision\n            if depth == 0 && j.decisions == 0 && !j.nosym && !canon_min(&fb.f[fi], j.cx) { continue; }")
rep("            j.pick.push((h, fb.f[fi].clone()));\n            dfs(j, &nal, &rest, supp + fsz);\n            j.pick.pop();",
    "            j.pick.push((h, fb.f[fi].clone())); j.decisions += 1;\n            dfs(j, &nal, &rest, supp + fsz);\n            j.pick.pop(); j.decisions -= 1;")
rep("partial, cut: false, why: String::new(), bad: 0 };\n        dfs(&mut jj",
    "partial, cut: false, why: String::new(), bad: 0, decisions: 0, class_branches: 0 };\n        dfs(&mut jj")
open(p, "w", encoding="utf-8").write(s)
