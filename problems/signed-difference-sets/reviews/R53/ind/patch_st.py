p = "ind.rs"
s = open(p, encoding="utf-8").read()
def rep(old, new):
    global s
    assert s.count(old) == 1, old
    s = s.replace(old, new, 1)
rep("addv: &'a [Vec<usize>], vconj: &'a [Vec<i64>] }", "addv: &'a [Vec<usize>], vconj: &'a [Vec<i64>], gram: Vec<i64>, sbuf: Vec<Vec<i64>> }")
rep("addv: &addv, vconj: &vconj };", "addv: &addv, vconj: &vconj, gram: (0..d * d).map(|ij| ramanujan(u, (ij / d) as i64 - (ij % d) as i64)).collect(), sbuf: vec![vec![0i64; d]; no + 1] };")
rep("        rec(&mut st, 0, budget, cx.k, &vec![0i64; d]);", "        rec(&mut st, 0, budget, cx.k);")
rep("    let avail: Vec<usize> = (0..cls.len()).filter(|&i| lists[i].complete).collect();",
    "    let avail: Vec<usize> = (0..cls.len()).filter(|&i| lists[i].complete).collect();\n    if avail.is_empty() { out(\"undecided\", \"no channel list complete\", &info); return; }")
open(p, "w", encoding="utf-8").write(s)
