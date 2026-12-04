p = "ind.rs"
s = open(p, encoding="utf-8").read()
def rep(old, new):
    global s
    assert s.count(old) == 1, old
    s = s.replace(old, new, 1)
rep("fn exact_sds(cx: &Ctx, d: &[Vec<i8>]) -> bool {",
"""/// Partial joins: fibres with the same value at every available class are interchangeable except for their support;
/// keep one of least support per value tuple (a D with other fibres maps to one with these, support not larger).
fn dedup_by_values(f: Fibres) -> Fibres {
    let mut best: HashMap<Vec<u32>, usize> = HashMap::new();
    for i in 0..f.f.len() {
        let sp = |k: usize| f.f[k].iter().map(|&x| (x as i64).abs()).sum::<i64>();
        match best.get(&f.vid[i]) { Some(&j) if sp(j) <= sp(i) => {}, _ => { best.insert(f.vid[i].clone(), i); } }
    }
    let mut keep: Vec<usize> = best.into_values().collect(); keep.sort();
    Fibres { f: keep.iter().map(|&i| f.f[i].clone()).collect(), vid: keep.iter().map(|&i| f.vid[i].clone()).collect() }
}
fn exact_sds(cx: &Ctx, d: &[Vec<i8>]) -> bool {""")
rep("        match fibres(&cx, sv, &clsref, km, fcap / 4, None) {\n            Some(f) => { fib_sizes.push",
    "        match fibres(&cx, sv, &clsref, km, fcap / 4, None).map(|f| if partial { dedup_by_values(f) } else { f }) {\n            Some(f) => { fib_sizes.push")
rep("                Some(f) => { owned = f; j.lazy_max",
    "                Some(f) => { owned = if j.partial { dedup_by_values(f) } else { f }; j.lazy_max")
rep("            if depth == 0 && j.decisions == 0 && !j.nosym && !canon_min(&fb.f[fi], j.cx) { continue; }",
    "            if depth == 0 && j.decisions == 0 && !j.nosym && !j.partial && !canon_min(&fb.f[fi], j.cx) { continue; }")
open(p, "w", encoding="utf-8").write(s)
