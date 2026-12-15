p = "ind.rs"
s = open(p, encoding="utf-8").read()
def rep(old, new):
    global s
    assert s.count(old) == 1, old
    s = s.replace(old, new, 1)
rep("fn channel_list(cx: &Ctx, cy: &Cyc, leaf_cap: u64, val_cap: usize) -> ChanList {",
    "fn channel_list(cx: &Ctx, cy: &Cyc, leaf_cap: u64, val_cap: usize, list_sec: f64) -> ChanList {\n    let t_start = Instant::now();")
rep("out: Vec<Vec<Option<usize>>>, ticks: u64 }", "out: Vec<Vec<Option<usize>>>, ticks: u64, t0: Instant, lsec: f64 }")
rep("            st.ticks += 1;", "            st.ticks += 1;\n            if st.ticks & 0xffff == 0 && st.t0.elapsed().as_secs_f64() > st.lsec { st.cut = true; return; }")
rep("cut: false, out: vec![], ticks: 0 };", "cut: false, out: vec![], ticks: 0, t0: t_start, lsec: list_sec };")
rep("        let cl = channel_list(&cx, &cyc[&c.u], leafcap, 3_000_000);", "        let cl = channel_list(&cx, &cyc[&c.u], leafcap, 3_000_000, list_sec);")
rep('    let levels = args.iter().any(|a| a == "--levels");', '    let levels = args.iter().any(|a| a == "--levels");\n    let list_sec: f64 = args.iter().position(|a| a == "--listsec").map(|i| args[i + 1].parse().unwrap()).unwrap_or(40.0);')
open(p, "w", encoding="utf-8").write(s)
