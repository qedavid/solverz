p = "ind.rs"
s = open(p, encoding="utf-8").read()
a = s.index("    let mut lists: Vec<ChanList> = vec![];\n    let mut cache: HashMap<usize, usize> = HashMap::new();  // same u -> same list")
b = s.index("    if lists.len() < cls.len() { out(\"undecided\", \"timeout in lists\", &info); return; }")
new = """    // one list per order u (it depends only on u), smallest orders first; an empty complete list ends the row
    let mut us: Vec<usize> = cls.iter().map(|c| c.u).collect(); us.sort(); us.dedup();
    let mut byu: HashMap<usize, ChanList> = HashMap::new();
    for &u in &us {
        if cx.timeout() { break; }
        let cl = channel_list(&cx, &cyc[&u], leafcap, 3_000_000, list_sec);
        if cx.verbose { eprintln!("u={} mode {} complete {} entries {} {}", u, cl.mode, cl.complete, cl.list.len(), cl.why); }
        let empty = cl.complete && cl.list.is_empty();
        byu.insert(u, cl);
        if empty { break; }
    }
    let lists: Vec<ChanList> = cls.iter().map(|c| match byu.get(&c.u) { Some(l) => ChanList { complete: l.complete, why: l.why.clone(), list: l.list.clone(), mode: l.mode },
        None => ChanList { complete: false, why: "not computed".into(), list: vec![], mode: '-' } }).collect();
    if let Some((u, _)) = byu.iter().find(|(_, l)| l.complete && l.list.is_empty()) { info.push(format!("lists computed for orders {:?}", byu.keys().collect::<Vec<_>>())); out("none", &format!("no channel of order {}", u), &info); return; }
    if byu.len() < us.len() { out("undecided", "timeout in lists", &info); return; }
"""
s = s[:a] + new + s[b + len("    if lists.len() < cls.len() { out(\"undecided\", \"timeout in lists\", &info); return; }"):]
open(p, "w", encoding="utf-8").write(s)
