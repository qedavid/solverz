p = "ind.rs"
s = open(p, encoding="utf-8").read()
marker = "    // 3. per contraction: fibres and the column DFS"
disp = """    if levels {
        let nvid: Vec<usize> = avail.iter().map(|&i| maps[i].len()).collect();
        let entrefs: Vec<&Vec<Vec<u32>>> = avail.iter().map(|&i| &ent[i]).collect();
        let (st, why, stat) = join_levels(&cx, &clist, &clsref, entrefs, &nvid, partial, all, fcap);
        info.push(stat); out(&st, &why, &info); return;
    }
"""
assert marker in s and "join_levels(&cx" not in s
s = s.replace(marker, disp + marker, 1)
s = s.replace('    let nothm = args.iter().any(|a| a == "--nothm");', '    let nothm = args.iter().any(|a| a == "--nothm");\n    let levels = args.iter().any(|a| a == "--levels");', 1)
s = s.replace("[--nothm] [--sec S]", "[--nothm] [--levels] [--sec S]", 1)
s += open("levels.rs.txt", encoding="utf-8").read()
open(p, "w", encoding="utf-8").write(s)
