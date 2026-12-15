# patch_mark.py: one-off edit of xsearch.rs (mark mode: which candidates occur in some leaf). Kept as a record.
NL = chr(10)
s = open('xsearch.rs', encoding='utf-8').read()
if 'mark:' in s: raise SystemExit('already patched')
def rep(old, new):
    global s
    assert old in s, old
    s = s.replace(old, new)
rep("//   v k first_only tests max_seconds nc", "//   v k first_only tests max_seconds nc mark     (mark = 1: also print, per class, the candidates used by some leaf)")
rep("    first: bool," + NL + "    tests: bool,", "    first: bool," + NL + "    tests: bool," + NL + "    mark: bool," + NL + "    used: Vec<Vec<bool>>,")
rep("            self.count += 1;" + NL, "            self.count += 1;" + NL + "            if self.mark {" + NL + "                for p in 0..self.cls.len() {" + NL + "                    self.used[p][self.chosen[p]] = true;" + NL + "                }" + NL + "            }" + NL)
rep("    let nc = next() as usize;" + NL, "    let nc = next() as usize;" + NL + "    let mark = next() != 0;" + NL)
rep("    let mut s = Search { v, k, first, tests, chosen", "    let used: Vec<Vec<bool>> = cls.iter().map(|c: &Class| vec![false; c.co.len() / c.w]).collect();" + NL + "    let mut s = Search { v, k, first, tests, mark, used, chosen")
rep("    for sol in &s.sols {", "    if s.mark {" + NL + "        for p in 0..s.cls.len() {" + NL + "            let line: Vec<String> = (0..s.used[p].len()).filter(|&j| s.used[p][j]).map(|j| j.to_string()).collect();" + NL + "            println!(\"used {} {}\", p, line.join(\" \"));" + NL + "        }" + NL + "    }" + NL + "    for sol in &s.sols {")
open('xsearch.rs', 'w', encoding='utf-8').write(s)
print('patched')
