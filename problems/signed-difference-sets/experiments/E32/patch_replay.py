"""One-off patch (kept as a record).
1. Lat5: replay mode. LAT5_REPLAY=<file with lines 'CLOSED <path> ...'>: close exactly the nodes named there
   (path = option indices joined by '.', '-' for the root), count the lattice points in the ball, no leaf tests.
2. audit/oslat3f_trace.rs: the search round's oslat3f.rs plus a count of the points its enumeration reaches at
   level 0 and one 'CLOSED <path> <points> <nodes>' line per closed node. Nothing else is changed."""
p = open('Lat5/Program.cs', encoding='utf-8').read()
def rep(a, b):
    global p
    assert p.count(a) == 1, a
    p = p.replace(a, b)
rep("    static bool cut, stop; static string cutWhy = \"\";\n",
    "    static bool cut, stop; static string cutWhy = \"\";\n"
    "    static HashSet<string> replayClosed, replayPrefix; static List<int> optPath = new List<int>();\n")
rep("        leafPts++;\n", "        leafPts++;\n        if (replayClosed != null) return;\n")
rep("        if (stop || cut) return;\n        if (clock.Elapsed.TotalSeconds > secs) { cut = true; cutWhy = \"time\"; return; }\n        var bn = Lll(B);\n",
    "        if (stop || cut) return;\n        if (clock.Elapsed.TotalSeconds > secs) { cut = true; cutWhy = \"time\"; return; }\n"
    "        if (replayClosed != null) { Replay(B, index, depth); return; }\n        var bn = Lll(B);\n")
rep("    static void Node(long[][] B, BigInteger index, int depth)\n",
    "    static void Replay(long[][] B, BigInteger index, int depth)\n"
    "    {\n"
    "        string key = optPath.Count == 0 ? \"-\" : string.Join(\".\", optPath);\n"
    "        Lll(B); for (int pass = 0; pass < 4 && lastSwaps > 0; pass++) Lll(B);\n"
    "        if (replayClosed.Contains(key))\n"
    "        {\n"
    "            long before = leafPts; var found = new List<long[]>();\n"
    "            bool done = EnumExact(B, index, long.MaxValue, found, out long nodes);\n"
    "            totalNodes += nodes;\n"
    "            if (!done) { cut = true; return; }\n"
    "            closedLattices++; closedNodes += nodes;\n"
    "            Console.WriteLine($\"CLOSED {key} {leafPts - before} {nodes}\");\n"
    "            return;\n"
    "        }\n"
    "        var opts = items[depth];\n"
    "        for (int o = 0; o < opts.Length; o++)\n"
    "        {\n"
    "            optPath.Add(o);\n"
    "            if (replayPrefix.Contains(string.Join(\".\", optPath)))\n"
    "            {\n"
    "                var child = new long[B.Length][];\n"
    "                for (int i = 0; i < B.Length; i++) child[i] = (long[])B[i].Clone();\n"
    "                BigInteger idx = index;\n"
    "                foreach (var rel in opts[o])\n"
    "                {\n"
    "                    long m2 = AddRelation(child, rel);\n"
    "                    if (m2 > 1) { idx *= m2; if (MaxAbs(child) > GrowLimit) Lll(child); }\n"
    "                }\n"
    "                path.Add(opts[o]);\n"
    "                Node(child, idx, depth + 1);\n"
    "                path.RemoveAt(path.Count - 1);\n"
    "            }\n"
    "            optPath.RemoveAt(optPath.Count - 1);\n"
    "            if (stop || cut) return;\n"
    "        }\n"
    "    }\n\n"
    "    static void Node(long[][] B, BigInteger index, int depth)\n")
rep("        var B = new long[r][];\n",
    "        string rp = Environment.GetEnvironmentVariable(\"LAT5_REPLAY\");\n"
    "        if (!string.IsNullOrEmpty(rp))\n"
    "        {\n"
    "            replayClosed = new HashSet<string>(); replayPrefix = new HashSet<string>();\n"
    "            foreach (var line in File.ReadAllLines(rp))\n"
    "            {\n"
    "                var t = line.Split(' ');\n"
    "                if (t.Length < 2 || t[0] != \"CLOSED\") continue;\n"
    "                replayClosed.Add(t[1]);\n"
    "                if (t[1] == \"-\") continue;\n"
    "                var parts = t[1].Split('.');\n"
    "                for (int i = 1; i <= parts.Length; i++) replayPrefix.Add(string.Join(\".\", parts, 0, i));\n"
    "            }\n"
    "        }\n"
    "        var B = new long[r][];\n")
open('Lat5/Program.cs', 'w', encoding='utf-8', newline='\n').write(p)

SRC = r"F:/WIN_DATA/Documents/Coding/solverz/problems/signed-difference-sets/scratch/ideator/2026-11-15-search/oslat3f.rs"
p = open(SRC, encoding='utf-8').read()
rep("    found: Vec<Vec<i64>>,\n    maxsol: usize,\n}\n", "    found: Vec<Vec<i64>>,\n    maxsol: usize,\n    leaves: u64,\n}\n")
rep("            if i == 0 {\n                self.leaf();\n", "            if i == 0 {\n                self.leaves += 1;\n                self.leaf();\n")
rep("found: Vec::new(), maxsol: cx.maxsol };", "found: Vec::new(), maxsol: cx.maxsol, leaves: 0 };")
rep("fn node(cx: &Ctx, b: &mut Vec<Vec<i64>>, depth: usize) {\n", "fn node(cx: &Ctx, b: &mut Vec<Vec<i64>>, depth: usize, path: &mut Vec<usize>) {\n    let key = if path.is_empty() { \"-\".to_string() } else { path.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(\".\") };\n")
rep("    if r2 <= 0.0 {\n        closed = true;\n", "    if r2 <= 0.0 {\n        println!(\"CLOSED {} 0 0 r2neg\", key);\n        closed = true;\n")
rep("        if !en.over {\n            closed = true;\n", "        if !en.over {\n            println!(\"CLOSED {} {} {}\", key, en.leaves, en.nodes);\n            closed = true;\n")
rep("    for opt in p.items[depth].iter().take(lim) {\n", "    for (oi, opt) in p.items[depth].iter().take(lim).enumerate() {\n")
rep("        node(cx, &mut child, depth + 1);\n", "        path.push(oi);\n        node(cx, &mut child, depth + 1, path);\n        path.pop();\n")
rep("    node(&cx, &mut b, 0);\n", "    node(&cx, &mut b, 0, &mut Vec::new());\n")
open('audit/oslat3f_trace.rs', 'w', encoding='utf-8', newline='\n').write(p)
print('patched')
