p = open('Lat5/Program.cs', encoding='utf-8').read()
a = "        K = n + 1;\n"
assert p.count(a) == 1
p = p.replace(a, "        // any K > 0 is sound (valid vectors have sum s, so the term vanishes on them); larger K prunes wrong sums earlier\n"
                 "        string kf = Environment.GetEnvironmentVariable(\"LAT5_KFACTOR\");\n"
                 "        K = n * (kf == null ? 1 : long.Parse(kf)) + 1;\n")
open('Lat5/Program.cs', 'w', encoding='utf-8', newline='\n').write(p)
