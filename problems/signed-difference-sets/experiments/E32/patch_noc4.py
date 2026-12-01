"""One-off patch (kept as a record): LAT5_NOC4=1 switches the C4 leaf test (sum |c| <= k) off, to see which rows need it."""
p = open('Lat5/Program.cs', encoding='utf-8').read()
a = "            if (ka > kSupport) { absCut++; return; }"
assert p.count(a) == 1
p = p.replace(a, "            if (ka > kSupport && !noC4) { absCut++; return; }")
a = "static long lastSwaps;"
assert p.count(a) == 1
p = p.replace(a, "static bool noC4 = Environment.GetEnvironmentVariable(\"LAT5_NOC4\") == \"1\"; static long lastSwaps;")
open('Lat5/Program.cs', 'w', encoding='utf-8', newline='\n').write(p)
