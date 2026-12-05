p = open('Lat5/Program.cs', encoding='utf-8').read()
a = "        bool last = depth == items.Length;\n        double logEst = LogEstimate(bn);\n"
assert p.count(a) == 1
p = p.replace(a, a + "        if (debugNodes) Console.Error.WriteLine($\"node depth={depth} logEst={logEst:F2} swapsLeft={lastSwaps} bn0={bn[0]:G4} bnMin={System.Linq.Enumerable.Min(bn):G4} bnLast={bn[bn.Length - 1]:G4} maxabs={MaxAbs(B)} t={clock.Elapsed.TotalSeconds:F1}\");\n")
a = "static long lastSwaps;"
assert p.count(a) == 1
p = p.replace(a, "static bool debugNodes = Environment.GetEnvironmentVariable(\"LAT5_DEBUG\") == \"1\"; static long lastSwaps;")
open('Lat5/Program.cs', 'w', encoding='utf-8', newline='\n').write(p)
