"""One-off patch (kept as a record): lazy partial sums for the enumeration centres; LLL repeated until a pass
makes no swap; LAT5_VERIFY=1 recomputes every centre directly and compares."""
p = open('Lat5/Program.cs', encoding='utf-8').read()
def rep(a, b):
    global p
    assert p.count(a) == 1, a
    p = p.replace(a, b)
rep("        ex = new long[nb]; eSumAbs = new long[nb + 1]; eNodes = 0; eCap = cap; eOver = false; eFound = found;\n",
    "        ex = new long[nb]; eSumAbs = new long[nb + 1]; eNodes = 0; eCap = cap; eOver = false; eFound = found;\n"
    "        // eCps[j][k] = Tq[j] - sum over l >= k of Mq[l][j] x[l]; eBegin[j] = highest index whose x changed since row j - 1 was refreshed\n"
    "        eCps = new Int128[nb][]; eBegin = new int[nb];\n"
    "        for (int j = 0; j < nb; j++) { eCps[j] = new Int128[nb + 1]; eCps[j][nb] = eTq[j]; eBegin[j] = nb - 1; }\n")
rep("        if (j == 0) Leaf(); else Rec(j - 1, p2);\n",
    "        if (j == 0) Leaf();\n"
    "        else\n"
    "        {\n"
    "            int bj = eBegin[j]; var row = eCps[j - 1];\n"
    "            checked { for (int k = bj; k > j - 1; k--) row[k] = row[k + 1] - Math.BigMul(eMq[k][j - 1], ex[k]); }\n"
    "            if (bj > eBegin[j - 1]) eBegin[j - 1] = bj;\n"
    "            eBegin[j] = j;\n"
    "            Rec(j - 1, p2);\n"
    "        }\n")
rep("        Int128 centre = eTq[j];\n        checked { for (int l = j + 1; l < nb; l++) if (ex[l] != 0) centre -= (Int128)eMq[l][j] * ex[l]; }\n",
    "        Int128 centre = eCps[j][j + 1];\n"
    "        if (verifyCentres)\n"
    "        {\n"
    "            Int128 direct = eTq[j];\n"
    "            checked { for (int l = j + 1; l < nb; l++) if (ex[l] != 0) direct -= (Int128)eMq[l][j] * ex[l]; }\n"
    "            if (direct != centre) throw new Exception(\"lazy centre differs from the direct sum\");\n"
    "        }\n")
rep("    static long[] ex; static long[] eSumAbs;", "    static Int128[][] eCps; static int[] eBegin; static bool verifyCentres = Environment.GetEnvironmentVariable(\"LAT5_VERIFY\") == \"1\";\n    static long[] ex; static long[] eSumAbs;")
rep("        lllCalls++;\n", "        lllCalls++; lastSwaps = 0;\n")
rep("                k = Math.Max(k - 1, 1);\n", "                k = Math.Max(k - 1, 1); lastSwaps++;\n")
rep("        var bn = Lll(B);\n        bool last", "        var bn = Lll(B);\n        for (int pass = 0; pass < 4 && lastSwaps > 0; pass++) bn = Lll(B);     // until a fresh pass finds nothing to swap\n        bool last")
rep("static long minDq = long.MaxValue;", "static long lastSwaps; static long minDq = long.MaxValue;")
open('Lat5/Program.cs', 'w', encoding='utf-8', newline='\n').write(p)
r = open('run5.py', encoding='utf-8').read()
a = 'EXE = os.path.join(HERE, "Lat5", "bin", "Lat5.exe")'
assert a in r
r = r.replace(a, 'EXE = os.environ.get("LAT5", os.path.join(HERE, "Lat5", "bin", "Lat5.exe"))')
open('run5.py', 'w', encoding='utf-8', newline='\n').write(r)
print('patched')
