// Brief 5: independent exact closing engine for the mod-q branch tree (own code; shares nothing with oslat*.rs).
// Lattice steps are exact integer operations (checked long); LLL decisions come from doubles but only apply
// unimodular row operations to the exact basis. Closing a node: exact LDL^T of the integer Gram matrix (Bareiss,
// BigInteger), then an enumeration whose pruning uses integer fixed-point lower bounds of the exact partial sums
// (rounding always toward "keep"), and exact integer tests at the leaves.
using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Numerics;

static class Lat5
{
    const int FixBits = 30;                 // fixed-point scale S = 2^FixBits
    const long MinDq = 1L << 10;            // smallest admitted floor(S * D_j)
    const long GrowLimit = 1L << 24;        // reduce the basis when an entry exceeds this
    const double LllDelta = 0.99;
    const long HardFactor = 30;

    struct Rel { public long Q, M; public long[] Row; }

    static int r, nf;
    static long s, size, n, box, bigQ, lamU, K, kSupport;
    static long[] w; static int[] fg, cellOf;
    static Rel[][][] items;
    static double estCap; static long finalCap; static double secs; static bool sym; static int maxSol;
    static int firstChoice = -1;
    static Stopwatch clock = Stopwatch.StartNew();
    static long closedLattices, closedNodes, totalNodes, leafPts, boxPts, branchNodes, lllCalls, absCut;
    static bool debugNodes = Environment.GetEnvironmentVariable("LAT5_DEBUG") == "1"; static bool noC4 = Environment.GetEnvironmentVariable("LAT5_NOC4") == "1"; static long lastSwaps; static long minDq = long.MaxValue; static int maxDepth;
    static bool cut, stop; static string cutWhy = "";
    static HashSet<string> replayClosed, replayPrefix; static List<int> optPath = new List<int>();
    static List<long[]> sols = new List<long[]>();
    static List<Rel[]> path = new List<Rel[]>();
    static Int128 r2q;                      // floor(R^2 * S^3)

    static int Main(string[] args)
    {
        ReadProblem(args[0]);
        estCap = double.Parse(args[1]); finalCap = (long)double.Parse(args[2]); secs = double.Parse(args[3]);
        sym = args.Length > 4 && args[4] == "1";
        maxSol = args.Length > 5 ? int.Parse(args[5]) : int.MaxValue;
        // any K > 0 is sound (valid vectors have sum s, so the term vanishes on them); larger K prunes wrong sums earlier
        string kf = Environment.GetEnvironmentVariable("LAT5_KFACTOR");
        K = n * (kf == null ? 1 : long.Parse(kf)) + 1;
        BigInteger num = ((BigInteger)n * (size - 1)) << (3 * FixBits);
        r2q = (Int128)(num / size);
        for (int i = 0; i < items.Length; i++) if (items[i].Length > 1) { firstChoice = i; break; }
        string rp = Environment.GetEnvironmentVariable("LAT5_REPLAY");
        if (!string.IsNullOrEmpty(rp))
        {
            replayClosed = new HashSet<string>(); replayPrefix = new HashSet<string>();
            foreach (var line in File.ReadAllLines(rp))
            {
                var t = line.Split(' ');
                if (t.Length < 2 || t[0] != "CLOSED") continue;
                replayClosed.Add(t[1]);
                if (t[1] == "-") continue;
                var parts = t[1].Split('.');
                for (int i = 1; i <= parts.Length; i++) replayPrefix.Add(string.Join(".", parts, 0, i));
            }
        }
        var B = new long[r][];
        for (int i = 0; i < r; i++) { B[i] = new long[r]; B[i][i] = 1; }
        string status;
        try
        {
            Node(B, BigInteger.One, 0);
            status = sols.Count > 0 ? "FOUND" : cut ? "CUT" : "NONE";
        }
        catch (Exception e)
        {
            status = "ERROR"; cutWhy = e.GetType().Name + ":" + e.Message.Replace(' ', '_');
        }
        Console.WriteLine($"RESULT status={status} r={r} items={items.Length} closed={closedLattices} closed_nodes={closedNodes} total_nodes={totalNodes} branch_nodes={branchNodes} leafpts={leafPts} boxpts={boxPts} sols={sols.Count} abscut={absCut} maxdepth={maxDepth} minDq={minDq} lll={lllCalls} why={cutWhy} secs={clock.Elapsed.TotalSeconds:F1}");
        var seen = new HashSet<string>();
        foreach (var b in sols) { string t = string.Join(" ", b); if (seen.Add(t)) Console.WriteLine("SOL " + t); }
        return 0;
    }

    static void ReadProblem(string file)
    {
        var tok = File.ReadAllText(file).Split((char[])null, StringSplitOptions.RemoveEmptyEntries);
        int p = 0;
        long Next() => long.Parse(tok[p++]);
        r = (int)Next(); s = Next(); size = Next(); n = Next(); box = Next(); bigQ = Next(); lamU = Next(); kSupport = Next();
        w = new long[r]; for (int i = 0; i < r; i++) w[i] = Next();
        nf = (int)Next(); fg = new int[nf]; for (int i = 0; i < nf; i++) fg[i] = (int)Next();
        cellOf = new int[size]; for (int i = 0; i < size; i++) cellOf[i] = (int)Next();
        int ni = (int)Next(); items = new Rel[ni][][];
        for (int i = 0; i < ni; i++)
        {
            int no = (int)Next(); items[i] = new Rel[no][];
            for (int o = 0; o < no; o++)
            {
                int m = (int)Next(); items[i][o] = new Rel[m];
                for (int t = 0; t < m; t++)
                {
                    var rel = new Rel { Q = Next(), M = Next(), Row = new long[r] };
                    for (int c = 0; c < r; c++) rel.Row[c] = Next();
                    items[i][o][t] = rel;
                }
            }
        }
        if (p != tok.Length) throw new Exception("trailing tokens");
        long tot = 0; foreach (var x in w) tot += x; if (tot != size) throw new Exception("weights");
    }

    static long InvMod(long a, long m)
    {
        long r0 = m, r1 = ((a % m) + m) % m, s0 = 0, s1 = 1;
        while (r1 != 0) { long t = r0 / r1; (r0, r1) = (r1, r0 - t * r1); (s0, s1) = (s1, s0 - t * s1); }
        if (r0 != 1) throw new Exception("not invertible");
        return ((s0 % m) + m) % m;
    }

    static long Residue(long[] v, Rel rel)
    {
        Int128 acc = 0; long m = rel.M;
        for (int c = 0; c < r; c++) acc += (Int128)(v[c] % m) * rel.Row[c];
        long t = (long)(acc % m); return t < 0 ? t + m : t;
    }

    /// Replaces the basis B of a lattice L by a basis of {x in L : row.x = 0 mod m} (m a power of the prime q).
    /// Returns the index of the new lattice in L (1 if nothing changed).
    static long AddRelation(long[][] B, Rel rel)
    {
        int nb = B.Length; long q = rel.Q, m = rel.M;
        var t = new long[nb];
        int i0 = -1; long bestPc = long.MaxValue; long bestLen = long.MaxValue;
        for (int i = 0; i < nb; i++)
        {
            t[i] = Residue(B[i], rel);
            if (t[i] == 0) continue;
            long pc = 1, x = t[i];
            while (x % q == 0) { x /= q; pc *= q; }
            long len = 0; foreach (long y in B[i]) len += Math.Abs(y);
            if (pc < bestPc || (pc == bestPc && len < bestLen)) { bestPc = pc; bestLen = len; i0 = i; }
        }
        if (i0 < 0) return 1;
        long m2 = m / bestPc;
        long inv = InvMod((t[i0] / bestPc) % m2, m2);
        var b0 = B[i0];
        checked
        {
            for (int i = 0; i < nb; i++)
            {
                if (i == i0 || t[i] == 0) continue;
                long c = (long)((Int128)((t[i] / bestPc) % m2) * inv % m2);
                if (2 * c > m2) c -= m2;
                if (c == 0) continue;
                var bi = B[i];
                for (int k = 0; k < r; k++) bi[k] -= c * b0[k];
            }
            for (int k = 0; k < r; k++) b0[k] *= m2;
        }
        for (int i = i0; i + 1 < nb; i++) B[i] = B[i + 1];      // the scaled vector goes last
        B[nb - 1] = b0;
        return m2;
    }

    static long MaxAbs(long[][] B)
    {
        long mx = 0; foreach (var row in B) foreach (long x in row) { long a = Math.Abs(x); if (a > mx) mx = a; }
        return mx;
    }

    // Inner product in the form A = diag(w) + K w w^T (as a double, from exact Int128 sums).
    static long Sigma(long[] x) { Int128 t = 0; for (int c = 0; c < r; c++) t += (Int128)w[c] * x[c]; return checked((long)t); }
    static double Dot(long[] x, long sx, long[] y, long sy)
    {
        Int128 t = 0; for (int c = 0; c < r; c++) t += (Int128)(w[c] * x[c]) * y[c];
        return (double)t + (double)K * sx * sy;
    }

    /// LLL: decisions in doubles, operations (row swaps, integer row additions) exact on B. Returns the floating
    /// Gram-Schmidt squared lengths, used only to estimate enumeration sizes.
    static double[] Lll(long[][] B)
    {
        lllCalls++; lastSwaps = 0;
        int nb = B.Length;
        var sig = new long[nb]; for (int i = 0; i < nb; i++) sig[i] = Sigma(B[i]);
        var G = new double[nb][]; for (int i = 0; i < nb; i++) G[i] = new double[nb];
        for (int i = 0; i < nb; i++) for (int j = 0; j <= i; j++) G[i][j] = G[j][i] = Dot(B[i], sig[i], B[j], sig[j]);
        var mu = new double[nb][]; var rr = new double[nb][];
        for (int i = 0; i < nb; i++) { mu[i] = new double[nb]; rr[i] = new double[nb]; }
        rr[0][0] = G[0][0];
        int k = 1; long iters = 0;
        while (k < nb)
        {
            if (++iters > 2_000_000) break;
            if (k == 1) rr[0][0] = G[0][0];
            int rounds = 0;
            while (true)
            {
                var gk = G[k]; var rk = rr[k]; var mk = mu[k];
                for (int j = 0; j < k; j++)
                {
                    double v = gk[j]; var mj = mu[j];
                    for (int i = 0; i < j; i++) v -= mj[i] * rk[i];
                    rk[j] = v; mk[j] = v / rr[j][j];
                }
                double vv = gk[k]; for (int i = 0; i < k; i++) vv -= mk[i] * rk[i];
                rk[k] = vv;
                bool changed = false;
                for (int j = k - 1; j >= 0; j--)
                {
                    if (Math.Abs(mk[j]) <= 0.501) continue;
                    double X = Math.Round(mk[j]);
                    if (!(Math.Abs(X) < 1e15)) throw new Exception("LLL coefficient too large");
                    long xi = (long)X; var bk = B[k]; var bj = B[j];
                    checked { for (int c = 0; c < r; c++) bk[c] -= xi * bj[c]; }
                    for (int i = 0; i < j; i++) mk[i] -= X * mu[j][i];
                    mk[j] -= X; changed = true;
                }
                if (!changed) break;
                sig[k] = Sigma(B[k]);
                for (int j = 0; j < nb; j++) G[k][j] = G[j][k] = Dot(B[k], sig[k], B[j], sig[j]);
                if (++rounds > 200) break;
            }
            if (rr[k][k] >= (LllDelta - mu[k][k - 1] * mu[k][k - 1]) * rr[k - 1][k - 1]) k++;
            else
            {
                (B[k], B[k - 1]) = (B[k - 1], B[k]); (sig[k], sig[k - 1]) = (sig[k - 1], sig[k]);
                (G[k], G[k - 1]) = (G[k - 1], G[k]);
                for (int i = 0; i < nb; i++) (G[i][k], G[i][k - 1]) = (G[i][k - 1], G[i][k]);
                k = Math.Max(k - 1, 1); lastSwaps++;
            }
        }
        var bn = new double[nb];
        // a fresh pass for the estimate (rows may be stale after an early break)
        for (int a = 0; a < nb; a++)
        {
            for (int j = 0; j < a; j++)
            {
                double v = G[a][j]; for (int i = 0; i < j; i++) v -= mu[j][i] * rr[a][i];
                rr[a][j] = v; mu[a][j] = v / rr[j][j];
            }
            double vv = G[a][a]; for (int i = 0; i < a; i++) vv -= mu[a][i] * rr[a][i];
            rr[a][a] = vv; bn[a] = vv;
        }
        return bn;
    }

    /// Gaussian estimate (log) of the number of enumeration nodes; a heuristic that only steers the tree.
    static double LogEstimate(double[] bn)
    {
        int nb = bn.Length;
        double rho2 = (double)n * (size - 1) / size;
        var logv = new double[nb + 1]; logv[0] = 0; if (nb >= 1) logv[1] = Math.Log(2);
        for (int m = 2; m <= nb; m++) logv[m] = logv[m - 2] + Math.Log(2 * Math.PI / m);
        double logdet = 0, sum = 0;
        for (int m = 1; m <= nb; m++)
        {
            double d = bn[nb - m]; if (!(d > 0)) return double.PositiveInfinity;
            logdet += 0.5 * Math.Log(d);
            double l = logv[m] + 0.5 * m * Math.Log(rho2) - logdet;
            sum += Math.Exp(Math.Min(l, 690));
        }
        return Math.Log(Math.Max(sum, 1e-300));
    }

    static BigInteger FloorDiv(BigInteger a, BigInteger b)
    {
        BigInteger q = BigInteger.DivRem(a, b, out BigInteger rem);
        if (!rem.IsZero && ((rem.Sign < 0) != (b.Sign < 0))) q -= 1;
        return q;
    }
    static BigInteger RoundDiv(BigInteger a, BigInteger b) => FloorDiv(2 * a + b, 2 * b);   // b > 0

    // ---- exact enumeration state ----
    static long[][] eB; static long[] eDq; static int[] eDqBits; static long[][] eMq; static Int128[] eTq;
    static Int128[][] eCps; static int[] eBegin; static bool verifyCentres = Environment.GetEnvironmentVariable("LAT5_VERIFY") == "1";
    static long[] ex; static long[] eSumAbs; static long eNodes, eCap; static bool eOver; static List<long[]> eFound;

    /// Lists every lattice point x B with (xB - c)^T A (xB - c) <= R^2 (c = (s/|V|) 1) and tests it exactly.
    /// False if the node budget ran out.
    static bool EnumExact(long[][] B, BigInteger index, long cap, List<long[]> found, out long nodes)
    {
        int nb = B.Length;
        // every basis vector meets every congruence chosen on the path
        foreach (var opt in path) foreach (var rel in opt) foreach (var row in B)
            if (Residue(row, rel) != 0) throw new Exception("basis vector outside the node lattice");
        var sig = new BigInteger[nb];
        for (int i = 0; i < nb; i++) sig[i] = Sigma(B[i]);
        var G = new BigInteger[nb + 1][];
        for (int i = 0; i <= nb; i++) G[i] = new BigInteger[nb + 1];
        BigInteger kv = 1 + (BigInteger)K * size;
        for (int i = 0; i < nb; i++)
        {
            for (int j = 0; j <= i; j++)
            {
                Int128 t = 0; var bi = B[i]; var bj = B[j];
                checked { for (int c = 0; c < r; c++) t += (Int128)(w[c] * bi[c]) * bj[c]; }
                G[i][j] = G[j][i] = (BigInteger)t + K * sig[i] * sig[j];
            }
            G[nb][i] = G[i][nb] = s * sig[i] * kv;
        }
        G[nb][nb] = (BigInteger)s * s * size * kv;
        // Bareiss: lam[l][j] = d_j mu_lj, d_j = j-th leading minor
        var lam = new BigInteger[nb + 1][]; var d = new BigInteger[nb + 1];
        for (int l = 0; l <= nb; l++)
        {
            lam[l] = new BigInteger[l + 1];
            for (int j = 0; j <= l; j++)
            {
                BigInteger u = G[l][j];
                for (int i = 0; i < j; i++)
                {
                    u = d[i] * u - lam[l][i] * lam[j][i];
                    if (i > 0)
                    {
                        u = BigInteger.DivRem(u, d[i - 1], out BigInteger rem);
                        if (!rem.IsZero) throw new Exception("Bareiss division not exact");
                    }
                }
                lam[l][j] = u;
                if (j == l) d[l] = u;
            }
            if (l < nb && d[l].Sign <= 0) throw new Exception("Gram matrix not positive definite");
        }
        if (!d[nb].IsZero) throw new Exception("centre not in the span");
        BigInteger detA = kv; foreach (long x in w) detA *= x;
        if (d[nb - 1] != index * index * detA) throw new Exception("determinant differs from the lattice index");
        eB = B; eDq = new long[nb]; eDqBits = new int[nb]; eMq = new long[nb][]; eTq = new Int128[nb];
        BigInteger lim62 = BigInteger.One << 62;
        for (int j = 0; j < nb; j++)
        {
            BigInteger prev = j == 0 ? BigInteger.One : d[j - 1];
            BigInteger dq = (d[j] << FixBits) / prev;                       // floor: both positive
            if (dq < MinDq) throw new Exception("D_j too small for the fixed-point scale");
            if (dq >= lim62) throw new Exception("D_j too large");
            eDq[j] = (long)dq; eDqBits[j] = (int)dq.GetBitLength();
            if (eDq[j] < minDq) minDq = eDq[j];
            BigInteger tq = RoundDiv(lam[nb][j] << FixBits, d[j] * size);
            if (BigInteger.Abs(tq) >= (BigInteger.One << 100)) throw new Exception("centre coefficient too large");
            eTq[j] = (Int128)tq;
        }
        for (int l = 0; l < nb; l++)
        {
            eMq[l] = new long[l];
            for (int j = 0; j < l; j++)
            {
                BigInteger mq = RoundDiv(lam[l][j] << FixBits, d[j]);
                if (BigInteger.Abs(mq) >= lim62) throw new Exception("mu too large");
                eMq[l][j] = (long)mq;
            }
        }
        ex = new long[nb]; eSumAbs = new long[nb + 1]; eNodes = 0; eCap = cap; eOver = false; eFound = found;
        // eCps[j][k] = Tq[j] - sum over l >= k of Mq[l][j] x[l]; eBegin[j] = highest index whose x changed since row j - 1 was refreshed
        eCps = new Int128[nb][]; eBegin = new int[nb];
        for (int j = 0; j < nb; j++) { eCps[j] = new Int128[nb + 1]; eCps[j][nb] = eTq[j]; eBegin[j] = nb - 1; }
        Rec(nb - 1, 0);
        nodes = eNodes;
        return !eOver;
    }

    static int BitLen(Int128 x) => x == 0 ? 0 : 128 - (int)Int128.LeadingZeroCount(x);

    /// One candidate x_j = xv. False: pruned (the exact partial sum provably exceeds R^2) or stopped.
    static bool Try(int j, long xv, Int128 centre, long err, Int128 partial)
    {
        Int128 del = ((Int128)xv << FixBits) - centre;
        if (del < 0) del = -del;
        del -= err;
        if (del < 0) del = 0;
        // S|x_j - c_j| >= del and D_j >= Dq/S, so D_j (x_j - c_j)^2 >= Dq del^2 / S^3
        if (2 * BitLen(del) + eDqBits[j] > 126) return false;               // the product is >= 2^123 > r2q
        Int128 p2 = partial + (Int128)eDq[j] * del * del;
        if (p2 > r2q) return false;
        if (++eNodes > eCap) { eOver = true; return false; }
        if ((eNodes & 0xFFFFF) == 0 && clock.Elapsed.TotalSeconds > secs) { eOver = true; cut = true; cutWhy = "time"; return false; }
        ex[j] = xv; eSumAbs[j] = checked(eSumAbs[j + 1] + Math.Abs(xv));
        if (j == 0) Leaf();
        else
        {
            int bj = eBegin[j]; var row = eCps[j - 1];
            checked { for (int k = bj; k > j - 1; k--) row[k] = row[k + 1] - Math.BigMul(eMq[k][j - 1], ex[k]); }
            if (bj > eBegin[j - 1]) eBegin[j - 1] = bj;
            eBegin[j] = j;
            Rec(j - 1, p2);
        }
        return !eOver;
    }

    static void Rec(int j, Int128 partial)
    {
        int nb = ex.Length;
        Int128 centre = eCps[j][j + 1];
        if (verifyCentres)
        {
            Int128 direct = eTq[j];
            checked { for (int l = j + 1; l < nb; l++) if (ex[l] != 0) direct -= (Int128)eMq[l][j] * ex[l]; }
            if (direct != centre) throw new Exception("lazy centre differs from the direct sum");
        }
        long err = checked(1 + eSumAbs[j + 1]);
        Int128 half = (Int128)1 << (FixBits - 1);
        Int128 fl = (centre + half) >> FixBits;                              // arithmetic shift = floor
        long x0 = checked((long)fl);
        for (long xv = x0; ; xv++) if (!Try(j, xv, centre, err, partial)) break;
        if (eOver) return;
        for (long xv = x0 - 1; ; xv--) if (!Try(j, xv, centre, err, partial)) break;
        ex[j] = 0; eSumAbs[j] = eSumAbs[j + 1];
    }

    static void Leaf()
    {
        leafPts++;
        if (replayClosed != null) return;
        int nb = ex.Length; var b = new long[r];
        checked
        {
            for (int l = 0; l < nb; l++) { long xl = ex[l]; if (xl == 0) continue; var row = eB[l]; for (int c = 0; c < r; c++) b[c] += xl * row[c]; }
            long sa = 0, qa = 0, ka = 0;
            for (int c = 0; c < r; c++) { if (Math.Abs(b[c]) > box) return; sa += w[c] * b[c]; qa += w[c] * b[c] * b[c]; ka += w[c] * Math.Abs(b[c]); }
            if (sa != s || qa != bigQ) return;
            if (ka > kSupport && !noC4) { absCut++; return; }                         // C4: the coset sums have sum |c| <= k
        }
        boxPts++;
        if (!Autocorrelation(b)) return;
        eFound.Add(b);
        if (sols.Count + eFound.Count >= maxSol) { eOver = true; stop = true; }
    }

    static int[][] digits;
    /// Exact: sum_x c(x) c(x + g) = lamU for every g != 0 (and Q at g = 0), c(x) = b[cell(x)].
    static bool Autocorrelation(long[] b)
    {
        int N = (int)size; var c = new long[N];
        for (int x = 0; x < N; x++) c[x] = b[cellOf[x]];
        if (digits == null)
        {
            digits = new int[N][];
            for (int x = 0; x < N; x++) { digits[x] = new int[nf]; int t = x; for (int i = nf - 1; i >= 0; i--) { digits[x][i] = t % fg[i]; t /= fg[i]; } }
        }
        for (int g = 0; g < N; g++)
        {
            long acc = 0;
            for (int x = 0; x < N; x++)
            {
                if (c[x] == 0) continue;
                int y = 0; for (int i = 0; i < nf; i++) y = y * fg[i] + (digits[x][i] + digits[g][i]) % fg[i];
                acc += c[x] * c[y];
            }
            if (acc != (g == 0 ? bigQ : lamU)) return false;
        }
        return true;
    }

    static void Replay(long[][] B, BigInteger index, int depth)
    {
        string key = optPath.Count == 0 ? "-" : string.Join(".", optPath);
        Lll(B); for (int pass = 0; pass < 4 && lastSwaps > 0; pass++) Lll(B);
        if (replayClosed.Contains(key))
        {
            long before = leafPts; var found = new List<long[]>();
            bool done = EnumExact(B, index, long.MaxValue, found, out long nodes);
            totalNodes += nodes;
            if (!done) { cut = true; return; }
            closedLattices++; closedNodes += nodes;
            Console.WriteLine($"CLOSED {key} {leafPts - before} {nodes}");
            return;
        }
        var opts = items[depth];
        for (int o = 0; o < opts.Length; o++)
        {
            optPath.Add(o);
            if (replayPrefix.Contains(string.Join(".", optPath)))
            {
                var child = new long[B.Length][];
                for (int i = 0; i < B.Length; i++) child[i] = (long[])B[i].Clone();
                BigInteger idx = index;
                foreach (var rel in opts[o])
                {
                    long m2 = AddRelation(child, rel);
                    if (m2 > 1) { idx *= m2; if (MaxAbs(child) > GrowLimit) Lll(child); }
                }
                path.Add(opts[o]);
                Node(child, idx, depth + 1);
                path.RemoveAt(path.Count - 1);
            }
            optPath.RemoveAt(optPath.Count - 1);
            if (stop || cut) return;
        }
    }

    static void Node(long[][] B, BigInteger index, int depth)
    {
        if (stop || cut) return;
        if (clock.Elapsed.TotalSeconds > secs) { cut = true; cutWhy = "time"; return; }
        if (replayClosed != null) { Replay(B, index, depth); return; }
        var bn = Lll(B);
        for (int pass = 0; pass < 4 && lastSwaps > 0; pass++) bn = Lll(B);     // until a fresh pass finds nothing to swap
        bool last = depth == items.Length;
        double logEst = LogEstimate(bn);
        if (debugNodes) Console.Error.WriteLine($"node depth={depth} logEst={logEst:F2} swapsLeft={lastSwaps} bn0={bn[0]:G4} bnMin={System.Linq.Enumerable.Min(bn):G4} bnLast={bn[bn.Length - 1]:G4} maxabs={MaxAbs(B)} t={clock.Elapsed.TotalSeconds:F1}");
        if (last || logEst <= Math.Log(estCap))
        {
            long cap = last ? finalCap : (long)(estCap * HardFactor);
            var found = new List<long[]>();
            bool done = EnumExact(B, index, cap, found, out long nodes);
            totalNodes += nodes;
            if (stop) { sols.AddRange(found); return; }
            if (done)
            {
                closedLattices++; closedNodes += nodes; sols.AddRange(found);
                if (depth > maxDepth) maxDepth = depth;
                return;
            }
            if (cut) return;
            if (last) { cut = true; cutWhy = "final_cap"; return; }
        }
        branchNodes++;
        var opts = items[depth];
        // x -> -x maps solutions to solutions and option a to e - a on every pair: on the first pair a <= e/2 suffices
        int lim = (sym && depth == firstChoice) ? (opts.Length + 1) / 2 : opts.Length;
        for (int o = 0; o < lim; o++)
        {
            var child = new long[B.Length][];
            for (int i = 0; i < B.Length; i++) child[i] = (long[])B[i].Clone();
            BigInteger idx = index;
            foreach (var rel in opts[o])
            {
                long m2 = AddRelation(child, rel);
                if (m2 > 1) { idx *= m2; if (MaxAbs(child) > GrowLimit) Lll(child); }
            }
            path.Add(opts[o]);
            Node(child, idx, depth + 1);
            path.RemoveAt(path.Count - 1);
            if (stop || cut) return;
        }
    }
}
