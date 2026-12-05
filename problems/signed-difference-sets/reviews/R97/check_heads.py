"""For each proposal: which general theorems do the row proofs call; do the theorems the proposal names exist."""
import csv, glob, os, re, collections
WT = r"F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets"
D = os.path.join(WT, "scratch", "solutions-draft"); LEAN = os.path.join(WT, "lean")
inst = {r["id"]: r for r in csv.DictReader(open(os.path.join(WT, "instances.csv"), encoding="utf-8", newline=""))}
files = glob.glob(os.path.join(LEAN, "SignedDifferenceSets", "**", "*.lean"), recursive=True) + [os.path.join(LEAN, "SignedDifferenceSets.lean")]
text = {}
ns_re = re.compile(r"^\s*namespace\s+([\w.]+)"); end_re = re.compile(r"^\s*end\s+([\w.]+)\s*$")
thm_re = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:public\s+|private\s+|protected\s+)*(?:theorem|lemma)\s+([\w.'!?]+)")
decl = {}; short = collections.defaultdict(set)
for p in files:
    lines = open(p, encoding="utf-8").read().split("\n")
    ns = []
    for idx, line in enumerate(lines):
        a = ns_re.match(line)
        if a: ns.append(a.group(1)); continue
        b = end_re.match(line)
        if b and ns and ns[-1] == b.group(1): ns.pop(); continue
        t = thm_re.match(line)
        if t:
            full = ".".join(ns + [t.group(1)])
            j = idx + 1
            while j < len(lines) and j < idx + 60 and not thm_re.match(lines[j]) and not lines[j].startswith(("def ", "end ", "namespace ", "/-", "private def", "public def", "instance")):
                j += 1
            decl[full] = (p, "\n".join(lines[idx:j]))
            short[t.group(1)].add(full)
            short[".".join((ns + [t.group(1)])[-2:])].add(full)
gen_re = re.compile(r"\b((?:[A-Z]\w*\.)*(?:not_hasSDS\w*|false_of_\w+|hasSDS_\w+|\w*[cC]ert\w*\.not_hasSDS|cube_rule|wilbrink_two|exists_\w+))")
for p in sorted(glob.glob(os.path.join(D, "rows-*.tsv"))):
    n = os.path.basename(p)
    if n.startswith("rows-Z"): continue
    ids = [l.split("\t")[0].strip() for l in open(p, encoding="utf-8") if l.strip() and not l.startswith("id\t")]
    c = collections.Counter()
    for i in ids:
        fp, body = decl[inst[i]["lean"].strip()]
        proof = body.split(":=", 1)[1] if ":=" in body else ""
        hits = [h for h in gen_re.findall(proof)]
        c[hits[0] if hits else "<" + " ".join(proof.split())[:50] + ">"] += 1
    print(n, len(ids), dict(c))
names = """IsSDS.exists_translate_fixed_contract' IsSDS.exists_translate_fixed_contract not_hasSDS_of_modQ not_hasSDS_of_mfRow not_hasSDS_of_mfgOrbitRow
not_hasSDS_of_rcosetRow not_hasSDS_of_cycSearch not_hasSDS_of_twistRow IsSDS.exists_channel_twist not_hasSDS_of_rigidRow not_hasSDS_of_quot not_hasSDS_of_orbLat
not_hasSDS_of_inertiaRow false_of_blocking false_of_mass false_of_count3 not_hasSDS_of_quotRes not_hasSDS_of_imageSearch IsSDS.wilbrink_two not_hasSDS_of_w2Row
IsSDS.false_of_planarZeros not_hasSDS_of_pzRow MaTowerCert.not_hasSDS LineBlocks.not_hasSDS_data G2Cert.not_hasSDS FixedSub.not_hasSDS_of_fixedSubRow not_hasSDS_of_linkRow
OrbitFibres.not_hasSDS_of_row OrbitImage.not_hasSDS_of_f2Row EdgeCert.not_hasSDS BlockCert.not_hasSDS not_hasSDS_of_d2 Slice.not_hasSDS_of_large_prime not_hasSDS_of_wRow not_hasSDS_of_rRow
LineBudgets.not_hasSDS_data not_hasSDS_of_confineRow not_hasSDS_of_confineTwoRow not_hasSDS_of_channelRow HalvingCert.not_hasSDS not_hasSDS_of_kleinJoinRow not_hasSDS_pigeon not_hasSDS_of_not_dvd
not_hasSDS_sc not_hasSDS_nsc not_hasSDS_quot not_hasSDS_quot_sc not_hasSDS_sc_exempt TwoAdicJoin.not_hasSDS_of_row not_hasSDS_dich RuleD.not_hasSDS not_hasSDS_of_a1Row RuleECert.not_hasSDS not_hasSDS_of_klein3Row
not_hasSDS_of_qRow not_hasSDS_of_signRow not_hasSDS_of_relaxRow not_hasSDS_of_rmRow not_hasSDS_of_sc2Row IsSDS.hasSDS_divided not_hasSDS_of_descRow IsSDS.cube_rule PeriodPair.not_hasSDS_pair
HalfPairCert.not_hasSDS HalfQuadCert.not_hasSDS not_hasSDS_of_noTwistRow not_hasSDS_of_liftJoinRow not_hasSDS_of_spikeSumRow not_hasSDS_of_spikeNoTRow not_hasSDS_of_spikeHalfRow false_of_varCheck false_of_resSearch_fixed""".split()
for nm in names:
    full = short.get(nm) or short.get(nm.split(".")[-1])
    exact = [f for f in (full or []) if f.endswith("." + nm) or f == nm]
    if not exact:
        print("NAMED THEOREM NOT FOUND AS WRITTEN:", nm, "| candidates:", sorted(full or [])[:4])
