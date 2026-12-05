# Compare primes, exponents, sides and indices g per t: own survey_check output vs FAM2's survey.
import re, sys
def parse(fn, pat):
    D = {}
    for line in open(fn):
        m = re.match(r"t=(\d+): (.*)", line)
        if m:
            D[int(m.group(1))] = sorted((int(p), int(e or 1), int(sd), int(g)) for p, e, sd, g in re.findall(pat, m.group(2)))
    return D
A = parse("survey_check-3-84.out", r"(\d+)(?:\^(\d+))?\[w(\d) g(\d+)")
B = parse("../../scratch/lander/round2/fam2_survey-3-130.out", r"(\d+)(?:\^(\d+))?\[w(\d) f=\d+ g=(\d+)")
bad = [t for t in A if A[t] != B.get(t)]
print("t compared:", len(A), "mismatches:", bad)
