"""When the two all-big workers together cover every row, stop them, then retry rows that ran out of time in the
lists (longer caps), then run the small-U none rows not in the sample."""
import time, subprocess, os
want = {l.split("\t")[0] for l in open("allbig_rest.tsv").read().splitlines()[1:]}
def have():
    s = set()
    for fn in ("allbig_ind11.tsv", "allbig_ind12b.tsv"):
        if os.path.exists(fn): s |= {l.split("\t")[0] for l in open(fn).read().splitlines() if l.strip()}
    return s
while not want <= have(): time.sleep(15)
ps = ("Get-CimInstance Win32_Process | Where-Object { $_.CommandLine -match 'run2.py allbig_rest' } | ForEach-Object { Stop-Process -Id $_.ProcessId -Force -ErrorAction SilentlyContinue }; "
      "Get-CimInstance Win32_Process | Where-Object { $_.Name -eq 'ind12.exe' -and $_.CommandLine -notmatch 'nothm' } | ForEach-Object { Stop-Process -Id $_.ProcessId -Force -ErrorAction SilentlyContinue }")
subprocess.run(["powershell", "-NoProfile", "-Command", ps])
print(time.strftime("%H:%M:%S"), "all-big covered; workers stopped", flush=True)
time.sleep(2)
# drop duplicate / killed lines: keep the best line per id across both files
rank = {"none": 3, "exists": 3, "undecided": 1}
retry = []
for fn in ("allbig_ind11.tsv", "allbig_ind12b.tsv"):
    pass
best = {}
for fn in ("allbig_ind11.tsv", "allbig_ind12b.tsv"):
    for l in open(fn).read().splitlines():
        p = l.split("\t")
        if len(p) < 4: continue
        r = rank.get(p[2], 0)
        if p[0] not in best or r > best[p[0]][0]: best[p[0]] = (r, p)
for rid, (r, p) in best.items():
    if r < 3: retry.append((rid, p[1]))
with open("retry_rows.tsv", "w") as f:
    f.write("id\tkey\n" + "".join(f"{a}\t{b}\n" for a, b in retry))
print("retry", len(retry), flush=True)
subprocess.run(["python", "run2.py", "retry_rows.tsv", "retry_ind12.tsv", "150", "240", "2", "--listsec", "120"])
print(time.strftime("%H:%M:%S"), "retry done", flush=True)
subprocess.run(["python", "run2.py", "allsmall_rest.tsv", "allsmall_ind12.tsv", "20", "120", "2"])
print(time.strftime("%H:%M:%S"), "small done", flush=True)
