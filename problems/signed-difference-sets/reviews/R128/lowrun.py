import subprocess, sys
r = subprocess.run([sys.executable, "lowprec.py"] + sys.argv[1:], capture_output=True, text=True, creationflags=0x4000)
print(r.stdout); print(r.stderr[-2000:])
