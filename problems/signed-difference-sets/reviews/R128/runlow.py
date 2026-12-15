"""Run a command at below-normal priority with a wall timeout; print its stdout/stderr tail."""
import subprocess, sys, time
t = float(sys.argv[1]); cmd = sys.argv[2:]
t0 = time.time()
try:
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=t, creationflags=0x4000)
    print(r.stdout[-4000:]); print(r.stderr[-1500:], file=sys.stderr)
except subprocess.TimeoutExpired:
    print("TIMEOUT")
print(f"# {time.time()-t0:.1f}s")
