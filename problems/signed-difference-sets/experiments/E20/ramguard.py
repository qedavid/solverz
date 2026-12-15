"""Run scan.py under a free-RAM guard: python ramguard.py <log> <scan args ...>
Kills the scan tree (taskkill /T) when free RAM < 6 GB, restarts it (scan.py resumes per rule) once > 8 GB."""
import ctypes
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
PAUSE_GB, RESUME_GB, POLL_S = 6.0, 8.0, 15
BELOW_NORMAL = 0x00004000


class _MS(ctypes.Structure):
    _fields_ = [("dwLength", ctypes.c_ulong), ("dwMemoryLoad", ctypes.c_ulong)] + \
        [(n, ctypes.c_ulonglong) for n in ("ullTotalPhys", "ullAvailPhys", "ullTotalPageFile", "ullAvailPageFile",
                                           "ullTotalVirtual", "ullAvailVirtual", "ullAvailExtendedVirtual")]


def free_gb():
    m = _MS()
    m.dwLength = ctypes.sizeof(m)
    ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(m))
    return m.ullAvailPhys / 2 ** 30


def log(f, msg):
    f.write(f"{time.strftime('%Y-%m-%d %H:%M:%S')} {msg}\n")
    f.flush()


def main():
    logpath, args = sys.argv[1], sys.argv[2:]
    with open(logpath, "a", encoding="utf-8") as f:
        proc = None
        while True:
            g = free_gb()
            if proc is None:
                if g > RESUME_GB:
                    proc = subprocess.Popen([sys.executable, os.path.join(HERE, "scan.py"), *args], cwd=HERE,
                                            stdout=f, stderr=subprocess.STDOUT, creationflags=BELOW_NORMAL)
                    log(f, f"guard: started scan pid {proc.pid}, free {g:.1f} GB")
            elif proc.poll() is not None:
                log(f, f"guard: scan exited {proc.returncode}")
                return
            elif g < PAUSE_GB:
                subprocess.run(["taskkill", "/T", "/F", "/PID", str(proc.pid)], capture_output=True)
                proc.wait()
                proc = None
                log(f, f"guard: paused (free {g:.1f} GB < {PAUSE_GB})")
            time.sleep(POLL_S)


if __name__ == "__main__":
    main()
