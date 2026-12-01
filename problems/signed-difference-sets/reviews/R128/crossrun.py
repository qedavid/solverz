import subprocess, sys
p = subprocess.Popen([sys.executable, "cross.py"] + sys.argv[1:], creationflags=0x4000)
p.wait()
