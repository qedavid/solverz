"""Run a command under a Windows job object (memory cap per process, below-normal priority, wall timeout).
run(cmd, mem_mb, timeout) -> (returncode or None, stdout, note)."""
import ctypes, ctypes.wintypes as wt, subprocess, time
k32 = ctypes.WinDLL('kernel32', use_last_error=True)
class IO_COUNTERS(ctypes.Structure):
    _fields_ = [(n, ctypes.c_ulonglong) for n in ('r', 'w', 'o', 'rb', 'wb', 'ob')]
class BASIC(ctypes.Structure):
    _fields_ = [('PerProcessUserTimeLimit', ctypes.c_longlong), ('PerJobUserTimeLimit', ctypes.c_longlong),
                ('LimitFlags', wt.DWORD), ('MinimumWorkingSetSize', ctypes.c_size_t), ('MaximumWorkingSetSize', ctypes.c_size_t),
                ('ActiveProcessLimit', wt.DWORD), ('Affinity', ctypes.c_size_t), ('PriorityClass', wt.DWORD), ('SchedulingClass', wt.DWORD)]
class EXT(ctypes.Structure):
    _fields_ = [('Basic', BASIC), ('Io', IO_COUNTERS), ('ProcessMemoryLimit', ctypes.c_size_t), ('JobMemoryLimit', ctypes.c_size_t),
                ('PeakProcessMemoryUsed', ctypes.c_size_t), ('PeakJobMemoryUsed', ctypes.c_size_t)]
JOB_OBJECT_LIMIT_PROCESS_MEMORY = 0x100; JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE = 0x2000; BELOW = 0x4000
k32.CreateJobObjectW.restype = wt.HANDLE
k32.OpenProcess.restype = wt.HANDLE
def run(cmd, mem_mb, timeout):
    job = k32.CreateJobObjectW(None, None)
    info = EXT(); info.Basic.LimitFlags = JOB_OBJECT_LIMIT_PROCESS_MEMORY | JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE
    info.ProcessMemoryLimit = mem_mb * 1024 * 1024
    assert k32.SetInformationJobObject(job, 9, ctypes.byref(info), ctypes.sizeof(info))
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, creationflags=BELOW | 0x4)  # CREATE_SUSPENDED
    h = k32.OpenProcess(0x1F0FFF, False, p.pid)
    assert k32.AssignProcessToJobObject(job, h)
    # resume the main thread
    import ctypes as C
    ntdll = C.WinDLL('ntdll'); ntdll.NtResumeProcess(wt.HANDLE(h))
    note = ''
    try:
        out, err = p.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        p.kill(); out, err = p.communicate(); note = 'wall timeout'
    q = EXT(); k32.QueryInformationJobObject(job, 9, ctypes.byref(q), ctypes.sizeof(q), None)
    peak = q.PeakProcessMemoryUsed // (1024 * 1024)
    k32.CloseHandle(h); k32.CloseHandle(job)
    if not note and p.returncode != 0: note = 'exit %s (memory cap %d MB?) peak %d MB' % (p.returncode, mem_mb, peak)
    return p.returncode, out, (note + ' peak=%dMB' % peak).strip()
if __name__ == '__main__':
    import sys
    rc, out, note = run(sys.argv[3:], int(sys.argv[1]), float(sys.argv[2]))
    print(out[-2000:]); print('NOTE', rc, note)
