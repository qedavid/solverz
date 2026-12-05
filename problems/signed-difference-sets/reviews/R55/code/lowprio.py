"""Set this process (and the children it starts afterwards) to below-normal priority on Windows."""
import ctypes, sys
BELOW_NORMAL_PRIORITY_CLASS = 0x00004000
def apply():
    if sys.platform == 'win32':
        k = ctypes.windll.kernel32
        k.SetPriorityClass(k.GetCurrentProcess(), BELOW_NORMAL_PRIORITY_CLASS)
apply()
