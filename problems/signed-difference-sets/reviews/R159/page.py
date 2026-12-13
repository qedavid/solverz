"""R159: print PDF pages (pdftotext -layout output) or find the pages of a pattern."""
import sys, re
sys.stdout.reconfigure(encoding='utf-8')
t = open(sys.argv[1], encoding='utf-8', errors='replace').read().split('\f')
if sys.argv[2] == 'find':
    for pat in sys.argv[3:]:
        print(pat, [i for i, p in enumerate(t, 1) if re.search(pat, p)])
else:
    for p in sys.argv[2:]:
        print('=== PDF page', p); print('\n'.join(l[:160] for l in t[int(p)-1].splitlines() if l.strip()))
