"""Print PDF page(s). Usage: pg.py 5 [7]"""
import sys; sys.stdout.reconfigure(encoding="utf-8", errors="replace")
import sys
pages = open('main.txt', encoding='utf-8', errors='replace').read().split('\f')
a = int(sys.argv[1]); b = int(sys.argv[2]) if len(sys.argv) > 2 else a
for i in range(a, b + 1):
    print(f'===== PDF page {i} ====='); print(pages[i - 1])
