"""Print PDF pages (1-based) where a phrase occurs (whitespace-normalized). Usage: find.py phrase [phrase...]"""
import sys; sys.stdout.reconfigure(encoding="utf-8", errors="replace")
import re, sys
pages = open('main.txt', encoding='utf-8', errors='replace').read().split('\f')
norm = lambda s: re.sub(r'\s+', ' ', s)
for ph in sys.argv[1:]:
    hits = [i + 1 for i, p in enumerate(pages) if norm(ph).lower() in norm(p).lower()]
    print(repr(ph), hits)
