"""PDF page(s) of a phrase in main.txt (pdftotext -layout of build/main.pdf); whitespace-insensitive."""
import sys, re, os
H = os.path.dirname(os.path.abspath(__file__))
pages = open(os.path.join(H,'main.txt'),encoding='utf-8',errors='replace').read().split('\f')
norm = lambda s: re.sub(r'\s+',' ',s)
for q in sys.argv[1:]:
    hits = [i+1 for i,p in enumerate(pages) if norm(q) in norm(p)]
    print(repr(q[:50]), hits[:20])
