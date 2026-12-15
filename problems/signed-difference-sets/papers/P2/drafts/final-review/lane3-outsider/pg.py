# print PDF pages from the text extraction: python pg.py a b
import sys
T = r"C:\Users\adria\AppData\Local\Temp\claude\s\470131002127\scratchpad\P2-review.txt"
p = open(T, encoding="utf-8").read().split("\f")
a, b = int(sys.argv[1]), int(sys.argv[2])
for i in range(a, b + 1):
    print(f"===== PAGE {i} =====")
    print(p[i - 1])
