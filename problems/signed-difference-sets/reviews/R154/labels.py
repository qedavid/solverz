"""Label map from build/main.aux: key -> (number, page, title/type)."""
import re, os
BS = chr(92)
P2 = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'papers', 'P2')
def load():
    L = {}
    for line in open(os.path.join(P2,'build','main.aux'),encoding='utf-8',errors='replace'):
        if line.startswith(BS+'newlabel{'):
            m = re.match(re.escape(BS+'newlabel{')+r'([^}]*)\}\{\{([^}]*)\}\{([^}]*)\}(.*)', line)
            if m: L[m.group(1)] = (m.group(2), m.group(3), m.group(4)[:80])
    return L
if __name__ == '__main__':
    import sys
    L = load()
    for k in sys.argv[1:]:
        print(k, L.get(k, 'MISSING'))
