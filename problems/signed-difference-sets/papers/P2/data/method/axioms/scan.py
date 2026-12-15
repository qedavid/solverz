"""A5 source scan: forbidden tokens in the library sources, comments and strings stripped.

Scans (a) the root's transitive SignedDifferenceSets import closure and (b) every git-tracked .lean file under lean/.
Run from the problem folder. Writes scratch/overnight/a5/scan.out (summary + hits) and closure.txt.
"""
import re
import subprocess
import sys

LEAN = 'lean/'
OUT = 'scratch/overnight/a5/'
ROOT = 'SignedDifferenceSets'
# The rule's tokens, then tokens that can smuggle in trust (compiler, kernel bypass, new declarations, metaprograms).
RULE = ['sorry', 'admit', 'native_decide', 'axiom', 'implemented_by', 'extern', 'unsafe']
EXTRA = ['ofReduceBool', 'ofReduceNat', 'trustCompiler', 'skipKernelTC', 'addDecl', 'run_cmd', 'run_tac', 'run_elab',
         'macro_rules', 'elab', 'initialize', 'builtin_initialize']
INFO = ['opaque', 'partial']  # reported as counts only
TOKEN = re.compile(r"(?<![\w.'])(" + '|'.join(RULE + EXTRA + INFO) + r")(?![\w'!?])")
IMPORT = re.compile(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(SignedDifferenceSets[\w.]*)', re.M)


def strip(t):
    """Blank out comments (nested block, line, doc) and string/char literals."""
    out, i, n = [], 0, len(t)
    while i < n:
        if t.startswith('/-', i):
            depth, i = 1, i + 2
            while i < n and depth:
                if t.startswith('/-', i):
                    depth, i = depth + 1, i + 2
                elif t.startswith('-/', i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            out.append(' ')
        elif t.startswith('--', i):
            j = t.find('\n', i)
            i = n if j < 0 else j
        elif t[i] == '"':
            i += 1
            while i < n and t[i] != '"':
                i += 2 if t[i] == '\\' else 1
            i += 1
            out.append('""')
        elif t[i] == "'" and re.match(r"'(\\.[^']*|[^'\\])'", t[i:]):  # char literal (not a prime in a name)
            m = re.match(r"'(\\.[^']*|[^'\\])'", t[i:])
            i += m.end()
            out.append("' '")
        else:
            out.append(t[i])
            i += 1
    return ''.join(out)


def path(m):
    return LEAN + m.replace('.', '/') + '.lean'


def scan(mods_or_paths, as_paths=False):
    hits, info = [], {k: 0 for k in INFO}
    for x in sorted(mods_or_paths):
        p = x if as_paths else path(x)
        raw = open(p, encoding='utf-8').read()
        for m in TOKEN.finditer(strip(raw)):
            tok = m.group(1)
            if tok in INFO:
                info[tok] += 1
            else:
                hits.append((p, tok))
    return hits, info


def main():
    seen, todo = set(), [ROOT]
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        seen.add(m)
        todo += IMPORT.findall(open(path(m), encoding='utf-8').read())
    tracked = subprocess.run(['git', 'ls-files', '--', LEAN], capture_output=True, text=True, check=True).stdout.split()
    tracked = [p for p in tracked if p.endswith('.lean')]
    untracked_in_closure = sorted(set(path(m) for m in seen) - set(tracked))
    h1, i1 = scan(seen)
    h2, i2 = scan(tracked, as_paths=True)
    raw_sorry = [path(m) for m in sorted(seen) if 'sorry' in open(path(m), encoding='utf-8').read()]
    lines = [
        f'closure of {ROOT}: {len(seen)} modules; untracked among them: {len(untracked_in_closure)}',
        f'closure hits (rule + extra tokens, comments/strings stripped): {len(h1)}; info counts {i1}',
        f'closure files with "sorry" anywhere in the raw text (incl. comments): {len(raw_sorry)}',
        f'all tracked .lean under {LEAN}: {len(tracked)} files; hits: {len(h2)}; info counts {i2}',
        'tokens: ' + ' '.join(RULE + EXTRA),
    ]
    lines += [f'HIT closure {p}: {t}' for p, t in h1]
    lines += [f'HIT tracked {p}: {t}' for p, t in h2]
    lines += [f'RAW-SORRY {p}' for p in raw_sorry]
    lines += [f'UNTRACKED-IN-CLOSURE {p}' for p in untracked_in_closure]
    open(OUT + 'scan.out', 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
    open(OUT + 'closure.txt', 'w', encoding='utf-8').write('\n'.join(sorted(seen)) + '\n')
    print('\n'.join(lines[:5]))
    print(len(lines) - 5, 'detail lines in scan.out')


if __name__ == '__main__':
    sys.exit(main())
