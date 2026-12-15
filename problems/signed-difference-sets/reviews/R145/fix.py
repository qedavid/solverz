s = open('heads.py', encoding='utf-8').read().split('\n')
s[19] = "        cites = re.findall(r'cite(?:\x5b[^\x5d]*\x5d)?\x7b([^\x7d]*)\x7d', body)"
open('heads.py', 'w', encoding='utf-8').write('\n'.join(s))
