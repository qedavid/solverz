import re,sys
sys.stdout.reconfigure(encoding='utf-8')
s=open(sys.argv[1],encoding='utf-8').read()
# find function defs followed by docstring containing 'kind:'
for m in re.finditer(r'def (\w+)\([^)]*\)[^:]*:\s*\n\s*"""(.*?)"""',s,re.S):
    doc=m.group(2); k=re.search(r'kind:\s*([\w ]+?)[.\n]',doc)
    if k: print(m.group(1),'|',k.group(1).strip(),'|',re.sub(r'\s+',' ',doc.split('kind:')[0])[:110])
reg=re.findall(r'["\']([a-z0-9]+(?:-[a-z0-9]+)+)["\']\s*[:,]\s*(?:\(\s*)?(crit\w*|\w+_criterion|\w+)',s)
