"""Only use after a bounded module timeout; preserve theorem names and exact data."""
from pathlib import Path
import re,sys
m=sys.argv[1];p=Path(m+'.lean');s=p.read_text();start=s.index('theorem ');head=s[:start];end=s[s.rfind('\nend '):];blocks=re.findall(r'^theorem .*?\n#print axioms .*?\n',s,re.M|re.S)
assert len(blocks)>1 and len(blocks)<=4
parts=[]
for i,block in enumerate(blocks):
 n=m+'Part'+str(i+1);parts.append(n);Path(n+'.lean').write_text(head+block+end.lstrip('\n'))
Path(m+'.timeout-source.txt').write_text(s);p.write_text(''.join('import '+n+'\n' for n in parts))
order=Path('full-hybrid-rank-modules.txt');xs=order.read_text().split();i=xs.index(m);xs[i:i+1]=parts+[m];order.write_text('\n'.join(xs)+'\n');print('split',m,'into',parts,'plus wrapper, same theorem declarations')
