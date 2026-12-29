"""Split only pending stage2 map-step batches after a silent failed invocation.
Original successful MapStepChecks1 is retained byte-for-byte. Each original
statement and proof is unchanged, only module boundaries/imports differ.
"""
from pathlib import Path
import re
p=Path(__file__).resolve().parent;exact=p/'Center2Exact.lean';es=exact.read_text();files=(p/'Center2-modules.txt').read_text().split();result=[]
for m in files:
 if re.fullmatch(r'Center2MapStepChecks[2-9][0-9]*',m):
  assert not (p/(m+'.olean')).exists(),m
  s=(p/(m+'.lean')).read_text();i=s.index('theorem ');j=s.rindex('\nend ');header=s[:i];tail=s[j:];body=s[i:j];parts=re.split(r'(?=^theorem )',body,flags=re.M);parts=[x for x in parts if x.strip()];names=[]
  for k,b in enumerate(parts):
   n=m+'Part'+str(k+1);names.append(n);(p/(n+'.lean')).write_text(header+b.rstrip()+'\n'+tail.lstrip('\n'))
  es=es.replace('import '+m+'\n',''.join('import '+n+'\n' for n in names));result+=names
 else:result.append(m)
exact.write_text(es);(p/'Center2-modules.txt').write_text('\n'.join(result)+'\n');(p/'center-table-modules.txt').write_text('CenterRowsAdapter\n'+(p/'Center1-modules.txt').read_text()+(p/'Center2-modules.txt').read_text());print('modules',len(result))
