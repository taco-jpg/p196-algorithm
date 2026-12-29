"""Filter the saved diagnostic graph; does not recompute predecessor paths."""
import json
from pathlib import Path
root=Path(__file__).parent
old=json.loads((root/'u18_ancestors_diagnostic.json').read_text())
def key(p,c):return (tuple(p),c)
def bad(p,c):
 low=all(x<=9 for x in p) and (c is None or c<=9)
 over=bool(p) and p[0]==11 and all(x in (0,11) for x in p[1:]) and (c is None or c in (0,11))
 return low or over
out=[]
for case in old['rows']:
 n=case['n'];live={key([11,7,18,12,4]+[6]*(n+7),None)};levels=[]
 for level in case['levels']:
  nxt=set();edges=[]
  for rec in level['details']:
   target=key(rec['target_pairs'],rec['target_center'])
   if target not in live:continue
   for a in rec['result']['answers']:
    k=key(a['pairs'],a['center'])
    if not bad(*k):
     nxt.add(k);edges.append({'source_pairs':k[0],'source_center':k[1],'target_pairs':target[0],'target_center':target[1],'flag':a['flag'],'high_guesses':a['high_guesses']})
  levels.append({'depth':level['depth'],'sources':len(nxt),'edges':edges})
  print('n',n,'depth',level['depth'],'safe_sources',len(nxt),'examples',sorted(nxt,key=repr)[:2],flush=True)
  live=nxt
  if not live:break
 out.append({'n':n,'levels':levels})
(root/'safe_ancestors_diagnostic.json').write_text(json.dumps({'status':'COMPUTATIONAL_ONLY','source_graph':'u18_ancestors_diagnostic.json','rows':out},indent=2)+'\n')
