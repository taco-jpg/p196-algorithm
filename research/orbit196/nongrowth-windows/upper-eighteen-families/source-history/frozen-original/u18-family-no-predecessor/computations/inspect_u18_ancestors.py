"""Bounded original carry-path diagnostic; no Lean exhaustiveness claim."""
import json
from pathlib import Path
from derive_preimage import initial,next_state,transition,emit,terminal

def predecessors(pairs,center,cap=50000):
 answers=[];frontiers=[]
 for flag in (0,1):
  if flag==0:
   if center is not None and center%2:continue
   length=len(pairs)
  else:length=len(pairs)-(1 if center is None else 0)
  f=[(initial(flag),[],[])]
  for y in pairs[:length]:
   nf=[]
   for s,qs,ks in f:
    for q in range(19):
     for b in (0,1):
      if transition(s,q,b) and emit(s,q,b)==y:
       nf.append((next_state(s,q,b),qs+[q],ks+[b]))
       if len(nf)>cap:return {'status':'CAPPED','partial':len(nf)}
   f=nf
  frontiers.append(len(f))
  for s,qs,ks in f:
   for c in [None,*range(0,19,2)]:
    legal=(s[4] and s[1]==s[2]) if c is None else terminal(s,c)
    if not legal:continue
    extra=[] if flag==0 or c is None else [(c+s[1])%10+max(0,s[3])]
    outcenter=(None if c is None else 2*((c+s[1])%10)) if flag==0 else (2*max(0,s[3]) if c is None else None)
    if pairs[:length]+extra==pairs and outcenter==center:
     answers.append({'pairs':qs,'center':c,'flag':flag,'high_guesses':ks})
 return {'status':'COMPLETE_DIAGNOSTIC','frontiers':frontiers,'answers':answers}

rows=[]
for n in range(3):
 frontier={(tuple([11,7,18,12,4]+[6]*(n+7)),None)}
 levels=[]
 for depth in range(1,11):
  nf=set();details=[]
  for p,c in sorted(frontier,key=repr):
   r=predecessors(list(p),c)
   details.append({'target_pairs':p,'target_center':c,'result':r})
   if r['status']=='CAPPED':raise RuntimeError('CAPPED')
   for a in r['answers']:nf.add((tuple(a['pairs']),a['center']))
  levels.append({'depth':depth,'sources':len(nf),'details':details})
  print('n',n,'depth',depth,'sources',len(nf), 'examples',list(sorted(nf,key=repr))[:2],flush=True)
  frontier=nf
  if not frontier:break
 rows.append({'n':n,'levels':levels})
Path(__file__).with_name('u18_ancestors_diagnostic.json').write_text(json.dumps({'status':'COMPUTATIONAL_ONLY','rows':rows},indent=2)+'\n')
