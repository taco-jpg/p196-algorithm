"""Exact finite carry-path diagnostic for the already accepted F_n family.
Not a Lean theorem; candidates are subject to original Segment/Step verification.
"""
import json
from pathlib import Path

def initial(h):return (h,0,h,-1 if h==0 else 1,False)
def next_state(s,q,b):
 h,lo,hi,d,st=s
 return (h,(q+lo)//10,b,-1 if h==0 else (q+b)%10,True)
def transition(s,q,b):return 0<=q<=18 and (s[4] or q>0) and b in (0,1) and (q+b)//10==s[2]
def emit(s,q,b):return (q+s[1])%10+((q+b)%10 if s[0]==0 else max(0,s[3]))
def terminal(s,c):return (s[4] or c>0) and c<=18 and c%2==0 and (c+s[1])//10==s[2]
def find(n):
 target=[1,4,12,14]+[15]*(n+7)
 frontier={initial(1):([],[],[initial(1)])}
 counts=[len(frontier)]
 for y in target[:-1]:
  out={}
  for s,(qs,ks,states) in frontier.items():
   for q in range(19):
    for b in (0,1):
     if transition(s,q,b) and emit(s,q,b)==y:
      t=next_state(s,q,b)
      out.setdefault(t,(qs+[q],ks+[b],states+[t]))
  frontier=out;counts.append(len(out))
 answers=[]
 for s,(qs,ks,states) in frontier.items():
  for c in range(0,19,2):
   if terminal(s,c) and (c+s[1])%10+max(0,s[3])==target[-1]:
    answers.append({'pairs':qs,'center':c,'high_guesses':ks,'states':states})
 return {'n':n,'target_pairs':target,'state_counts':counts,'answers':answers}
if __name__=='__main__':
 rows=[find(n) for n in range(10)]
 Path(__file__).with_name('diagnostic.json').write_text(json.dumps({'status':'COMPUTATIONAL_ONLY','rows':rows},indent=2)+'\n')
 for r in rows:print(json.dumps({'n':r['n'],'counts':r['state_counts'],'answers':[{'pairs':a['pairs'],'center':a['center'],'high_guesses':a['high_guesses']} for a in r['answers']]}))
