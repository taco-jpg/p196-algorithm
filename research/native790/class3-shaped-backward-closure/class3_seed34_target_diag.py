exec(open('class3_pair_cycle_diag.py').read().split('for i in [3,11')[0])
from functools import lru_cache
i=34
ss=[(a,b,sum(1<<v for v in c)) for a,b,c in [sig(g,paths[i][j],paths[i][j+1]) for j,g in enumerate(w)]]
@lru_cache(None)
def nxt(j,abc):
 g=w[j];s=ss[j]
 def rec(s,abc):
  if not abc:return [()]
  return [(v,)+tail for v in nextVals(g,s,abc[0]) for tail in rec(advance(g,s,abc[0],v),abc[1:])]
 return rec(s,abc)
S=[{()} for j in range(14)];j0=13
for k in range(1,41):
 D=[{a+(b,) for a in S[j] for b in range(19)} for j in range(14)]
 if len(D[j0])>1000:print("stop anchor budget",k,len(D[j0]));break
 tagged=[{(a,a) for a in D[j0]}]
 for step in range(14):
  j=(j0+step)%14
  tagged.append({(a,v) for a,u in tagged[-1] for v in nxt(j,u) if v in D[(j+1)%14]})
 P=[{u for u in D[j] if u[-1]==(6 if j%2==0 else 12)} for j in range(14)]
 target={}
 for a in P[j0]:
  cur={a:[a]}
  for step in range(14):
   j=(j0+step)%14
   cur={v:path+[v] for u,path in cur.items() for v in nxt(j,u) if v in P[(j+1)%14]}
  if a in cur:target[a]=cur[a]
 if target:
  print("TARGET",k,target,flush=True);break
 A={a for a,u in tagged[-1] if a==u}
 # exact local per-row support: back prune tagged paths that end in same anchor
 B=[None]*15;B[14]={(a,a) for a in A}
 for step in reversed(range(14)):
  j=(j0+step)%14
  B[step]={(a,u) for a,u in tagged[step] if any((a,v) in B[step+1] for v in nxt(j,u))}
 S=[set() for j in range(14)]
 for step in range(14):S[(j0+step)%14]={u for a,u in B[step]}
 print(k,'anchor',len(D[j0]),'closed',len(A),'tagged sizes',list(map(len,tagged)),'supported',list(map(len,S)),flush=True)
