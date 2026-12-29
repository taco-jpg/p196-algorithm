"""PRELIMINARY scalar bounded cofinal diagnostic, not Lean proof.
Reuse original scalar physical stepRows/finishRows and exact compact skeleton.
The proof lane must certify every selected positive witness independently.
"""
from pathlib import Path
import os,json,gzip,base64
from collections import deque,defaultdict
from functools import reduce
p=Path(__file__).resolve().parent;os.chdir(p.parent.parent)
exec(open('coarse.py').read().split('for rej,depth,tag')[0])
exec('def multpre'+open('all-head/diagnostic-head-family.py').read().split('def multpre')[1].split('V=[list')[0])
D=json.loads(gzip.decompress(base64.b64decode(open('depth3-compact/depth3-data.json.gz.b64').read())))
T0,F0=D['compactTr'],D['compactFinal'];V,F=[[0]*19],[tuple(1<<i for i in range(11))]
for k in range(1,3):
 rawRows,X,Y=multpre(V,F);V,F,_=multiMin(X,Y);print('depth',k,'raw/quotient',len(X),len(V),'max raw width',max(map(len,rawRows)),flush=True)
ids={(0,0):0};todo=deque(ids);states=[];T=[];A=[]
while todo:
 a,b=todo.popleft();states.append((a,b));A.append(F0[a]);r=[]
 for q in range(19):
  v=T0[a][q],V[b][q]
  if v not in ids:ids[v]=len(ids);todo.append(v)
  r.append(ids[v])
 T.append(r)
print('reachable prefix product',len(T),flush=True)
# Direct positive alias chain: finite graph edges are witnessed by input/output words.
g=graph(T,A,cap=25000);assert g is not None
print('seed-chain',[(states[x],z) for x,z in g[3]],flush=True)
for x,y in zip(g[3],g[3][1:]):print('witness',g[1][x,y],flush=True)
# Exact scalar reachable/cofinal graph computation, not evidence for Lean.
start=(0,0,0);seen={start};todo=deque([start]);succ={};rev=defaultdict(set)
while todo:
 i,a,b=cur=todo.popleft();es={(j,T[a][q],T[b][o]) for q in range(19) for j,o in stepRows(i,q)};succ[cur]=es
 for y in es:
  rev[y].add(cur)
  if y not in seen:
   if len(seen)>=25000:raise SystemExit('joint cap unknown')
   seen.add(y);todo.append(y)
ind={x:len(rev[x]) for x in seen};q=deque(x for x in seen if ind[x]==0);peel=set()
while q:
 v=q.popleft();peel.add(v)
 for y in succ[v]:
  ind[y]-=1
  if ind[y]==0:q.append(y)
cof=seen-peel;pred=defaultdict(set);phys=set()
for i,a,b in cof:
 for z in range(11):
  for e,c in finishRows(i,z):
   x,y=(a,z),(T[b][e] if e is not None else b,c);phys.update((x,y));pred[y].add(x)
rank={(a,z):0 for a,z in phys if not A[a][z]};q=deque(rank)
while q:
 y=q.popleft()
 for x in pred[y]:
  if x not in rank:rank[x]=rank[y]+1;q.append(x)
print('joint',len(seen),'cofinal',len(cof),'physical cells',len(phys),'blocked',len(rank),'unresolved',len(phys-rank.keys()),'max rank',max(rank.values()),flush=True)
# Qualification of overapproximation by the prior old compact exceptional states and nonempty depth2 signature.
eligible={(a,z) for a,(old,b) in enumerate(states) for z in range(11) if old not in [0,1,2,4,7,11] and F[b][z]}
print('physical eligibility overapprox',len(eligible),'matches scalar physical cells',eligible==phys,flush=True)
assert len(T)==459 and len(phys)==4983 and eligible==phys and len(rank)==4983
