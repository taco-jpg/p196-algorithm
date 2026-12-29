"""Finite scalar diagnostic, NOT Lean rank or exhaustion proof."""
from pathlib import Path
import os,json,gzip,base64
from collections import deque,defaultdict,Counter
from functools import reduce
p=Path(__file__).resolve().parent;os.chdir(p.parent.parent)
exec(open('coarse.py').read().split('for rej,depth,tag')[0]);exec('def multpre'+open('all-head/diagnostic-head-family.py').read().split('def multpre')[1].split('z=augment')[0]);D=json.loads(gzip.decompress(base64.b64decode(open('depth3-compact/depth3-data.json.gz.b64').read())));C=json.loads(gzip.decompress(base64.b64decode(open('depth3-compact/prefix-split/cofinal-data.json.gz.b64').read())))
T0,F0=D['compactTr'],D['compactFinal'];O=U1;ids={(0,0):0};todo=deque(ids);states=[];T=[];F=[];fib=defaultdict(set)
while todo:
 a,b=todo.popleft();states.append((a,b));fib[a].add(b);F.append(F0[a]);rr=[]
 for q in range(19):
  v=(T0[a][q],O[b][q]);
  if v not in ids:ids[v]=len(ids);todo.append(v)
  rr.append(ids[v])
 T.append(rr)
# Every valid physical source must have at least one physical Link, hence a nonempty profile.
preEdges=[set(r) for r in T]; preInd=[0]*len(T)
for es in preEdges:
 for y in es:preInd[y]+=1
preQ=deque(i for i,d in enumerate(preInd) if d==0); transient=set();prank={i:0 for i in preQ}
while preQ:
 x=preQ.popleft();transient.add(x)
 for y in preEdges[x]:
  preInd[y]-=1;prank[y]=max(prank.get(y,0),prank[x]+1)
  if preInd[y]==0:preQ.append(y)
print('transient prefix states',len(transient),'max transient rank',max(prank[a] for a in transient),flush=True)
possible={(a,z) for a,(old,b) in enumerate(states) for z in range(11) if a not in transient and G1[b][z]}
start=(0,0,0);seen={start};todo=deque([start]);succ={};rev=defaultdict(list);parent={start:None};depth={start:0}
while todo:
 v=todo.popleft();i,a,b=v;outs={}
 for q in range(19):
  for j,o in stepRows(i,q):
   x=(j,T[a][q],T0[b][o]);outs.setdefault(x,(q,o))
   if x not in seen:seen.add(x);todo.append(x);parent[x]=(v,q,o);depth[x]=depth[v]+1
 succ[v]=outs
 for x in outs:rev[x].append(v)
ind={x:len(rev[x]) for x in seen};q=deque(sorted(x for x in seen if ind[x]==0));peeled=set()
while q:
 v=q.popleft();peeled.add(v)
 for x in succ[v]:
  ind[x]-=1
  if not ind[x]:q.append(x)
cof=seen-peeled;ex=defaultdict(list);byTarget=defaultdict(list)
for v in sorted(cof):
 i,a,b=v
 for z in range(11):
  for e,c in finishRows(i,z):
   x,y=(a,z),(T0[b][e] if e is not None else b,c);ex[x].append((y,v,e,c));byTarget[y].append((x,v,e,c))
assert all(x in possible for x in ex)
# Group rank: deny old cells or prove every possible source fiber has a cofinal mixed exit to some previously blocked group.
groups=defaultdict(set)
for x in possible:groups[states[x[0]][0],x[1]].add(x)
rank={(a,z):0 for a in range(len(T0)) for z in range(11) if not F0[a][z] or not groups[a,z]};q=deque(sorted(rank));chosen={};pending={a:set(v) for a,v in groups.items() if a not in rank};witness={}
while q:
 y=q.popleft()
 for x,v,e,c in byTarget[y]:
  g=(states[x[0]][0],x[1])
  if g not in pending or x not in pending[g]:continue
  pending[g].remove(x);chosen[x]=(y,v,e,c)
  if not pending[g]:
   rank[g]=1+max(rank[chosen[x][0]] for x in groups[g]);q.append(g);del pending[g]
missing=[(g,len(xs),[(states[i],z) for i,z in sorted(xs)]) for g,xs in sorted(pending.items()) if C['rank'][g[0]][g[1]]<C['limit']]
print('mixed graph reachable/cofinal',len(seen),len(cof),'physically possible prefix-center',len(possible),'old groups',len(groups),'rank groups',len(rank),'max rank',max(rank.values()),'ranked missing group',len(missing),'unresolved fibers',sum(x[1] for x in missing),flush=True)
print('first unresolved',missing[:12],flush=True)
# choose only terminal nodes for ranked groups (greedy maximizing uncovered source fiber exits)
need={x for g in rank if rank[g]>0 for x in groups[g]};cov=defaultdict(set);candidates={}
for x in need:
 g=states[x[0]][0],x[1]
 for y,v,e,c in ex[x]:
  if y in rank and rank[y]<rank[g]:cov[v].add(x);candidates[x,v]=(y,e,c)
selected=set();edges={}
while need:
 v=max(sorted(cov),key=lambda v:len(cov[v]&need));g=cov[v]&need
 assert g;selected.add(v)
 for x in g:edges[x]=(v,*candidates[x,v])
 need-=g
cn=set(selected);cp={};todo=deque(sorted(cn))
while todo:
 v=todo.popleft();pr=parent[v][0] if parent[v] and parent[v][0] in cof else min(x for x in rev[v] if x in cof)
 cp[v]=(pr,*succ[pr][v]);
 if pr not in cn:cn.add(pr);todo.append(pr)
rn=set(cn);todo=deque(sorted(rn))
while todo:
 v=todo.popleft()
 if parent[v] and parent[v][0] not in rn:rn.add(parent[v][0]);todo.append(parent[v][0])
print('greedy group witness: terminals',len(selected),'cofinal selected graph',len(cn),'reachable graph',len(rn),'source fiber cert arcs',len(edges),flush=True)
# Physical center zero profiles at every old rank<limit and no mixed outgoing.
print('rank<limit physical cells without mixed outgoing',[(states[i],z) for i,z in sorted(possible) if C['rank'][states[i][0]][z]<C['limit'] and not ex[i,z]][:50],flush=True)
