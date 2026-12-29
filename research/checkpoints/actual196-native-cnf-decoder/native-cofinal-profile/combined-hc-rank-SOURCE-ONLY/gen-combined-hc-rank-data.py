"""Bounded scalar positive-witness generator (not proof): combined profile
source, only two asymmetric mixed targets H and C. No full joint graph.
Administrative dual group rank, greedy selected node cover, compress actual
selected dependency DAG, and emit per-prefix TERMINAL NODE LISTS rather than
per-cell witnesses. Every retained arc, mark, mask and rank is to be checked
in Lean against original row semantics. No scalar oracle.
"""
from pathlib import Path
import os,json,gzip,base64,heapq
from collections import deque,defaultdict,Counter
out=Path(__file__).resolve().parent;os.chdir(out.parent.parent);exec(open('coarse.py').read().split('for rej,depth,tag')[0]);D=json.loads(gzip.decompress(base64.b64decode(open('depth3-compact/depth3-data.json.gz.b64').read())));H=json.load(open('depth3-compact/prefix-split/head1-table-data.json'));C=json.load(open('depth3-compact/prefix-split/center-tables-data.json'))['2'];HR=json.load(open('depth3-compact/prefix-split/full-hybrid-data.json'));CR=json.load(open('depth3-compact/prefix-split/center2-cofinal-rank-data.json'));T0,F0=D['compactTr'],D['compactFinal'];TH,FH=H['miniTr'],H['miniFin'];TC,FC=C['minTransitions'],C['minFinal'];
def prod(Ts):
 ids={tuple(0 for _ in Ts):0};todo=deque(ids);states=[];T=[]
 while todo:
  a=todo.popleft();states.append(a);rr=[]
  for q in range(19):
   v=tuple(t[i][q] for t,i in zip(Ts,a))
   if v not in ids:ids[v]=len(ids);todo.append(v)
   rr.append(ids[v])
  T.append(rr)
 return states,T,ids
states,T,_=prod([T0,TH,TC]);oldexcluded={0,1,2,4,7,11};headex={(0,0),(2,2),(3,3),(4,4),(3,5),(5,6),(7,8),(11,13)}
possible={(i,z) for i,(a,h,c) in enumerate(states) for z in range(11) if a not in oldexcluded and (a,h) not in headex and not(h in [6,7,9] and c in [4,5,7]) and FH[h][z] and FC[c][z]};deny={x for x in possible if not F0[states[x[0]][0]][x[1]]};assert len(states)==1460 and len(possible)==15939 and len(deny)==1517
groups=defaultdict(set);byTarget=defaultdict(set);proj={};graphs={};allGroups=[];profiles={}
for kind,Ts,k,prior in [('H',[T0,TH],1,HR),('C',[T0,TC],2,CR)]:
 S,U,uids=prod(Ts);priorIndex={(a,b):i for a,r in enumerate(prior['index']) for b,i in r};assert uids==priorIndex
 profiles[kind]=(S,U,uids);proj[kind]={x:(kind,uids[(states[x[0]][0],states[x[0]][k])],x[1]) for x in possible}
 for x,g in proj[kind].items():groups[g].add(x)
 allGroups += [(kind,a,z) for a in range(len(U)) for z in range(11)]
 start=(0,0,0);seen={start};todo=deque([start]);succ={};rev=defaultdict(set);parent={start:None};depth={start:0}
 while todo:
  i,a,b=cur=todo.popleft();es={(j,T[a][q],U[b][o]):(q,o) for q in range(19) for j,o in stepRows(i,q)};succ[cur]=es
  for y in es:
   rev[y].add(cur)
   if y not in seen:
    if len(seen)>=25000:raise SystemExit(kind+' mixed cap unknown')
    seen.add(y);todo.append(y);parent[y]=cur;depth[y]=depth[cur]+1
 ind={x:len(rev[x]) for x in seen};q=deque(x for x in seen if ind[x]==0);peel=set()
 while q:
  v=q.popleft();peel.add(v)
  for y in succ[v]:
   ind[y]-=1
   if ind[y]==0:q.append(y)
 cof=seen-peel;ex=set();terminal=[]
 for i,a,b in sorted(cof):
  for z in range(11):
   for e,c in finishRows(i,z):
    x,y=(a,z),(kind,U[b][e] if e is not None else b,c);ex.add(x);byTarget[y].add(x);terminal.append((x,y,(i,a,b),e,c))
 assert ex==possible
 cp={v:parent[v] if parent[v] in cof else min(x for x in rev[v] if x in cof) for v in cof};graphs[kind]=(terminal,parent,cp,succ,depth)
 print(kind,'mixed full diagnostic',len(seen),len(cof),'terminal edges',len(terminal),flush=True)
 del seen,rev,cof
rank={g:0 for g in allGroups if not groups[g] or groups[g]<=deny};ir={x:0 for x in deny};pending={g:set(xs)-deny for g,xs in groups.items() if g not in rank};events=deque(sorted(rank));chosen={};n=0
while events:
 y=events.popleft()
 for x in sorted(byTarget[y]):
  if x in ir:continue
  n+=1;ir[x]=n;chosen[x]=y
  for k in ('H','C'):
   g=proj[k][x]
   if g in pending and x in pending[g]:
    pending[g].remove(x)
    if not pending[g]:n+=1;rank[g]=n;del pending[g];events.append(g)
assert ir.keys()==possible and len(rank)==11891;minR={x:min(rank[proj[k][x]] for k in ('H','C')) for x in possible};need=set(possible)-deny;cov=defaultdict(set);wit={}
for kind,(terminal,parent,cp,succ,depth) in graphs.items():
 for x,y,v,e,c in terminal:
  if x in need and rank[y]<minR[x]:cov[kind,v].add(x);wit[kind,v,x]=(y,e,c)
heap=[(-len(xs),k) for k,xs in cov.items()];heapq.heapify(heap);sel=defaultdict(set);selectedWitness={}
while need:
 neg,k=heapq.heappop(heap);g=cov[k]&need
 if len(g)!=-neg:
  if g:heapq.heappush(heap,(-len(g),k))
  continue
 if not g:continue
 sel[k[0]].add(k[1]);need-=g
 for x in g:selectedWitness[x]=(k,wit[k[0],k[1],x][0])
deps=defaultdict(set)
for x,(k,y) in selectedWitness.items():
 for p in ('H','C'):deps[proj[p][x]].add(y)
small={}
for x in sorted(rank,key=lambda x:(rank[x],x)):small[x]=max((small[y]+1 for y in deps[x]),default=0)
assert all(small[y]<small[proj[p][x]] for x,(k,y) in selectedWitness.items() for p in ('H','C'))
packHC=lambda i:(states[i][0]*29+states[i][1])*145+states[i][2]
choices={k:[[] for _ in states] for k in ('H','C')};G={}
for kind,(terminal,parent,cp,succ,depth) in graphs.items():
 cn=set(sel[kind]);q=deque(cn)
 while q:
  v=q.popleft();w=cp[v]
  if w not in cn:cn.add(w);q.append(w)
 rn=set(cn);q=deque(rn)
 while q:
  v=q.popleft();w=parent[v]
  if w is not None and w not in rn:rn.add(w);q.append(w)
 nodes=sorted(rn,key=lambda v:(depth[v],v));ni={v:i for i,v in enumerate(nodes)};S,U,uids=profiles[kind];packTarget=lambda b:S[b][0]*(29 if kind=='H' else 145)+S[b][1]
 N=[(j,packHC(a),packTarget(b)) for j,a,b in nodes]
 parents=[(ni[parent[v]],*succ[parent[v]][v]) if parent[v] is not None else (0,0,0) for v in nodes]
 marks=[v in cn for v in nodes];pred=[(ni[cp[v]],*succ[cp[v]][v]) if v in cn else (0,0,0) for v in nodes]
 assert all(i==0 or parents[i][0]<i for i in range(len(nodes)));assert all(not marks[i] or marks[pred[i][0]] for i in range(len(nodes)))
 for v in sorted(sel[kind]):choices[kind][v[1]].append(ni[v])
 for a in choices[kind]:a.sort()
 # Assign each required source-center bit to its one greedy-selected node.
 # The exact future node mask gate verifies a lower-rank terminal row for
 # every assigned bit (no per-cell tuple or particular witness trusted).
 masks=[0]*len(nodes)
 for x,((k,v),y) in selectedWitness.items():
  if k==kind:
   assert v[1]==x[0] and v in sel[kind]
   masks[ni[v]] |= 1<<x[1]
 assert all((masks[ni[v]]!=0)==(v in sel[kind]) for v in nodes)
 G[kind]={'nodes':N,'parents':parents,'marks':marks,'pred':pred,'nodeMasks':masks,'selectedTerminalCount':len(sel[kind])};print(kind,'selected/marked/reach',len(sel[kind]),len(cn),len(rn),'assigned bits',sum(m.bit_count() for m in masks),flush=True)
 assert all(v in cn for v in sel[kind])
idx=[[] for _ in profiles['H'][0]]
for i,(a,h,c) in enumerate(states):idx[profiles['H'][2][a,h]].append((c,i))
for r in idx:r.sort()
R={k:[[small[k,i,z] for z in range(11)] for i in range(len(profiles[k][0]))] for k in ('H','C')}
# Every scalar required center indeed has one selected terminal node in its
# source-prefix list, with lower rank than BOTH projected source ranks.
assert set(selectedWitness)==possible-deny
assert sum(m.bit_count() for k in ('H','C') for m in G[k]['nodeMasks'])==len(selectedWitness)
for x,((k,v),y) in selectedWitness.items():assert v in sel[k] and small[y]<min(small[proj[j][x]] for j in ('H','C'))
D={'indexByHeadProfile':idx,'rankH':R['H'],'rankC':R['C'],'limit':max(small.values())+1,'choicesH':choices['H'],'choicesC':choices['C'],'graphH':G['H'],'graphC':G['C'],'counts':{'prefixTriples':len(states),'eligible':len(possible),'denied':len(deny),'mixedWitnessCells':len(selectedWitness),'groups':len(rank),'dependencyEdges':sum(map(len,deps.values()))}}
(out/'combined-hc-rank-data.json').write_text(json.dumps(D,separators=(',',':'))+'\n');print('POSITIVE ONLY data',D['counts'],'compressed height',D['limit']-1,flush=True)
