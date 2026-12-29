"""Scalar diagnostic, not proof: exact-length recurrence samples via finite
mixed row graphs, parity-cofinal group peeling, sparse monotone rank repairs.
No Lean product rebuild or claim of arithmetic beyond checked original tables.
"""
from pathlib import Path
import os,json,gzip,base64,collections,heapq
out=Path(__file__).resolve().parent;os.chdir(out.parent.parent)
exec(open('coarse.py').read().split('for rej,depth,tag')[0])
D=json.loads(gzip.decompress(base64.b64decode(open('depth3-compact/depth3-data.json.gz.b64').read())))
H=json.load(open('depth3-compact/prefix-split/head1-table-data.json'));C=json.load(open('depth3-compact/prefix-split/center-tables-data.json'))['2'];Ts=[D['compactTr'],H['miniTr'],C['minTransitions']]
prev=json.load(open('depth3-compact/prefix-split/combined-hc-rank-data.json'));F0=D['compactFinal']
def prod(Ts):
 ids={tuple(0 for _ in Ts):0};todo=collections.deque(ids);states=[];T=[]
 while todo:
  a=todo.popleft();states.append(a);rr=[]
  for q in range(19):
   v=tuple(t[i][q] for t,i in zip(Ts,a))
   if v not in ids:ids[v]=len(ids);todo.append(v)
   rr.append(ids[v])
  T.append(rr)
 return states,T,ids
states,T,ids=prod(Ts);SH,UH,idsH=prod(Ts[:2]);SC,UC,idsC=prod([Ts[0],Ts[2]])
phys=set();byTarget=collections.defaultdict(set);outs=collections.defaultdict(set);tags={'H':(SH,UH,idsH),'C':(SC,UC,idsC)}
# Store target groups for each exact eventual class k mod14 but rank only parity.
classPhys=collections.defaultdict(set);classOut=collections.defaultdict(set)
for tag,(S,U,idx) in tags.items():
 start=(0,0,0);seen={start};todo=collections.deque([start]);succ={}
 while todo:
  cur=todo.popleft();i,a,b=cur
  es={(j,T[a][q],U[b][o]) for q in range(19) for j,o in stepRows(i,q)};succ[cur]=es
  for y in es:
   if y not in seen:
    if len(seen)>=25000:raise SystemExit('graph cap: unknown')
    seen.add(y);todo.append(y)
 hist=[];idxHist={};q=frozenset([start])
 for n in range(101):
  if (q,n%2) in idxHist:
   lower=idxHist[q,n%2];period=n-lower;break
  idxHist[q,n%2]=n;hist.append(q);q=frozenset(y for v in q for y in succ[v])
 else:raise SystemExit('period cap: unknown')
 assert period==14
 parity=[set().union(*(hist[n] for n in range(lower,lower+period) if n%2==p)) for p in (0,1)]
 print(tag,'nodes',len(seen),'period',lower,period,'cofinal parity node counts',list(map(len,parity)),flush=True)
 # For each cofinal actual length class, record feasible mixed endpoints.
 for n in range(lower,lower+period):
  p=n%2;k=n%14
  for i,a,b in hist[n]:
   for z in range(11):
    for e,c in finishRows(i,z):
     x=(a,z,p);g=(tag,U[b][e] if e is not None else b,c,(p+(e is not None))%2)
     phys.add(x);byTarget[g].add(x);outs[x].add(g)
     classPhys[k].add(x);classOut[k,x].add(g)
 del succ,seen,hist,idxHist,parity
def group(x,tag):
 a,z,p=x; a,h,c=states[a]
 return (tag,idsH[a,h] if tag=='H' else idsC[a,c],z,p)
groups=collections.defaultdict(set)
for x in phys:
 for tag in tags:groups[group(x,tag)].add(x)
denied={x for x in phys if not F0[states[x[0]][0]][x[1]]}
pending={g:set(xs)-denied for g,xs in groups.items()};allGroups={(tag,i,z,p)for tag,(S,U,idx) in tags.items()for i in range(len(S))for z in range(11)for p in (0,1)}
levels={g:0 for g in allGroups if not pending.get(g)};Q=[(0,g)for g in levels];heapq.heapify(Q)
bad={x:0 for x in denied};choice={}
while Q:
 level,g=heapq.heappop(Q)
 for x in byTarget[g]:
  if x in bad:continue
  bad[x]=level+1;choice[x]=g
  for tag in tags:
   a=group(x,tag);pending[a].discard(x)
   if not pending[a] and a not in levels:
    levels[a]=level+1;heapq.heappush(Q,(level+1,a))
missing=phys-bad.keys()
print('physical',len(phys),'denied',len(denied),'ranked',len(bad),'unranked',len(missing),'groups',len(allGroups),'ranked groups',len(levels),'height',max(bad.values()),flush=True)
old=lambda g:prev['rank'+g[0]][g[1]][g[2]]
oldMin=lambda x:min(old(group(x,'H')),old(group(x,'C')))
missOld={x for x in phys-denied if not any(old(g)<oldMin(x) for g in outs[x])}
print('old-rank misses',len(missOld),'new ranked among',len(missOld & bad.keys()),flush=True)
if missing:raise SystemExit('mixed allowed kernel remains')
print('new group rank histogram',sorted(collections.Counter(levels.values()).items()),flush=True)
print('new choices not old descending',sum(old(g)>=oldMin(x) for x,g in choice.items()),flush=True)
print('rank level differences',collections.Counter((levels[g]>old(g))-(levels[g]<old(g)) for g in levels),flush=True)
# Test sparse monotone repairs of old levels. Raising both source groups
# is enough to fix each uncovered source until an affected target rises.
# Bound by 12 + minimal parity level (which is a valid upper bound on a
# monotone repair), so the iteration cannot explode.
rank={g:old(g) for g in allGroups}; oldMax=max(rank.values())
need=phys-denied
q=collections.deque(sorted(missOld));pending=set(q);raisedSteps=0
def covered(x):return min(rank[g]for g in outs[x])<min(rank[group(x,'H')],rank[group(x,'C')])
while q:
 x=q.popleft();pending.remove(x)
 if covered(x):continue
 y=min(outs[x],key=lambda g:(rank[g],g))
 val=rank[y]+1
 for tag in tags:
  g=group(x,tag)
  if rank[g]>=val:continue
  rank[g]=val;raisedSteps+=1
  if rank[g]>oldMax+levels[g]:raise SystemExit('unexpected rank upper bound')
  for z in byTarget[g]:
   if z in need and z not in pending:q.append(z);pending.add(z)
assert all(covered(x)for x in need)
overrides={g:v for g,v in rank.items()if v!=old(g)}
print('sparse monotone repair changed groups',len(overrides),'raise steps',raisedSteps,'maxRank',max(rank.values()),flush=True)
print('overrides',[(g,old(g),v)for g,v in sorted(overrides.items())[:50]],flush=True)
# A parity rank covers every arbitrary modulus if it has a descending
# exit at *every* eventual exact length class (not just some parity).
for kind,rr in [('minimal parity',levels),('sparse parity',rank)]:
 residual=[]
 for k,S in classPhys.items():
  for x in S-denied:
   if not any(rr[g]<min(rr[group(x,'H')],rr[group(x,'C')]) for g in classOut[k,x]):residual.append((k,x))
 print(kind,'class14 uncovered',len(residual),'unique physical parity cells',len({x for k,x in residual}),
       'first',[(k,states[x[0]],x[1],x[2])for k,x in sorted(residual)[:10]],flush=True)
# Compact diagnostic packet; explicitly unverified.
(out/'hc-parity-rerank-diagnostic.json').write_text(json.dumps({'status':'SCALAR_DIAGNOSTIC_ONLY','physical':len(phys),'denied':len(denied),'ranked':len(bad),'rankedGroups':len(levels),'height':max(bad.values()),'oldMissing':len(missOld),'sparseOverrideCount':len(overrides),'sparseMaxRank':max(rank.values()),'overrides':[[g,old(g),v]for g,v in sorted(overrides.items())]},indent=2)+'\n')
