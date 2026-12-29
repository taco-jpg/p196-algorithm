"""Scalar hybrid mixed/individual rank cost diagnostics; no Lean proof."""
from pathlib import Path
from collections import defaultdict,deque,Counter
p=Path(__file__).resolve().parent
exec((p/'diagnostic-mixed-head1.py').read_text().split('# Group rank:')[0])
# The mixed graph and cofinite/semantically nonempty source set are already computed.
mixedEx=ex;mixedByTarget=byTarget;mixedSucc=succ;mixedRev=rev;mixedParent=parent;mixedDepth=depth;mixedCof=cof
start=(0,0,0);seen={start};todo=deque([start]);succ={};rev=defaultdict(list);parent={start:None};depth={start:0}
while todo:
 v=todo.popleft();i,a,b=v;outs={}
 for q in range(19):
  for j,o in stepRows(i,q):
   x=(j,T[a][q],T[b][o]);outs.setdefault(x,(q,o))
   if x not in seen:seen.add(x);todo.append(x);parent[x]=(v,q,o);depth[x]=depth[v]+1
 succ[v]=outs
 for x in outs:rev[x].append(v)
ind={x:len(rev[x]) for x in seen};q=deque(sorted(x for x in seen if ind[x]==0));peeled=set()
while q:
 v=q.popleft();peeled.add(v)
 for x in succ[v]:
  ind[x]-=1
  if not ind[x]:q.append(x)
cof=seen-peeled;fullEx=defaultdict(list);fullByTarget=defaultdict(list)
for v in sorted(cof):
 i,a,b=v
 for z in range(11):
  for e,c in finishRows(i,z):
   x,y=(a,z),(T[b][e] if e is not None else b,c);fullEx[x].append((y,v,e,c));fullByTarget[y].append((x,v,e,c))
assert all(x in possible for x in fullEx);assert all(y in possible for y in fullByTarget)
assert set(fullEx)==possible, (len(possible),len(fullEx),len(possible-set(fullEx)))
group=lambda x:(states[x[0]][0],x[1]);groups=defaultdict(set)
for x in possible:groups[group(x)].add(x)
freeByTarget=defaultdict(list); freeTarget={}
for g,xs in groups.items():
 if len(xs)!=1 or not 0<C['rank'][g[0]][g[1]]<C['limit']:continue
 a,z=g;ni,e,c=C['witness'][a][z];j,aa,b=C['nodes'][ni];assert aa==a
 y=(T0[b][e] if e is not None else b,c);assert C['rank'][y[0]][y[1]]<C['rank'][a][z]
 x=next(iter(xs));freeByTarget[y].append(x);freeTarget[x]=y
print('physical cofinal singleton free source cells',len(freeTarget),flush=True)
ir={x:0 for x in possible if not F[x[0]][x[1]]};gr={(a,z):0 for a in range(len(T0)) for z in range(11) if not F0[a][z] or not groups[a,z]};remain={g:set(xs)-ir.keys() for g,xs in groups.items() if g not in gr};events=deque([('i',x) for x in sorted(ir)]+[('g',g) for g in sorted(gr)]);fullCandidates={};rank=0;proof={};groupset=set(gr)
while True:
 while events:
  typ,x=events.popleft()
  if typ=='i':
   g=group(x)
   if g in remain and x in remain[g]:
    remain[g].remove(x)
    if not remain[g]:rank+=1;gr[g]=rank;del remain[g];events.append(('g',g))
   for y,v,e,c in fullByTarget[x]:
    if y not in ir:fullCandidates.setdefault(y,(x,v,e,c))
  else:
   for y in freeByTarget[x]:
    if y not in ir:rank+=1;ir[y]=rank;proof[y]=('free',x,None,None,None);events.append(('i',y))
   for y,v,e,c in mixedByTarget[x]:
    if y not in ir:rank+=1;ir[y]=rank;proof[y]=('mixed',x,v,e,c);events.append(('i',y))
 if len(ir)==len(possible):break
 for x in list(fullCandidates):
  if x in ir:del fullCandidates[x]
 if not fullCandidates:break
 x=min(fullCandidates,key=lambda x:(len(remain[group(x)]),-len(mixedByTarget[group(x)]),len(fullByTarget[x]),x));y,v,e,c=fullCandidates.pop(x);rank+=1;ir[x]=rank;proof[x]=('full',y,v,e,c);events.append(('i',x))
print('hybrid coverage',len(ir),len(possible),'groups',len(gr),'rank proof',Counter(x[0] for x in proof.values()),'unblocked',len(possible)-len(ir),flush=True)
# Greedy share terminal graph nodes under the common rank: mixed proof targets always preferred when already smaller, full only when needed.
free={x for x in proof if x in freeTarget and gr.get(freeTarget[x],rank+1)<ir[x]};print('free old edges reused',len(free),flush=True);need=set(proof)-free;byKind={'mixed':defaultdict(set),'full':defaultdict(set)};wit={}
for x in need:
 for y,v,e,c in mixedEx[x]:
  if gr.get(y,rank+1)<ir[x]:byKind['mixed'][v].add(x);wit['mixed',x,v]=(y,e,c)
 for y,v,e,c in fullEx[x]:
  if ir.get(y,rank+1)<ir[x]:byKind['full'][v].add(x);wit['full',x,v]=(y,e,c)
chosen={'mixed':set(),'full':set()};newProof={}
# First cover mandatory full-only source fibers, then greedy mixed for remaining.
mandatory=need-{x for xs in byKind['mixed'].values() for x in xs};print('mandatory full-only refinements',len(mandatory),flush=True)
for kind,domain in [('full',mandatory),('mixed',need-mandatory)]:
 while domain:
  v=max(sorted(byKind[kind]),key=lambda v:len(byKind[kind][v]&domain));g=byKind[kind][v]&domain;assert g
  chosen[kind].add(v)
  for x in g:newProof[x]=(kind,v,*wit[kind,x,v])
  domain-=g
for kind,sel,pa,re,co,ss in [('mixed',chosen['mixed'],mixedParent,mixedRev,mixedCof,mixedSucc),('full',chosen['full'],parent,rev,cof,succ)]:
 cn=set(sel);todo=deque(sorted(cn))
 while todo:
  v=todo.popleft();pr=pa[v][0] if pa[v] and pa[v][0] in co else min(x for x in re[v] if x in co)
  if pr not in cn:cn.add(pr);todo.append(pr)
 rn=set(cn);todo=deque(sorted(rn))
 while todo:
  v=todo.popleft()
  if pa[v] and pa[v][0] not in rn:rn.add(pa[v][0]);todo.append(pa[v][0])
 print(kind,'chosen terminals',len(sel),'cofinal nodes',len(cn),'reach nodes',len(rn),'witness cells',sum(x[0]==kind for x in newProof.values()),flush=True)
