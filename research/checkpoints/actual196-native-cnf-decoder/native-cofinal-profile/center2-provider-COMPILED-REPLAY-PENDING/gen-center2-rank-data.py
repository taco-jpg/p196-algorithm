"""PRELIMINARY positive cofinal witness generation for compact223+center2.
Only selected reachable/marked predecessor nodes and descending group witnesses
are exported, to be independently checked in Lean. No scalar oracle trusted.
"""
from pathlib import Path
import json
from collections import defaultdict,deque,Counter
outdir=Path(__file__).resolve().parent
p=outdir
# Use exact original scalar data and previous positive witness-selection algorithm.
# The pre-existing head1 provider selection is REPLACED, not conjoined.
sm=(p/'diagnostic-mixed-head1.py').read_text().replace('T0,F0=D[','_,Tcen,Fcen=multpre([[0]*19],[tuple(1<<i for i in range(11))]);Ucen,Gcen,_=multiMin(Tcen,Fcen);_,Tcen2,Fcen2=multpre(Ucen,Gcen);U1,G1,_=multiMin(Tcen2,Fcen2)\nT0,F0=D[')
s=(p/'diagnostic-hybrid-free-head1.py').read_text().replace("exec((p/'diagnostic-mixed-head1.py').read_text().split('# Group rank:')[0])","exec(sm.split('# Group rank:')[0])")
exec(s)
assert len(ir)==len(possible)==4983 and len(gr)==223*11 and len(states)==459
# Only old GROUP ranks are exported; every direct mixed/free witness
# decreases its source group rank, and the unique full fallback is
# immediately followed by a mixed exit to a lesser group.
for x in free:assert gr[freeTarget[x]]<gr[group(x)]
for x,(kind,v,y,e,c) in newProof.items():
 if kind=='mixed':assert gr[y]<gr[group(x)]
 else:
  assert kind=='full' and y not in free
  kt,vt,g,et,ct=newProof[y];assert kt=='mixed' and gr[g]<gr[group(x)]
assert set(proof)==free|set(newProof)
pack=lambda i:states[i][0]*145+states[i][1]
nodeIndex={};graphs={}
for kind,sel,pa,re,co,ss,dep in [('mixed',chosen['mixed'],mixedParent,mixedRev,mixedCof,mixedSucc,mixedDepth),('full',chosen['full'],parent,rev,cof,succ,depth)]:
 cn=set(sel);cp={};todo=deque(sorted(cn))
 while todo:
  v=todo.popleft();pr=pa[v][0] if pa[v] and pa[v][0] in co else min(x for x in re[v] if x in co)
  cp[v]=(pr,*ss[pr][v]);
  if pr not in cn:cn.add(pr);todo.append(pr)
 rn=set(cn);todo=deque(sorted(rn))
 while todo:
  v=todo.popleft()
  if pa[v] and pa[v][0] not in rn:rn.add(pa[v][0]);todo.append(pa[v][0])
 nodes=sorted(rn,key=lambda v:(dep[v],v));ni={v:i for i,v in enumerate(nodes)};nodeIndex[kind]=ni
 nod=[(j,pack(a),b if kind=='mixed' else pack(b)) for j,a,b in nodes]
 parents=[(ni[pa[v][0]],*pa[v][1:]) if pa[v] else (0,0,0) for v in nodes]
 marks=[v in cn for v in nodes];pred=[(ni[cp[v][0]],*cp[v][1:]) if v in cn else (0,0,0) for v in nodes]
 assert all(i==0 or parents[i][0]<i for i in range(len(nodes)));assert all(not marks[i] or marks[pred[i][0]] for i in range(len(nodes)))
 graphs[kind]={'nodes':nod,'parents':parents,'marks':marks,'pred':pred}
# Compress administrative event order to the actual dependency graph height.
# Every retained positive mixed/free witness contributes one old-group edge;
# the unique full witness contributes its checked two-hop final old group.
deps=defaultdict(set)
for x in free:deps[group(x)].add(freeTarget[x])
for x,(kind,v,y,e,c) in newProof.items():
 if kind=='mixed':deps[group(x)].add(y)
 else:deps[group(x)].add(newProof[y][2])
assert all(gr[y]<gr[x] for x,ys in deps.items() for y in ys)
small={}
for x in sorted(gr,key=lambda x:(gr[x],x)):
 small[x]=max((small[y]+1 for y in deps[x]),default=0)
assert all(small[y]<small[x] for x,ys in deps.items() for y in ys)
limit=max(small.values())+1;rsG=[[small[a,z] for z in range(11)] for a in range(223)]
print('compressed group height',limit-1,'dependency edges',sum(map(len,deps.values())),flush=True)
wi=[];exc=[]
for i in range(len(states)):
 row=[]
 for z in range(11):
  x=(i,z)
  if x in free:row.append((1,0,None,0))
  elif x in newProof:
   k,v,y,e,c=newProof[x];row.append((2 if k=='mixed' else 3,nodeIndex[k][v],e,c))
   if k=='full':
    kt,vt,g,et,ct=newProof[y];assert kt=='mixed';exc.append({'source':[*states[x[0]],x[1]],'intermediate':[*states[y[0]],y[1]],'fullWitness':[nodeIndex[k][v],e,c],'mixedWitness':[nodeIndex[kt][vt],et,ct],'coarseTarget':g})
  else:row.append((0,0,None,0))
 wi.append(row)
assert len(exc)==1 and exc[0]['source']==[22,117,0] and exc[0]['intermediate']==[96,133,0] and list(exc[0]['coarseTarget'])==[19,10]
index=[[] for _ in range(223)]
for i,(a,b) in enumerate(states):index[a].append((b,i))
for r in index:r.sort()
D={'index':index,'limit':limit,'rankG':rsG,'witness':wi,'mixed':graphs['mixed'],'full':graphs['full'],'exception':exc[0],'counts':{'eligible':len(possible),'free':len(free),'mixed':sum(x[0]=='mixed' for x in newProof.values()),'full':sum(x[0]=='full' for x in newProof.values())}}
(outdir/'center2-cofinal-rank-data.json').write_text(json.dumps(D,separators=(',',':'))+'\n')
(outdir/'center2-fiber-data.json').write_text(json.dumps({'fiber':[[b for b,i in r] for r in index]},separators=(',',':'))+'\n')
print('POSITIVE DATA',D['counts'],'group rank limit',limit,'nodes',[(k,len(v['nodes'])) for k,v in graphs.items()],'special',exc[0],flush=True)
