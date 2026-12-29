"""Generate positive hybrid rank witnesses only, not an exhaustion oracle."""
from pathlib import Path
import json
outdir=Path(__file__).resolve().parent
exec((outdir/'diagnostic-hybrid-free-head1.py').read_text())
assert len(ir)==len(possible) and len(gr)==223*11
# All chosen proof witnesses strictly descend common rank. Full and mixed
# selected nodes are separately certified by chronological paths and marked predecessors.
for x in free:assert gr[freeTarget[x]]<ir[x]
for x,(kind,v,y,e,c) in newProof.items():assert (gr[y] if kind=='mixed' else ir[y])<ir[x]
assert set(proof)==free|set(newProof)
pack=lambda i:states[i][0]*29+states[i][1]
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
limit=rank+1
rsI=[[ir.get((i,z),limit) for z in range(11)] for i in range(len(states))];rsG=[[gr[a,z] for z in range(11)] for a in range(223)]
wi=[]
for i in range(len(states)):
 row=[]
 for z in range(11):
  x=(i,z)
  if x in free:row.append((1,0,None,0))
  elif x in newProof:
   k,v,y,e,c=newProof[x];row.append((2 if k=='mixed' else 3,nodeIndex[k][v],e,c))
  else:row.append((0,0,None,0))
 wi.append(row)
index=[[] for _ in range(223)]
for i,(a,b) in enumerate(states):index[a].append((b,i))
for r in index:r.sort()
D={'index':index,'limit':limit,'rankI':rsI,'rankG':rsG,'witness':wi,'mixed':graphs['mixed'],'full':graphs['full'],'counts':{'eligible':len(possible),'free':len(free),'mixed':sum(x[0]=='mixed' for x in newProof.values()),'full':sum(x[0]=='full' for x in newProof.values())}}
(outdir/'full-hybrid-data.json').write_text(json.dumps(D,separators=(',',':'))+'\n')
print('EXACT POSITIVE DATA',D['counts'],'limit',limit,'nodes',[(k,len(v['nodes'])) for k,v in graphs.items()],flush=True)
