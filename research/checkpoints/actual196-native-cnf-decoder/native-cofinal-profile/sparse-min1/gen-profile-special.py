import json,gzip,base64,os
from pathlib import Path
from collections import deque,defaultdict,Counter
outdir=Path(__file__).resolve().parent
os.chdir(outdir.parent.parent)
exec(open('coarse.py').read().split('for rej,depth,tag')[0])
D=json.loads(gzip.decompress(base64.b64decode(open('depth3-compact/depth3-data.json.gz.b64').read())))
T0,F0=D['compactTr'],D['compactFinal'];O=D['layers'][0]['trans'];ids={(0,0):0};todo=deque(ids);states=[];T=[];F=[];word={(0,0):[]}
while todo:
 a,b=todo.popleft();states.append((a,b));F.append(F0[a]);rr=[]
 for q in range(19):
  v=(T0[a][q],O[b][q]);
  if v not in ids:ids[v]=len(ids);todo.append(v);word[v]=word[a,b]+[q]
  rr.append(ids[v])
 T.append(rr)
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
cof=seen-peeled;rv=defaultdict(list);ex=defaultdict(list)
for v in sorted(cof):
 i,a,b=v
 for z in range(11):
  for e,c in finishRows(i,z):
   x,y=(a,z),(T[b][e] if e is not None else b,c);rv[y].append((x,v,e,c));ex[x].append((y,v,e,c))
rank={(a,z):0 for a in range(len(T)) for z in range(11) if not F[a][z]};q=deque(sorted(rank))
while q:
 y=q.popleft()
 for x,v,e,c in rv[y]:
  if x not in rank:rank[x]=rank[y]+1;q.append(x)
special={(i,z) for i,(a,b) in enumerate(states) if a in (6,22) for z in range(11)}
print('special',len(special),'missing',[(states[i],z) for i,z in sorted(special-rank.keys())])
need=set(special);pathEdges={};picked=set();todo=deque(sorted(need));chosen={}
# Choose minimum shallow reach path with same descending target rank, prefer reused graph node.
while todo:
 x=todo.popleft()
 if x in pathEdges or rank[x]==0:continue
 es=[(y,v,e,c) for y,v,e,c in ex[x] if y in rank and rank[y]<rank[x]]
 y,v,e,c=min(es,key=lambda row:(row[1] not in picked,depth[row[1]],row[1],row[0]))
 pathEdges[x]=(y,v,e,c);picked.add(v);todo.append(y)
cn=set(picked);cp={};todo=deque(sorted(cn))
while todo:
 v=todo.popleft();p=parent[v][0] if parent[v] and parent[v][0] in cof else min(x for x in rev[v] if x in cof)
 cp[v]=(p,*succ[p][v]);
 if p not in cn:cn.add(p);todo.append(p)
rn=set(cn);todo=deque(sorted(rn))
while todo:
 v=todo.popleft()
 if parent[v] and parent[v][0] not in rn:rn.add(parent[v][0]);todo.append(parent[v][0])
nodes=sorted(rn,key=lambda v:(depth[v],v));ni={v:i for i,v in enumerate(nodes)}
pack=lambda i:states[i][0]*4+states[i][1]
nod=[(i,pack(a),pack(b)) for i,a,b in nodes]
pa=[(ni[parent[v][0]],*parent[v][1:]) if parent[v] else (0,0,0) for v in nodes]
mk=[v in cn for v in nodes];pd=[(ni[cp[v][0]],*cp[v][1:]) if v in cn else (0,0,0) for v in nodes]
cells=sorted(set(special)|set(pathEdges)|{y for y,v,e,c in pathEdges.values()},key=lambda x:(rank[x],x));ci={x:i for i,x in enumerate(cells)}
cs=[(pack(a),z) for a,z in cells];edges=[(ci[pathEdges[x][0]],ni[pathEdges[x][1]],*pathEdges[x][2:]) if x in pathEdges else (0,0,None,0) for x in cells];bad=[rank[x]==0 for x in cells]
print('joint graph',len(seen),'cofinal',len(cof),'selected nodes',len(picked),'marked',len(cn),'all',len(rn),'cells',len(cs),'path edges',len(pathEdges))
assert all(i==0 or pa[i][0]<i for i in range(len(pa)));assert all(not mk[i] or mk[pd[i][0]] for i in range(len(mk)))
assert all(bad[i] or edges[i][0]<i for i in range(len(cs)))
fib=defaultdict(list)
for a,b in states:fib[a].append(b)
allowed=[sorted(fib[a]) for a in range(223)]
print('fiber exception',[(a,b) for a,b in enumerate(allowed) if len(b)>1]); assert len(states)==226
M={'node':nod,'parent':pa,'marked':mk,'pred':pd,'cells':cs,'edges':edges,'bad':bad,'fiber':allowed,'special':[(pack(a),z,ci[(a,z)]) for a,z in sorted(special)]}
(outdir/'profile-special-data.json').write_text(json.dumps(M,separators=(',',':'))+'\n')
