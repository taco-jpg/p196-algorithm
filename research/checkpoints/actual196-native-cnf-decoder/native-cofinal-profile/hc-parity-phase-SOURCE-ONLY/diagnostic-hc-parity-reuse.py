"""UNVERIFIED positive witness selection using two-step cycles and sparse
45-H-rank override. Minimize new original mixed arcs by giving existing
strict-checked parent / marked predecessor arcs cost zero.
"""
from pathlib import Path
import os,json,gzip,base64,collections,heapq
out=Path(__file__).resolve().parent;os.chdir(out.parent.parent)
exec(open('coarse.py').read().split('for rej,depth,tag')[0]);D=json.loads(gzip.decompress(base64.b64decode(open('depth3-compact/depth3-data.json.gz.b64').read())));H=json.load(open('depth3-compact/prefix-split/head1-table-data.json'));C=json.load(open('depth3-compact/prefix-split/center-tables-data.json'))['2'];Ts=[D['compactTr'],H['miniTr'],C['minTransitions']];pr=json.load(open('depth3-compact/prefix-split/combined-hc-rank-data.json'));ov={tuple(g):v for g,old,v in json.load(open('depth3-compact/prefix-split/hc-parity-rerank-diagnostic.json'))['overrides']};F0,FH,FC=D['compactFinal'],H['miniFin'],C['minFinal']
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
def rank(g):return ov.get(g,pr['rank'+g[0]][g[1]][g[2]])
def oldrank(g):return pr['rank'+g[0]][g[1]][g[2]]
def rmin(a,z,p):x,h,c=states[a];return min(rank(('H',idsH[x,h],z,p)),rank(('C',idsC[x,c],z,p)))
def oldmin(a,z):x,h,c=states[a];return min(oldrank(('H',idsH[x,h],z,0)),oldrank(('C',idsC[x,c],z,0)))
def unpackHC(a):return (a//(29*145),a//145%29,a%145)
def decodeOld(tag,i):return (i//(29 if tag=='H'else 145),i%(29 if tag=='H'else 145))
def packHC(a):x,h,c=states[a];return (x*29+h)*145+c
def packOld(tag,b):x,h=(SH if tag=='H'else SC)[b];return x*(29 if tag=='H'else 145)+h
def dijkstra(seeds,succ,oldedge):
 # seed key -> (cost, payload); payload for chosen cycle anchor.
 dist={k:v[0] for k,v in seeds.items()};payload={k:v[1] for k,v in seeds.items()};parent={k:None for k in seeds}
 Q=[(d,k)for k,d in dist.items()];heapq.heapify(Q);done=set()
 while Q:
  d,k=heapq.heappop(Q)
  if k in done or d!=dist[k]:continue
  done.add(k);v,p=k
  for w in succ[v]:
   knew=(w,1-p);nd=d+(0 if (v,w)in oldedge else 1)
   if nd<dist.get(knew,10**9):
    dist[knew]=nd;parent[knew]=k;payload[knew]=None;heapq.heappush(Q,(nd,knew))
 return dist,parent,payload
compbad={ (a,p) for a in range(223)for p in (0,1)}
q=collections.deque([(0,0)]);reach={(0,0)}
while q:
 a,p=q.popleft()
 for b in Ts[0][a]:
  x=(b,1-p)
  if x not in reach:reach.add(x);q.append(x)
compbad-=reach;ex={(17,17,0),(41,73,1),(50,82,1),(95,138,0)}
oldexcluded={0,1,2,4,7,11};headex={(0,0),(2,2),(3,3),(4,4),(3,5),(5,6),(7,8),(11,13)}
need={(i,z,p)for i,(a,h,c)in enumerate(states)for z in range(11)for p in(0,1)if a not in oldexcluded and (a,h)not in headex and not(h in[6,7,9]and c in[4,5,7])and FH[h][z]and FC[c][z]and F0[a][z]and(a,p)not in compbad and(a,c,p)not in ex}
# Candidates ranked by reusable old mask, old node, density path cost, tag.
best={};graphs={}
for tag,U,idx in [('H',UH,idsH),('C',UC,idsC)]:
 start=(0,0,0);seen={start};todo=collections.deque([start]);succ={}
 while todo:
  cur=todo.popleft();i,a,b=cur;es={(j,T[a][q],U[b][o]):(q,o)for q in range(19)for j,o in stepRows(i,q)};succ[cur]=es
  for y in es:
   if y not in seen:seen.add(y);todo.append(y)
   assert len(seen)<25000
 g=pr['graph'+tag];N=len(g['nodes'])
 oldmap=[(row,ids[unpackHC(a)],idx[decodeOld(tag,b)])for row,a,b in g['nodes']]
 oldidx={v:i for i,v in enumerate(oldmap)};oldedge={}
 for i in range(N):
  for kind,vals in [('reach',g['parents']),('pred',g['pred'])]:
   if (kind=='reach'and i==0)or(kind=='pred'and not g['marks'][i]):continue
   j,q,o=vals[i];v,w=oldmap[j],oldmap[i]
   assert w in succ[v]
   oldedge[v,w]=(j,i,kind,q,o);succ[v][w]=(q,o)
 reachDist,reachParent,_=dijkstra({(start,0):(0,None)},succ,oldedge)
 seeds={}
 for v,p in reachDist:
  for w in succ[v]:
   if v not in succ[w]:continue
   cost=reachDist[v,p]+int((v,w)not in oldedge)+int((w,v)not in oldedge)
   if (v,p)not in seeds or cost<seeds[v,p][0]:seeds[v,p]=(cost,w)
 denseDist,denseParent,denseAnchor=dijkstra(seeds,succ,oldedge)
 for (i,a,b),p in denseDist:
  v=i,a,b;oi=oldidx.get(v)
  for z in range(11):
   x=a,z,p
   if x not in need:continue
   rows=list(finishRows(i,z))
   gs=[((tag,U[b][e]if e is not None else b,c,(p+(e is not None))%2),e,c)for e,c in rows]
   lower=[(gr,e,c)for gr,e,c in gs if rank(gr)<rmin(a,z,p)]
   if not lower:continue
   oldmask=oi is not None and bool(g['nodeMasks'][oi]>>z&1)
   # Reuse original existential lower row if every old-lower row survives.
   oldsafe=oldmask and all(rank(gr)<rmin(a,z,p)for gr,e,c in gs if oldrank(gr)<oldmin(a,z))
   cost=(not oldsafe,not oldmask,oi is None,denseDist[v,p],tag,v)
   cand=(cost,tag,v,p,lower[0][1],lower[0][2],oldsafe,oldmask)
   if x not in best or cost<best[x][0]:best[x]=cand
 graphs[tag]=(succ,oldmap,oldidx,oldedge,reachDist,reachParent,denseDist,denseParent,denseAnchor)
 print(tag,'nodes',len(seen),'oldnodes',len(oldmap),'oldedges',len(oldedge),'dense phase nodes',len(denseDist),flush=True)
assert need==best.keys(),(len(need),len(best))
print('required',len(need),'old-mask exact lower reuse',sum(x[6]for x in best.values()),'oldmask',sum(x[7]for x in best.values()),flush=True)
result={}
for tag,G in graphs.items():
 succ,oldmap,oldidx,oldedge,rd,rp,dd,dp,da=G
 terminals=collections.defaultdict(dict)
 for x,val in best.items():
  _,kind,v,p,e,c,oldsafe,oldmask=val
  if kind==tag:terminals[v,p][x[1]]=(e,c,oldsafe,oldmask)
 dense=set();reach=set();edges=set();anchors=set()
 for k in terminals:
  while k not in dense:
   dense.add(k);par=dp[k]
   if par is None:
    v,p=k;w=da[k];anchors.add(k);edges.add((v,w));edges.add((w,v))
    rr=k
    while rr not in reach:
     reach.add(rr);rrp=rp[rr]
     if rrp is None:break
     edges.add((rrp[0],rr[0]));rr=rrp
    break
   edges.add((par[0],k[0]));k=par
 vertices={v for v,p in dense|reach}|{x for e in edges for x in e}
 Enew=edges-oldedge.keys()
 print(tag,'terminal phase nodes',len(terminals),'distinct terminal nodes',len({v for v,p in terminals}),'dense phase nodes',len(dense),'anchor phase nodes',len(anchors),'reach phase nodes',len(reach),'vertices',len(vertices),'new vertices',len(vertices-oldidx.keys()),'edges',len(edges),'new arcs',len(Enew),'old lower reused',sum(t[2]for d in terminals.values()for t in d.values()),'new lower bits',sum(not t[2]for d in terminals.values()for t in d.values()),flush=True)
 # Store the candidate certificate in actual packed coordinates with
 # explicit chosen original arcs, not private/local paths.
 def pack(v):i,a,b=v;return [i,packHC(a),packOld(tag,b)]
 def phase(k):v,p=k;return [pack(v),p]
 result[tag]={'terminals':[[phase(k),[[z,*row]for z,row in sorted(d.items())]]for k,d in sorted(terminals.items())],
  'denseParents':[[phase(k),phase(dp[k]) if dp[k] is not None else None,pack(da[k])if dp[k] is None else None]for k in sorted(dense)],
  'reachParents':[[phase(k),phase(rp[k])if rp[k] is not None else None]for k in sorted(reach)],
  'edges':[[pack(v),pack(w),list(succ[v][w]),list(oldedge[v,w])if(v,w)in oldedge else None]for v,w in sorted(edges)],
  'oldVertices':[[pack(v),oldidx[v]]for v in sorted(vertices&oldidx.keys())]}
(out/'hc-parity-reuse-diagnostic.json').write_text(json.dumps({'status':'UNVERIFIED_CANDIDATE_ONLY','required':len(need),'graphs':result},separators=(',',':'))+'\n')
