import sys
sys.argv=['x','6']
exec(open('class16_mdd_diag.py').read().split('try:')[0])
def post(root):
 @lru_cache(None)
 def rec(j,s,nxt,a,a0):
  E={};g=w[j]
  if j==13:
   assert nxt==1
   t=advance(g,labels[s],a,a0)
   return node({ix[t]:1}) if t[2] else 0
  for v in range(19):
   t=advance(g,labels[s],a,v)
   if not t[2]:continue
   R=0
   for u,ch in nodes[nxt]:
    R=union(R,rec(j+1,u,ch,v,a0))
   E[ix[t]]=union(E.get(ix[t],0),R)
  return node(E)
 R=0
 for s,ch in nodes[root]:
  for a in range(19):R=union(R,rec(0,s,ch,a,a))
 return R
try:
 s0=seeds[1];R=singleton(s0);layers=[R]
 targets=[[ix[stable(g,x if j%2==0 else 18-x)] for j,g in enumerate(w)] for x in (6,12)]
 print('root',count(R),flush=True)
 for k in range(1,100):
  U=union(R,post(R))
  print('depth',k,'nodes',len(nodes),'count',count(U),'seconds',round(time.monotonic()-start,2),'targets',[x for x,t in zip((6,12),targets) if contains(U,t)],flush=True)
  if any(contains(U,t) for t in targets):print('TARGET',k);break
  if U==R:
   print('FIXED POINT no target',flush=True)
   D=[set() for _ in range(14)];N={R}
   for j in range(14):
    N2=set()
    for n in N:
     for u,ch in nodes[n]:D[j].add(u);N2.add(ch)
    N=N2
   P=1
   for ds in reversed(D):P=node({u:P for u in ds})
   P=shape(P)
   print('D',[[labels[a] for a in sorted(d)] for d in D],flush=True)
   print('shape rectangle count',count(P),'equal',P==R,'rect closure',union(P,post(P))==P,flush=True)
   break
  R=U;layers.append(R)
except Budget:
 print('BUDGET',len(nodes),round(time.monotonic()-start,2),flush=True)
