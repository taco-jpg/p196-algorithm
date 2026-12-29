"""Symbolic exact local Pre image over reduced ordered MDD; diagnostic only.
No literal full boundary-vector set or width search. Abort at node/time cap."""
exec(open('class3_pair_cycle_diag.py').read().split('for i in [3,11')[0])
from functools import lru_cache
import time
start=time.monotonic();LIMIT=60000;SECONDS=45
Pal=[tuple(s for s in S if any(ok(g,s,v) for v in range(19))) for g in (0,1)]
# signature labels common across phase
labels=list(S);ix={s:i for i,s in enumerate(labels)}
domains=[[ix[s] for s in Pal[g]] for g in (0,1)]
PRE={(g,ti,v):tuple(ix[s] for s in Pal[g] if advance(g,s,labels[ti][1],v)==labels[ti]) for g in (0,1) for ti in domains[g] for v in range(19)}
seed=[ix[(a,b,sum(1<<v for v in c))] for a,b,c in [sig(g,paths[34][j],paths[34][j+1]) for j,g in enumerate(w)]]
target=[ix[stable(g,6 if j%2==0 else 12)] for j,g in enumerate(w)]
nodes=[(),()];intern={}
class Budget(Exception):pass
def node(E):
 key=tuple(sorted((a,c) for a,c in E.items() if c))
 if not key:return 0
 if key in intern:return intern[key]
 if len(nodes)>=LIMIT or time.monotonic()-start>SECONDS:raise Budget()
 i=len(nodes);nodes.append(key);intern[key]=i;return i
def singleton(xs):
 n=1
 for x in reversed(xs):n=node({x:n})
 return n
@lru_cache(None)
def union(a,b):
 if not a:return b
 if not b or a==b:return a
 if a>b:return union(b,a)
 assert a!=1 and b!=1
 E=dict(nodes[a])
 for x,c in nodes[b]:E[x]=union(E.get(x,0),c)
 return node(E)
def contains(root,seq):
 for x in seq:
  root=dict(nodes[root]).get(x,0)
  if not root:return False
 return root==1
def pre(root):
 @lru_cache(None)
 def rec(j,t,nxt,t0):
  E={};g=w[j]
  if j==13:
   assert nxt==1
   return node({o:1 for o in PRE[g,t,labels[t0][1]]})
  for u,ch in nodes[nxt]:
   opts=PRE[g,t,labels[u][1]]
   if not opts:continue
   R=rec(j+1,u,ch,t0)
   for o in opts:E[o]=union(E.get(o,0),R)
  return node(E)
 R=0
 for t0,ch in nodes[root]:R=union(R,rec(0,t0,ch,t0))
 return R
def shape(root):
 @lru_cache(None)
 def rec(j,n,prev,first):
  if j==14:return n if ok(w[13],labels[prev],labels[first][1]) else 0
  E={}
  for t,ch in nodes[n]:
   if ok(w[j-1],labels[prev],labels[t][1]):E[t]=rec(j+1,ch,t,first)
  return node(E)
 return node({t:rec(1,ch,t,t) for t,ch in nodes[root]})
@lru_cache(None)
def count(n):
 if n<=1:return n
 return sum(count(ch) for a,ch in nodes[n])
def witness_next(s,root):
 # local Pre constrained to target MDD; exact cyclic anchor
 for t0,ch in nodes[root]:
  def rec(j,t,n):
   if j==13:return [t] if s[j] in PRE[w[j],t,labels[t0][1]] else None
   for u,c in nodes[n]:
    if s[j] in PRE[w[j],t,labels[u][1]]:
     tail=rec(j+1,u,c)
     if tail is not None:return [t]+tail
  v=rec(0,t0,ch)
  if v is not None:return v
 return None
try:
 R=singleton(target);layers=[R]
 print('root',count(R),flush=True)
 for k in range(1,15):
  p=shape(pre(R));U=union(R,p)
  print('depth',k,'nodes',len(nodes),'count',count(U),'seconds',round(time.monotonic()-start,2),'seed',contains(U,seed),flush=True)
  if contains(U,seed):
   cur=seed;path=[cur]
   for prev in reversed(layers):
    if cur==target:break
    cur=witness_next(cur,prev);assert cur is not None;path.append(cur)
   assert cur==target
   print('WITNESS',[[labels[t] for t in s] for s in path],flush=True);break
  if U==R:print('FIXED POINT no seed',flush=True);break
  R=U;layers.append(R)
except Budget:
 print('BUDGET',len(nodes),round(time.monotonic()-start,2),flush=True)
