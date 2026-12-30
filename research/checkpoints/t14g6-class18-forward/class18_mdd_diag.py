"""Symbolic exact local Pre image over reduced ordered MDD; diagnostic only.
No literal full boundary-vector set or width search. Abort at node/time cap."""
exec(open('backward_column_diag.py').read().split('\nfor x in (6,12):')[0])
exec(open('gen_class3_columns5.py').read().split('def digits(c,p):')[1].split('def append_digit')[0].join(['def digits(c,p):','']))
import ast
from pathlib import Path
w=[int(c) for c in '00101010010101']
parts=ast.literal_eval(next(x.split(':=',1)[1].strip() for x in Path('FourteenG6Class18Tables.lean').read_text().splitlines() if x.startswith('def parts4')))
paths=[tuple(tuple(row) for row in p) for block in parts for p in block]

from functools import lru_cache
import time
start=time.monotonic();LIMIT=60000;SECONDS=45
Pal=[tuple(s for s in S if any(ok(g,s,v) for v in range(19))) for g in (0,1)]
# signature labels common across phase
labels=list(S);ix={s:i for i,s in enumerate(labels)}
domains=[[ix[s] for s in Pal[g]] for g in (0,1)]
PRE={(g,ti,v):tuple(ix[s] for s in Pal[g] if advance(g,s,labels[ti][1],v)==labels[ti]) for g in (0,1) for ti in domains[g] for v in range(19)}
seeds=[[ix[(a,b,sum(1<<v for v in c))] for a,b,c in [sig(g,p[j],p[j+1]) for j,g in enumerate(w)]] for p in paths]
import sys
x=int(sys.argv[1]);target=[ix[stable(g,x if j%2==0 else 18-x)] for j,g in enumerate(w)]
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
  print('depth',k,'nodes',len(nodes),'count',count(U),'seconds',round(time.monotonic()-start,2),'seeds',[i for i,seed in enumerate(seeds) if contains(U,seed)],flush=True)
  if any(contains(U,seed) for seed in seeds):
   cur=next(seed for seed in seeds if contains(U,seed));path=[cur]
   for prev in reversed(layers):
    if cur==target:break
    cur=witness_next(cur,prev);assert cur is not None;path.append(cur)
   assert cur==target
   print('WITNESS',[[labels[t] for t in s] for s in path],flush=True);break
  if U==R:
   D=[set() for _ in range(14)];N={R}
   for j in range(14):
    N2=set()
    for n in N:
     for u,ch in nodes[n]:D[j].add(u);N2.add(ch)
    N=N2
   P=1
   for ds in reversed(D):P=node({u:P for u in ds})
   P=shape(P)
   print('FIXED POINT no seed; shape rectangle',count(P),P==R,flush=True)
   print('D',[[labels[a] for a in sorted(d)] for d in D],flush=True);break
  R=U;layers.append(R)
except Budget:
 print('BUDGET',len(nodes),round(time.monotonic()-start,2),flush=True)
