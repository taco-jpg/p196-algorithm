"""H13 A inverse growth saturation — exploratory, NOT a Lean theorem.

Original source: research/checkpoints/growth-quotient-return-checker/
(source-replay.tar.gz: GrowthReturnActual, GrowthReturnPhysical,
GrowthReturnChecker, GrowthReturnNumericComplete, GrowthQuotientReturn).
The later head/clock constraints are the stated surviving A branch and
shared continuation in mature-high-chronology/H13OlderGrowth. They are
inputs to this experiment, not new independently replayed theorems.

DFA reads folded raw pairs 0..18, then terminal mask bit 0 for even
width, bit 1+c for odd raw center 2*c. Exact inverse F/G uses low and
reflected-high ports, with previous high emission for G. The inverse
epoch operator on growth-row languages is G^-1 (union of F^-j, j=0..4).
The raw endpoint is retained to enforce genuine chronology; no quotient
representative is chosen. Only fixed-point equality could prove
unbounded language closure, conditional on the A reduction. A resource
cap or a finite-depth exclusion never counts as success.

Receipt: python -u h13_a_inverse_saturation.py --test --cap 50000
PASS 79200 arithmetic cross-checks (widths 2–5, F/G, both terminal types)
terminal 4 both witnesses accepted
A 15 F 7 both witnesses accepted
A 14 G 6 both witnesses accepted
A 13 F 19 both witnesses accepted
A 12 G 121 both witnesses accepted
A 11 F 441 both witnesses accepted
A 10 G 2395 both witnesses accepted
  det 10000 queued 10034 src 2395 g False
A 9 F 9727 both witnesses accepted
  det 10000 queued 13060 src 9727 g False
  det 20000 queued 22050 src 9727 g False
  det 30000 queued 31498 src 9727 g False
  det 40000 queued 41283 src 9727 g False
A 8 F 42177 both witnesses accepted
  det 10000 queued 20300 src 42177 g False
  det 20000 queued 34965 src 42177 g False
  det 30000 queued 45780 src 42177 g False
UNRESOLVED: ('determinization cap', 50002, 'target states', 42177, 'growth', False)

No complete A reader, fixed point, or independent Lean replay obtained.
"""
from functools import lru_cache
import time,sys,random,itertools,argparse
class DFA:
 def __init__(self,t,f,s=0):self.t=t;self.f=f;self.s=s
 def size(self):return len(self.f)
 def accepts(self,x,center=None):
  s=self.s
  for a in x:s=self.t[s][a]
  return bool(self.f[s] & (1 if center is None else 2<<(center//2)))
 def minimize(self):
  t,f=self.t,self.f;p={};part=[p.setdefault(x,len(p)) for x in f]
  while True:
   p={};new=[p.setdefault((part[i],*(part[j] for j in row)),len(p)) for i,row in enumerate(t)]
   if len(p)==max(part)+1:part=new;break
   part=new
  reps=[None]*(max(part)+1)
  for i,x in enumerate(part):reps[x]=i
  start=part[self.s];seen={start:0};q=[start];tr=[];fin=[]
  for x in q:
   i=reps[x];row=[]
   for j in t[i]:
    y=part[j]
    if y not in seen:seen[y]=len(q);q.append(y)
    row.append(seen[y])
   tr.append(tuple(row));fin.append(f[i])
  return DFA(tr,fin)
 def intersect(self,b,combine=lambda x,y:x&y):
  seen={(self.s,b.s):0};q=[(self.s,b.s)];t=[];f=[]
  for i,j in q:
   f.append(combine(self.f[i],b.f[j]));row=[]
   for x,y in zip(self.t[i],b.t[j]):
    k=(x,y)
    if k not in seen:seen[k]=len(q);q.append(k)
    row.append(seen[k])
   t.append(tuple(row))
  return DFA(t,f).minimize()
 def union(self,b):return self.intersect(b,lambda x,y:x|y)
 def eq(self,b):return self.t==b.t and self.f==b.f

def terminal():
 t=[tuple(1 if x==4 else 3 for x in range(19)),tuple(2 if x==3 else 3 for x in range(19)),tuple(2 if x==9 else 3 for x in range(19)),(3,)*19]
 return DFA(t,[0,0,1,0]).minimize()
def residue(r):
 return DFA([tuple((i+x)%9 for x in range(19)) for i in range(9)],[(int(i==r)|sum(2<<c for c in range(10) if (i+c)%9==r)) for i in range(9)]).minimize()
def preimage(d,g,choices=(),maxstates=120000):
 live=[bool(x) for x in d.f]
 while True:
  new=[a or any(live[j] for j in row) for a,row in zip(live,d.t)]
  if new==live:break
  live=new
 if not live[d.s]:return DFA([(0,)*19],[0])
 @lru_cache(None)
 def endmask(node):
  s,l,h,p=node;mask=0
  if l==h and d.f[s]&((2<<p) if g else 1):mask|=1
  for c in range(10):
   a=(2*c+l)%10
   if h!=(2*c+l)//10:continue
   if g:
    if d.f[d.t[s][a+p]]&1:mask|=2<<c
   elif d.f[s]&(2<<a):mask|=2<<c
  return mask
 @lru_cache(None)
 def nfa(node,x):
  s,l,h,p=node;lo=(x+l)//10;a=(x+l)%10;out=[]
  for r in range(2):
   if (x+r)//10!=h:continue
   b=(x+r)%10;y=a+(p if g else b);dst=d.t[s][y]
   if live[dst]:out.append((dst,lo,r,b if g else 0))
  return tuple(out)
 req=tuple(frozenset(c) for c in choices);m=max(1,len(req));start=(0,((d.s,0,int(g),int(g)),));dead=(m,())
 q=[start];seen={start:0};t=[];f=[]
 for i,(j,nodes) in enumerate(q):
  if i%10000==0 and i:print('  det',i,'queued',len(q),'src',d.size(),'g',g,flush=True)
  if len(q)>maxstates:raise RuntimeError(('determinization cap',len(q),'target states',d.size(),'growth',g))
  mask=0
  if j>=m:
   for node in nodes:mask|=endmask(node)
  f.append(mask);row=[]
  for x in range(19):
   if (j==0 and x==0) or (j<len(req) and x not in req[j]):k=dead
   else:
    nxt=tuple(sorted(set(y for node in nodes for y in nfa(node,x))))
    k=(min(j+1,m),nxt) if nxt else dead
   if k not in seen:seen[k]=len(q);q.append(k)
   row.append(seen[k])
  t.append(tuple(row))
 return DFA(t,f).minimize()
def raw(x):
 d=list(map(int,str(x)));a=[v+w for v,w in zip(d,d[::-1])];return a[:len(a)//2],a[len(a)//2] if len(a)%2 else None
def step(x):return x+int(str(x)[::-1])
HEADS=[[[10],[1,10],[7,16]],[[1],[2],[8]],[[2],[4],[17]],[[4],[9],[15]],[[9],[9],[11]],[[10],[9]],[[1],[0]],[[2],[1]],[[4],[2]],[[8],[4]],[[16],[9]],[[7],[6]],[[14],[13]],[[5],[9]],[[11],[9]],[[2],[1]]]
CLOCKS='GFFFGGFFFFGFGFGF'
WITNESSES=[(917995206436997619997007900050000000050001,0),(153399919229939959999362006105600903320000,3)]

def direct(xs,c):
 q=xs+([] if c is None else [c])+xs[::-1]
 n=sum(v*10**i for i,v in enumerate(q))
 return len(str(n))>len(q),raw(n)

def selftest():
 rng=random.Random(196);words=[]
 for m in [1,2]:
  for xs in itertools.product(range(19),repeat=m):
   if xs[0]:
    for c in [None]+list(range(0,19,2)):words.append((list(xs),c))
 for i in range(10):
  n=5;d=DFA([tuple(rng.randrange(n) for _ in range(19)) for _ in range(n)],[rng.randrange(2048) for _ in range(n)])
  for g in [False,True]:
   p=preimage(d,g)
   for xs,c in words:
    cg,w=direct(xs,c)
    assert p.accepts(xs,c)==(cg==g and d.accepts(*w)),(i,g,xs,c,w)
 print('PASS',len(words)*20,'arithmetic cross-checks (widths 2–5, F/G, both terminal types)',flush=True)

def run(cap):
 trajectories=[]
 for x,offset in WITNESSES:
  for _ in range(offset):x=step(x)
  w=[]
  assert x%9==1 and len(str(x))%2==0
  for i in range(17):
   w.append(raw(x));y=step(x)
   if i<16:
    assert ('G' if len(str(y))>len(str(x)) else 'F')==CLOCKS[i]
    assert all(w[-1][0][j] in cs for j,cs in enumerate(HEADS[i]))
   x=y
  assert str(x)==str(x)[::-1]
  trajectories.append(w)
 a=terminal();assert all(a.accepts(*w[16]) for w in trajectories)
 print('terminal',a.size(),'both witnesses accepted',flush=True)
 for j in reversed(range(16)):
  a=preimage(a,CLOCKS[j]=='G',HEADS[j],cap)
  assert all(a.accepts(*w[j]) for w in trajectories)
  print('A',j,CLOCKS[j],a.size(),'both witnesses accepted',flush=True)
 # These intersections are redundant for the specified chronology and terminal
 # (six growths; terminal digit-sum residue 7; 2^16=7 mod 9).
 a=a.intersect(DFA([(0,)*19],[1])).intersect(residue(1))
 print('A FINAL',a.size(),flush=True)
 seed=196
 for i in range(20):seed=step(seed)
 sr=raw(seed);print('entry',sr,a.accepts(*sr),flush=True)
 cur=a;old=a;n=0
 # No finite-depth success criterion: only actual fixed-point equality.
 while True:
  n+=1;f=cur;out=None
  for j in range(5):
   g=preimage(f,True,maxstates=cap)
   print('epoch',n,'flats',j,'G inverse',g.size(),'F target',f.size(),flush=True)
   out=g if out is None else out.union(g)
   if j<4:f=preimage(f,False,maxstates=cap)
  new=old.union(out)
  print('epoch',n,'frontier',out.size(),'closure',new.size(),'entry?',new.accepts(*sr),flush=True)
  if new.accepts(*sr):
   print('ROOT INCLUDED: investigate exact numerical path; no exclusion.',flush=True);return
  if new.eq(old):
   print('STABLE! Unbounded regular closure candidate; requires independent Lean replay.',n,flush=True);return
  old=new;cur=out

if __name__=='__main__':
 parser=argparse.ArgumentParser(description='Experimental exact raw F/G inverse-language saturation; not a Lean proof.')
 parser.add_argument('--cap',type=int,default=50000);parser.add_argument('--test',action='store_true');args=parser.parse_args()
 if args.test:selftest()
 try:run(args.cap)
 except RuntimeError as exc:
  print('UNRESOLVED:',exc,flush=True);sys.exit(2)
