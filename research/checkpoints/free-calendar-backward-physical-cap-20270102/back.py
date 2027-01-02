from itertools import product
from collections import defaultdict,deque,Counter
from functools import lru_cache
import json,sys,time

def norm(q,c=0):
 d=[]
 for x in q:c,y=divmod(x+c,10);d.append(y)
 return tuple(d),c

def tiles(p):
 S=[]
 for r in range(2*p):
  for q in product(range(19),repeat=p):
   if len(set(q))==1 or any(q[i]!=q[(r-1-i)%p] for i in range(p)):continue
   if r%2 and q[((r-1)//2)%p]%2:continue
   for c in (0,1):
    d,h=norm(q,c)
    if h!=c:continue
    C=[c]
    for x in q:C.append((x+C[-1])//10)
    S.append((q,r,tuple(C[:-1]),d))
 return S

@lru_cache(None)
def opts(g,l,h,z,y):
 out=[]
 for q in range(19):
  u,A=divmod(q+l,10)
  for v in (0,1):
   B=q+v-10*h
   if 0<=B<=9 and A+(z if g else B)==y:out.append((q,u,v,B if g else -1))
 return out

class Graph:
 def __init__(self,p,W):
  self.p=p;self.W=W;self.S=tiles(p);self.I={(q,r,C):i for i,(q,r,C,d) in enumerate(self.S)};self.pred=defaultdict(list);self.stats=Counter()
  for i,(q,r,C,d) in enumerate(self.S):
   for g in (0,1):
    R=(r+g)%(2*p);Q=tuple(d[j]+d[(R-1-j)%p] for j in range(p))
    for c in (0,1):
     dd,h=norm(Q,c)
     if h!=c:continue
     CC=[c]
     for x in Q:CC.append((x+CC[-1])//10)
     j=self.I.get((Q,R,tuple(CC[:-1])))
     if j is None:continue
     for k in range(p):self.pred[j,g,k,C[k],C[(r-k)%p],d[(r-k)%p] if g else -1].append(i)
 def canonical(self,i,H):
  q,r,C,d=self.S[i];p=self.p
  B=[0]
  for x in H:B.append((x+B[-1])//10)
  if B[-1]!=C[len(H)%p]:return None
  b=len(H)
  while b and H[b-1]==q[(b-1)%p] and B[b-1]==C[(b-1)%p]:b-=1
  H=H[:b]
  if not (H[0] if H else q[0]):return None
  return i,H
 def expand(self,s,L):
  i,H=s;q,r,C,d=self.S[i];b=len(H);assert L%(2*self.p)==r and L>=2*b+2*self.p
  return H+tuple(q[k%self.p] for k in range(b,L-b))+H[::-1]
 def safe(self,s):
  i,H=s;q,r,C,d=self.S[i];p=self.p;b=len(H);L=2*(self.W+2)+4*p;L+=(r-L)%(2*p)
  row=self.expand(s,L);digits,g=norm(row);digits+= (g,) if g else ()
  return digits!=digits[::-1]
 def check(self,s,t,g):
  i,H=s;q,r,C,d=self.S[i];p=self.p;L=2*(self.W+2)+4*p;L+=(r-L)%(2*p)
  for L in (L,L+2*p):
   row=self.expand(s,L);digits,G=norm(row);assert G==g;digits+=(g,) if g else ()
   assert digits!=digits[::-1]
   out=tuple(a+b for a,b in zip(digits,digits[::-1]));assert out==self.expand(t,L+g)
   n=int(''.join(map(str,digits[::-1])));dd,gg=norm(out);dd+=(gg,) if gg else ()
   assert n+int(''.join(map(str,digits)))==int(''.join(map(str,dd[::-1])))
  self.stats['independent_checks']+=2
 def preimages(self,t):
  j,H=t;Q,R,CC,dd=self.S[j];a=len(H);p=self.p;found=set()
  for g in (0,1):
   # search one extra periodic column past maximum guard cut
   def visit(k,l,h,z,A):
    self.stats['prefix_nodes']+=1
    if k>=a and k>0:
     for i in self.pred.get((j,g,k%p,l,h,z),()):
      s=self.canonical(i,A)
      if s is None or len(s[1])>self.W or s in found:continue
      if not self.safe(s):continue
      self.check(s,t,g);found.add(s)
    if k==self.W+1:return
    y=H[k] if k<a else Q[k%p]
    for q,u,v,w in opts(g,l,h,z,y):
     if k==0 and q==0:continue
     visit(k+1,u,v,w,A+(q,))
   visit(0,0,g,1 if g else -1,())
  self.stats['predecessor_edges']+=len(found)
  return found
 def search(self,anchor_width,limit):
  roots=[]
  for i in range(len(self.S)):
   for b in range(anchor_width+1):
    for H in product(range(19),repeat=b):
     s=(i,H)
     if self.canonical(i,H)==s and self.safe(s):roots.append(s)
  print('ROOTS',len(self.S),len(roots),flush=True)
  # all reached vertices have a path to some root; detect any actual cycle in reverse closure
  parent={s:None for s in roots};queue=deque(roots);forward={};count=0;start=time.monotonic()
  while queue:
   t=queue.popleft();count+=1
   for s in self.preimages(t):
    if s in forward:assert forward[s]==t,(s,forward[s],t)
    forward[s]=t
    if s not in parent:parent[s]=t;queue.append(s)
   if count%10000==0:print('PROGRESS',count,len(parent),len(queue),dict(self.stats),round(time.monotonic()-start,2),flush=True)
   if count>=limit:break
  visited=set();cycles=[]
  for s in forward:
   seq=[];loc={}
   while s in forward and s not in visited:
    if s in loc:
     cycle=seq[loc[s]:];cycles.append(cycle);break
    loc[s]=len(seq);seq.append(s);s=forward[s]
   visited.update(seq)
  print(json.dumps(dict(p=self.p,W=self.W,anchor_width=anchor_width,roots=len(roots),visited=count,discovered=len(parent),remaining=len(queue),cycles=cycles,stats=dict(self.stats),max_cap=max(map(lambda s:len(s[1]),parent))),default=list),flush=True)

if __name__=='__main__':Graph(int(sys.argv[1]),int(sys.argv[2])).search(int(sys.argv[3]),int(sys.argv[4]))
