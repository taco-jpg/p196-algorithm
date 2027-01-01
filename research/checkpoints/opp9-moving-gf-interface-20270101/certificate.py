from itertools import product
from collections import deque

# Exact arithmetic, not a Lean certificate.
def cyc(q,g):
 l=int(next(x for x in q[::-1] if x!=9)>9);h=int(next(x for x in q if x!=9)>9)
 A=[]; B=[0]*len(q);ls=[];hs=[0]*len(q)
 for x in q:ls.append(l);l,a=divmod(x+l,10);A.append(a)
 for i in range(len(q)-1,-1,-1):h,B[i]=divmod(q[i]+h,10);hs[i]=h
 return tuple(a+B[(i-g)%len(q)] for i,a in enumerate(A)),tuple((ls[i],hs[i],B[(i-1)%len(q)] if g else 0) for i in range(len(q)))

def local_graph():
 phases=[p[i:]+p[:i] for p in [(0,18,18),(18,0,0)] for i in range(3)]
 V={(p,q) for p in phases for q in range(19) if q!=p[0]};E=set();ret=[]
 for p,q in sorted(V):
  b1,P1=cyc(p,1);b2,P2=cyc(b1,0);N=18;w=[q]+[p[i%3] for i in range(1,N)]
  for l,d,L in product(range(2),range(10),range(2)):
   l0=l;L0=L;A=[];B=[0]*N;h=P1[0][1]
   for x in w:l,a=divmod(x+l,10);A.append(a)
   for i in range(N-1,-1,-1):h,B[i]=divmod(w[i]+h,10)
   z=[a+b for a,b in zip(A,[d]+B[:-1])];assert all(z[i]==b1[i%3] for i in range(2,N))
   A=[];B=[0]*N;h=P2[0][1]
   for x in z:L,a=divmod(x+L,10);A.append(a)
   for i in range(N-1,-1,-1):h,B[i]=divmod(z[i]+h,10)
   y=[a+b for a,b in zip(A,B)];k=max([-1]+[i for i in range(N) if y[i]!=b2[i%3]]);assert k<=4
   if k<0:ret.append((p,q,l0,d,L0));continue
   E.add(((p,q),(tuple(b2[(k+j)%3] for j in range(3)),y[k]),k))
 assert (len(V),len(E),len(ret))==(108,218,4)
 def pot(s):return -int(s[0] in [(0,18,18),(18,0,0)])
 Z={s:set() for s in V}
 for s,t,k in E:
  r=2*k-1+pot(s)-pot(t);assert r>=0
  if r==0:Z[s].add(t)
 def reach(s):
  seen={s};Q=[s]
  for v in Q:
   for t in Z[v]-seen:seen.add(t);Q.append(t)
  return seen
 pending=set(V);comps=[]
 while pending:
  s=next(iter(pending));C={t for t in reach(s) if s in reach(t)};pending-=C
  if len(C)>1 or s in Z[s]:comps.append(frozenset(C))
 assert set(comps)=={frozenset([((0,18,18),5),((0,18,18),14),((0,18,0),9)]),frozenset([((18,0,0),4),((18,0,0),13),((18,0,18),9)])}
 for C in comps:
  n=next(s for s in C if s[1]==9)
  assert Z[n]&C==C-{n} and all(Z[s]&C=={n} for s in C-{n})
 print('LOCAL',len(V),len(E),len(ret),'two balanced components')

def stationary():
 cal=(1,0,1,0);root=tuple((0,g,g) for g in cal)
 def edge(S,q):
  def rec(t,x,P):
   if t==4:yield x,P;return
   l,h,d=S[t];g=cal[t];L,a=divmod(x+l,10)
   for H in (0,1):
    hh,b=divmod(x+H,10)
    if hh==h:yield from rec(t+1,a+(d if g else b),P+((L,H,b if g else 0),))
  yield from rec(0,q,())
 seen={root};Q=[root];adj={}
 for s in Q:
  A=set()
  for q in range(1 if s==root else 0,19):
   for z,t in edge(s,q):
    if z!=q:continue
    A.add(t)
    if t not in seen:seen.add(t);Q.append(t)
  adj[s]=A
 def depth(s,active):
  assert s not in active
  return max([0]+[1+depth(t,active|{s}) for t in adj[s]])
 assert len(seen)==17 and depth(root,set())==2
 print('STATIONARY',len(seen),'max prefix 2')

CAP=[[17,3,2,8,0,5,18,18,0,18,18],[8,11,5,10,8,5,14,18,9,9,18],[17,2,12,0,17,11,9,18,0,0,18],[8,10,5,3,8,10,2,9,9,0,9],[17,0,11,6,17,0,5,18,18,0,18],[8,8,2,8,14,8,5,14,18,9,9],[16,16,4,17,8,17,11,9,18,0,0],[7,14,11,12,16,16,10,2,9,9,0],[15,9,4,6,14,14,1,5,18,18,0]]
C=[None,18,18,None,None,18,18,None,None]

def step(q,c):
 l=0;A=[];B=[0]*len(q);ls=[];hs=[0]*len(q)
 for x in q:ls.append(l);l,a=divmod(x+l,10);A.append(a)
 if c is None:h=l;v=None
 else:h,v=divmod(c+l,10)
 for i in range(len(q)-1,-1,-1):h,B[i]=divmod(q[i]+h,10);hs[i]=h
 g=h;z=[a+b for a,b in zip(A,[1]+B[:-1] if g else B)]
 if g:
  if v is None:cc=2*B[-1]
  else:z.append(v+B[-1]);cc=None
 else:cc=None if v is None else 2*v
 return z,cc,g,(ls[11],hs[11],B[10] if g else 0)

def fold(n):
 s=list(map(int,str(n)));m=len(s)//2
 return [s[i]+s[-1-i] for i in range(m)],2*s[m] if len(s)%2 else None

def physical():
 p=[(0,18,18)];ports=[]
 for t in range(8):b,P=cyc(p[-1],1-t%2);p.append(b);ports.append(P)
 def row(k,t):return CAP[t]+[p[t][i%3] for i in range(3*k+7+(t+1)//4-11)]
 for k in range(4,65):
  q=row(k,0);hi=[max(0,x-9) for x in q];lo=[x-h for x,h in zip(q,hi)];n=int(''.join(map(str,hi+lo[::-1])))
  for t in range(9):
   q=row(k,t);assert fold(n)==(q,C[t]) and str(n)!=str(n)[::-1] and any(x%2 for x in q)
   if t<8:
    z,c,g,port=step(q,C[t]);assert (z,c)==(row(k,t+1),C[t+1]) and g==1-t%2 and port==ports[t][0]
    n+=int(str(n)[::-1]);assert fold(n)==(z,c)
 print('PHYSICAL',61,488,549)

if __name__=='__main__':local_graph();stationary();physical()
