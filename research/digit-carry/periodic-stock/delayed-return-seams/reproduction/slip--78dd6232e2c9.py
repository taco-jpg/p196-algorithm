from collections import deque,Counter
from functools import lru_cache
from itertools import product
import sys,json

def fold(n):
 a=list(map(int,str(n)));m=len(a)//2
 return tuple(a[i]+a[-1-i] for i in range(m)),2*a[m] if len(a)%2 else -1

def realize(q,c):
 a=[min(9,v) for v in q];b=[v-u for v,u in zip(q,a)]
 return int(''.join(map(str,a+([] if c<0 else [c//2])+b[::-1])))

def physical(q,c):
 a=q+(() if c<0 else (c,))+q[::-1];d=[];cs=[0]
 for v in a:
  h,z=divmod(v+cs[-1],10);d.append(z);cs.append(h)
 g=cs[-1];L=len(a)
 if g:d.append(g)
 s=tuple((cs[i],cs[L-i],d[L-i] if g else 0) for i in range(len(q)+1))
 m=len(d)//2
 return (tuple(d[i]+d[-1-i] for i in range(m)),2*d[m] if len(d)%2 else -1,g,s)

class Graph:
 def __init__(self,g):
  self.g=g;self.T=len(g);self.D=sum(g)//2;self.full=(1<<(2*self.T))-1;self.init=tuple((0,h,h) for h in g);self.stats=Counter();self.edges=lru_cache(50000)(self._edges)
 def flag(self,t,q):return ((q>9)<<t)|((q not in (0,11))<<(self.T+t))
 def _edges(self,s,first=False):
  out=[]
  def rec(t,q,a,ns,m):
   if t==self.T:out.append((tuple(ns),a,q,m));return
   if q<0 or q>18 or (first and q==0):return
   l,h,d=s[t];ll,v=divmod(q+l,10)
   for b in (0,1):
    hh,w=divmod(q+b,10)
    if hh==h:rec(t+1,v+(d if self.g[t] else w),a,ns+[(ll,b,w if self.g[t] else 0)],m|self.flag(t,q))
  for a in range(int(first),19):rec(0,a,a,[],0)
  self.stats['edges']+=len(out);return tuple(out)
 def close(self,s,fifo,m,forced=None):
  for c0 in ((forced,) if forced is not None else (-1,*range(0,19,2))):
   c=c0;tail=();flags=m
   for t,(l,h,d) in enumerate(s):
    lows=[l]
    for a in tail:flags|=self.flag(t,a);lows.append((a+lows[-1])//10)
    if c>=0:flags|=((c>9)<<t)|((c!=0)<<(self.T+t))
    highs=[lows[-1] if c<0 else (c+lows[-1])//10]
    for a in reversed(tail):highs.append((a+highs[-1])//10)
    highs=highs[::-1]
    if highs[0]!=h:break
    z=[]
    for i,a in enumerate(tail):
     w=(a+highs[i+1])%10;z.append((a+lows[i])%10+(d if self.g[t] else w))
     if self.g[t]:d=w
    if self.g[t]:
     if c>=0:z.append((c+lows[-1])%10+d);c=-1
     else:c=2*d
    elif c>=0:c=2*((c+lows[-1])%10)
    tail=tuple(z)
   else:
    if c==c0 and tail==fifo:
     self.stats['structural ends']+=1
     if flags==self.full:return c0
  return None
 def search(self,cap):
  P={};work=deque()
  def add(k,prev,a):
   if k not in P:P[k]=(prev,a);work.append(k)
  for ns,a,b,m in self.edges(self.init,True):
   if a==b:add((ns,m),None,a)
  while work and len(P)<cap:
   k=work.popleft();s,m=k
   for ns,a,b,u in self.edges(s):
    if a==b:add((ns,m|u),k,a)
  if work:self.stats['capped']=1
  self.stats['prefix']=len(P);reach={s for s,m in P};S={};todo=deque();loops={}
  def getloops(s):
   if s in loops:return loops[s]
   found=set()
   def dfs(at,v,m):
    if len(v)==self.D:
     if at==s:found.add((v,m))
     return
    for ns,a,b,u in self.edges(at):
     if a==b and ns in reach and (len(v)+1<self.D or ns==s):dfs(ns,v+(a,),m|u)
   dfs(s,(),0);loops[s]=found;return found
  for pk in P:
   s,m=pk
   for B,u in getloops(s):
    self.stats['loops']+=1;j=(s,B,m|u)
    if j not in S:S[j]=(None,None,pk,B);todo.append(j)
   if len(S)>=cap:self.stats['capped']=1;break
  self.stats['suffix roots']=len(S)
  while todo and len(S)<cap:
   j=todo.popleft();s,fifo,m=j;prev,a,pk,B=S[j];c=self.close(s,fifo,m)
   if c is not None:
    C=[];cursor=j
    while S[cursor][0] is not None:
     p,a,_,_=S[cursor];C.append(a);cursor=p
    A=[];cursor=pk
    while cursor is not None:cursor,a=P[cursor];A.append(a)
    self.stats['suffix']=len(S);return tuple(A[::-1]),B,tuple(C[::-1]),c
   for ns,a,b,u in self.edges(s):
    if b!=fifo[0]:continue
    jj=(ns,fifo[1:]+(a,),m|u)
    if jj not in S:S[jj]=(j,a,pk,B);todo.append(jj)
  if todo:self.stats['capped']=1
  self.stats['suffix']=len(S);return None

def verify(A,B,C,c,g):
 q=A+B+C;cc=c;left=len(A);right=left+len(B);n=realize(q,c)
 for h in g:
  z,cz,gg,s=physical(q,cc);assert gg==h and s[left]==s[right]
  n+=int(str(n)[::-1]);assert fold(n)==(z,cz) and str(n)!=str(n)[::-1]
  q,cc=z,cz
 assert (q,cc)==(A+B+B+C,c);return n

def test(N):
 from random import Random
 r=Random(19620270101);count=columns=ends=0
 for _ in range(N):
  q=(r.randrange(1,19),)+tuple(r.randrange(19) for _ in range(r.randrange(1,25)));c=r.choice((-1,*range(0,19,2)));n=realize(q,c);T=r.randrange(2,9)
  rows=[(q,c)];states=[];gs=[];safe=True
  for t in range(T):
   z,cc,g,s=physical(*rows[-1]);states.append(s);gs.append(g);rows.append((z,cc));n+=int(str(n)[::-1]);assert fold(n)==(z,cc);safe &= str(n)!=str(n)[::-1]
  if not sum(gs) or sum(gs)%2:continue
  graph=Graph(tuple(gs));mask=0;m=len(q)
  for i in range(m):
   s=tuple(a[i] for a in states);ns=tuple(a[i+1] for a in states);v=tuple(row[0][i] for row in rows);u=0
   for t,a in enumerate(v[:-1]):u|=graph.flag(t,a)
   assert (ns,v[0],v[-1],u) in graph.edges(s,i==0);mask|=u;columns+=1
  if rows[-1][1]==c:
   ff=rows[-1][0][m:];found=graph.close(tuple(a[m] for a in states),ff,mask,forced=c)
   assert (found is not None)==safe;ends+=1
  count+=1;graph.edges.cache_clear()
 print('integer trajectories',N,'even growth stacks',count,'columns',columns,'return-center endpoints',ends,flush=True)

if __name__=='__main__':
 if sys.argv[1]=='test':test(int(sys.argv[2]));sys.exit()
 lo,hi,cap=map(int,sys.argv[1:4]);total=Counter();count=0;only=int(sys.argv[4]) if len(sys.argv)>4 else None
 for T in range(lo,hi+1):
  for g in product((0,1),repeat=T):
   if not sum(g) or sum(g)%2:continue
   if only is not None and sum(x<<i for i,x in enumerate(g))!=only:continue
   graph=Graph(g);result=graph.search(cap);total.update(graph.stats);count+=1
   if result:
    A,B,C,c=result;verify(A,B,C,c,g);packet=dict(g=g,A=A,B=B,C=C,c=c);print('CERTIFICATE',packet,flush=True);open('witness.json','w').write(json.dumps(packet));sys.exit()
   if graph.stats['loops'] or graph.stats['capped']:print('calendar',''.join(map(str,g)),dict(graph.stats),flush=True)
   graph.edges.cache_clear()
  print('TOTAL through',T,'calendars',count,dict(total),flush=True)
