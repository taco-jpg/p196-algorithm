# Exact affine-run quotient relay and a uniform exterior compensation failure window.
# Python 3. No third-party packages. Every affine run argument is uniform for r>=100.
BASE=100
Z=(0,0); ONE=(0,1)
add=lambda x,y:(x[0]+y[0],x[1]+y[1])
sub=lambda x,y:(x[0]-y[0],x[1]-y[1])
val=lambda x,r=BASE:x[0]*r+x[1]
def le(x,y):
 z=sub(y,x)
 if z[0]>=0 and val(z)>=0:return True
 if z[0]<=0 and val(z)<=0:return False
 raise ValueError(('crossing',x,y))
def append(w,d,n):
 if n==Z:return
 assert n[0]>=0 and val(n)>0,(n,w,d)
 if w and w[-1][0]==d:w[-1]=(d,add(w[-1][1],n))
 else:w.append((d,n))
def word(s):
 w=[]
 for d in s:append(w,int(d),ONE)
 return w
def cat(*words):
 w=[]
 for x in words:
  for d,n in x:append(w,d,n)
 return w
def size(w):
 n=Z
 for d,k in w:n=add(n,k)
 return n
def drop(w):
 w=w.copy();d,n=w.pop(0);n=sub(n,ONE)
 if n!=Z:
  assert val(n)>0;w.insert(0,(d,n))
 return w
def trim(w):
 w=w.copy()
 while w and w[-1][0]==0:w.pop()
 return w
def combine(w,v,fn):
 assert size(w)==size(v),(size(w),size(v))
 w=w.copy()[::-1];v=v.copy()[::-1];out=[]
 while w:
  a,n=w.pop();b,m=v.pop();l=n if le(n,m) else m
  append(out,fn(a,b),l)
  if n!=l:w.append((a,sub(n,l)))
  if m!=l:v.append((b,sub(m,l)))
 assert not v;return out
def scan(w):
 c=0;ds=[];cs=[(0,ONE)]
 for x,n in w:
  while n!=Z:
   nc,d=divmod(x+c,10)
   if nc==c:
    append(ds,d,n);append(cs,nc,n);break
   append(ds,d,ONE);append(cs,nc,ONE);n=sub(n,ONE);c=nc
 return ds,cs,c
def product(a):
 raw=combine(cat(a,word('0')),cat(word('0'),a),lambda a,b:a+b)
 d,c,last=scan(raw)
 assert last in (0,1)
 if last:d=cat(d,word('1'))
 return trim(d),c
def step(a):
 N,c=product(a);M=sub(size(N),ONE)
 pad=sub(M,size(a));assert pad in (Z,ONE)
 a=cat(a,[(0,pad)] if pad!=Z else [])
 raw=combine(cat(a,word('0')),cat(word('0'),a),lambda x,y:x+y)
 ds,c,last=scan(raw);assert last==0
 k=drop(drop(c[::-1])[::-1])[::-1]
 q=combine(a,a[::-1],lambda x,y:x+y)
 s=combine(q,k,lambda x,y:x-9*y)
 d,b,last=scan(s);assert last in (0,1)
 T=combine(b,b[::-1],lambda x,y:x+y)
 charge=Z
 for x,n in c:
  assert x in (0,1)
  if x:charge=add(charge,n)
 if last:d=cat(d,word('1'))
 a2=trim(d);N2,_=product(a2)
 raw=combine(N,N[::-1],lambda x,y:x+y);nd,nc,nlast=scan(raw)
 if nlast:nd=cat(nd,word('1'))
 assert trim(nd)==N2
 pal=all(x==0 for x,n in combine(N2,N2[::-1],lambda x,y:int(x!=y)))
 return a2,min(x for x,n in T),charge,size(N),size(N2),pal,N2
def expand(w,r):
 return ''.join(str(d)*val(n,r) for d,n in w)[::-1]
def literal(N):
 L=len(str(N));M=L-1;K=N//11
 a=list(map(int,str(K).zfill(M)[::-1]));c=[0]
 for i in range(M+1):
  c.append(((a[i] if i<M else 0)+(a[i-1] if i else 0)+c[-1])//10)
 b=[0]
 for i in range(M):b.append((a[i]+a[M-1-i]-9*c[M-i]+b[-1])//10)
 return N+int(str(N)[::-1]),min(b[i]+b[M-i] for i in range(M+1)),sum(c)
def relay():
 a=cat(word('7512'),[(0,(1,0)),(2,(1,0))],word('4463'))[::-1]
 rows=[]
 for t in range(44):
  a,T,C,L,L2,pal,N2=step(a)
  assert not pal and C[0]>=0 and val(C)>0
  if 3<=t<=41:
   assert T==(0 if t%2 else -1)
   assert sub(L2,L)==(0,0 if t%2 else 1)
   if not t%2:
    assert N2[0][0]!=N2[-1][0]
  if t==42:assert T==-1 and L2==L
  if t==43:assert T==-1
  rows.append((a,T,C,L,L2,pal,N2))
  print(t,T,C,L,L2,len(a),flush=True)
 count=0
 for r in range(100,201):
  N=11*int('7512'+'0'*r+'2'*r+'4463')
  for a,T,C,L,L2,pal,N2 in rows:
   out,tt,cc=literal(N)
   assert out==int(expand(N2,r)) and T==tt and val(C,r)==cc
   assert len(str(N))==val(L,r) and len(str(out))==val(L2,r)
   assert pal==(str(out)==str(out)[::-1])
   N=out;count+=1
 print('literal full audit',count)

def rev(n,k):return int(str(n).zfill(k)[::-1])
def build(states,k):
 D=10**k;inv=pow(11,-1,D);small=D//10
 adj={v:[] for v in states}
 for p,q in states:
  s=p+rev(q,k);qq=(q+rev(p,k))%D;low=qq*inv%D
  for e in (0,1):
   f=s+e;w=(f//10 if f>=D else f,qq)
   if w not in states:continue
   hi=f//11;b=hi//small;x=low;S=0
   for j in range(1,k):
    S+=x%10-hi//10**(k-1-j)%10;x//=10
    if (b-S)%9 not in (0,1,2):break
   else:adj[p,q].append(w)
 return adj
def directional_trim(adj):
 live=set(adj);incoming={v:[] for v in live}
 for v,ws in adj.items():
  for w in ws:incoming[w].append(v)
 rounds=[]
 for forward in [True,False]:
  degree={v:sum(w in live for w in (incoming[v] if forward else adj[v])) for v in live}
  layer={v for v in live if degree[v]==0};num=0
  while layer:
   num+=1;live-=layer;nxt=set()
   for v in layer:
    for w in (adj[v] if forward else incoming[v]):
     if w in live:
      degree[w]-=1
      if not degree[w]:nxt.add(w)
   layer=nxt
  rounds.append(num)
 return live,rounds
def window():
 states={(p,q) for p in range(1,10) for q in range(10)};total=0
 expect=[(90,26,[1,0]),(2600,201,[5,6]),(20100,713,[11,20]),(71300,1023,[22,25]),(102300,319,[58,76]),(31900,0,[36,0])]
 for k in range(1,7):
  adj=build(states,k);core,rounds=directional_trim(adj)
  print(k,len(states),sum(map(len,adj.values())),len(core),rounds)
  assert (len(states),len(core),rounds)==expect[k-1]
  if not core:
   assert total+sum(rounds)==260
   print('every 260-clock window contains a violation')
   return
  total+=sum(rounds);D=10**k
  states={(10*p+a,q+b*D) for p,q in core for a in range(10) for b in range(10)}
 raise AssertionError('no empty depth')
if __name__=='__main__':
 relay();window()
