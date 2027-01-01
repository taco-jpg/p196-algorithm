"""Pure integer validator for the proposed joint head/body renewal certificate.
Input JSON: {"axis": int, "head": [[q,...],...], "body": [[q,...],...]}
All rows chronological, source row zero before F. No solver trusted for acceptance.
"""
import sys,json

def normal(q,c):
 d=[]
 for x in q:c,z=divmod(x+c,10);d.append(z)
 return c,d

def cyclic(q):
 assert q and all(0<=x<=18 for x in q) and any(x!=9 for x in q)
 l=[c for c in (0,1) if normal(q,c)[0]==c];h=[c for c in (0,1) if normal(q[::-1],c)[0]==c]
 assert len(l)==len(h)==1
 u=normal(q,l[0])[1];v=normal(q[::-1],h[0])[1][::-1]
 return l[0],h[0],u,v

def check(cert):
 H=cert['head'];B=cert['body'];axis=cert['axis'];T=len(H);W=len(H[0]);P=len(B[0]);assert W>0 and P>0 and T==len(B) and T%4==0 and (T//2)%(2*P)==0 and 0<=axis<2*P
 for t in range(T):
  a,b=H[t],B[t];g=t%2;n=(t+1)%T;K=(axis+t//2)%(2*P)
  assert len(a)==W and len(b)==P and 1<=a[0]<=18 and all(0<=x<=18 for x in a)
  assert all(b[j]==b[(K-2*W-j)%P] for j in range(P))
  if K%2==0:assert b[(K//2-W)%P]%2==0
  l,h,u,v=cyclic(b);l1,x=normal(a,0);h1,y=normal(a[::-1],h);y=y[::-1]
  assert l1==l and h1==g
  if g:assert y[-1]==v[-1]
  assert H[n]==[i+j for i,j in zip(x,[1]+y[:-1] if g else y)]
  v2=v[-1:]+v[:-1] if g else v
  assert B[n]==[i+j for i,j in zip(u,v2)]
  assert any(i!=j for i,j in zip(u,v2))
 return W,P,T,axis

def folded(n):
 d=list(map(int,str(n)));N=len(d)
 return [d[i]+d[N-1-i] for i in range(N//2)], (d[N//2] if N%2 else None)
def seed(H,B,axis,reserve):
 P=len(B);W=len(H);N=2*(W+reserve*P+3*P)+1
 N+=(axis-(N-1))%(2*P)
 q=H+[B[j%P] for j in range(N//2-W)]
 a=[min(9,x) for x in q];b=[x-y for x,y in zip(q,a)]
 c=[]
 if N%2:
  z=B[(N//2-W)%P];assert z%2==0;c=[z//2]
 return int(''.join(map(str,a+c+b[::-1])))
def replay(cert,reserve,cycles):
 W,P,T,axis=check(cert);n=seed(cert['head'][0],cert['body'][0],axis,reserve);witness=None
 for t in range(cycles*T+1):
  j=t%T;q,c=folded(n);H,B=cert['head'][j],cert['body'][j]
  assert q[:W]==H and all(x==B[i%P] for i,x in enumerate(q[W:]))
  if c is not None:assert 2*c==B[(len(q)-W)%P]
  if t:assert str(n)!=str(n)[::-1]
  m=n+int(str(n)[::-1]);assert len(str(m))-len(str(n))==j%2
  if t==0:witness=m
  n=m
 return witness
if __name__=='__main__':
 c=json.load(open(sys.argv[1]));print('validated symbolic rows',check(c));print('literal first-successor witness',replay(c,2,3));replay(c,3,3);print('two reserve replays passed')
