from itertools import product
W=(0,9,9,2,10,8,3,9,6,3,7,5,2,5,7,3,6,9,3,8,10,2,9,9)
A=(0,9,9); B=(5,5,2); cut=13
cap=((9,2,10,8,1),(18,5,0,17,2),(18,14,5,8,10),(18,9,11,17,0)); center=(None,None,2,5)
def ring(q,t):
 p=len(q); i=next(i for i,x in enumerate(q) if x!=9); l=[0]*p;v=[0]*p;L=[0]*p;H=[0]*p;c=q[i]//10
 for k in range(1,p+1):
  j=(i+k)%p;L[j]=c;c,l[j]=divmod(q[j]+c,10)
 c=q[i]//10
 for k in range(1,p+1):
  j=(i-k)%p;c,v[j]=divmod(q[j]+c,10);H[j]=c
 z=tuple(l[j]+v[j] if t%2==0 else l[j]+v[(j-1)%p] if t==1 else l[(j+1)%p]+v[j] for j in range(p))
 trace=tuple((L[j],H[j],l[j] if t==3 else 0,v[(j-1)%p] if t==1 else 0) for j in range(p))
 return z,trace
def phases(q):
 rows=[];tr=[];z=q
 for t in range(4):
  rows.append(z);z,b=ring(z,t);tr.append(b)
 assert z==q
 return rows,tr
wa,wt=phases(W);aa,at=phases(A);ba,bt=phases(B)
assert all(wt[t][0]==at[t][0] and wt[t][cut]==bt[t][0] for t in range(4))
print('exact shared four-phase cuts: 099 at 0, 552 at 13')
def nfrom(q):
 h=[min(x,9) for x in q];l=[x-y for x,y in zip(q,h)];return int(''.join(map(str,h+l[::-1])))
def fold(n):
 d=list(map(int,str(n)));return tuple(d[j]+d[-1-j] for j in range(len(d)//2)),d[len(d)//2] if len(d)%2 else None
cases=0
for k,m,r in product(range(5),range(1,6),range(4)):
 def stock(t):return (wa[t][:cut]+ba[t]*r+wa[t][cut:])*k+aa[t]*m
 n=nfrom((7,9,9)+stock(0)+(0,9)+cap[0]);width=len(str(n))
 for t in range(4):
  q,c=fold(n);s=stock(t);assert q[3:3+len(s)]==s and q[-5:]==cap[t] and c==center[t];assert str(n)!=str(n)[::-1]
  old=len(str(n));n+=int(str(n)[::-1]);assert len(str(n))-old==t%2
 q,c=fold(n);s=stock(0);assert q[4:4+len(s)]==s and q[-5:]==cap[0] and c is None and len(str(n))==width+2;assert str(n)!=str(n)[::-1];cases+=1
print('physical mixed stock families',cases,'ordinary clocks',4*cases)
