import sys
if hasattr(sys,"set_int_max_str_digits"): sys.set_int_max_str_digits(0)
def value(x):return int(''.join(map(str,x[::-1])))
def comp(m,k,h=0,extended=True):
 R=m*k;L=(R+1)//2; assert R>=9 and R%2==1 and k>=3
 E=[0]*R
 for j in (0,0,1,1,L-1,L+1):E[j]+=1
 H=[0]*R;A=0
 if extended:
  C=8
  def hist(C):return [sum((-1)**i*(C-E[(j-i)%R]) for i in range(R))//2 for j in range(R)]
  H=hist(C)
  if H[0]%2:C+=2;H=hist(C)
  assert all(x>=0 for x in H) and H[0]%2==0
  assert all(H[j]+H[(j-1)%R]==C-E[j] and H[j]==H[-j%R] for j in range(R))
  A=sum(H)
 t=next(t for t in range(4*A+21,4*A+39) if t%2 and (8*t-6-A)%9==0)+18*h
 assert (8*t-6-A)%18==0
 W=t*R;p=(t//2)*R;a=3*R
 d=[8]*W;d[p:p+R]=[4]*R;d[a:a+L]=[6]*(L-1)+[7];d[W-a-L:W-a]=[7]+[6]*(L-1)
 runs=[];cursor=5*R
 for j,num in [(0,H[0]//2),*[(j,H[j]) for j in range(1,L)]]:
  for _ in range(num):
   b=cursor+((j-cursor)%R);assert b+R+3<p
   assert all(x==8 for x in d[b:b+R]);d[b:b+R]=[7]*R;d[W-b-R:W-b]=[7]*R
   runs.extend([b,W-b-R]);cursor=b+R+4
 assert d==d[::-1] and len(runs)==A
 x=[v//2 for v in d]
 for i in range(W//2):x[W-1-i]=d[i]-x[i]
 for i in range(m):x[i]+=4;x[W-1-i]+=5
 n=value(x);M=10**R-1
 assert n%(10**m-1)==0 and n%M!=0
 x2=x[:]
 for i in range(m+1,2*m+1):
  assert d[i]==8 and x2[i]==x2[W-1-i]==4
  x2[i]+=4;x2[W-1-i]+=5
 n2=value(x2);assert n2!=n and n2%(10**m-1)==0 and n2!=int(str(n2)[::-1])
 f2=n2+int(str(n2)[::-1]);assert f2!=int(str(f2)[::-1])
 target=f2+int(str(f2)[::-1])
 q=[x+y for x,y in zip(x,x[::-1])]
 for j in range(6):
  s=str(n);assert n!=int(s[::-1]);assert q==[int(a)+int(b) for a,b in zip(s[::-1],s)]
  assert len(s)==W+(j+1)//2
  if j==0:assert q[0]==17
  if j==2:assert n==target
  if 2<=j<=4+extended: assert n%M==0,(m,k,h,j,n%M)
  if not extended and j==5: assert n%M==8*10**(R-1)+9999*10**(L-2)+217
  c=0;y=[];B=[]
  for v in q:c,z=divmod(v+c,10);y.append(z);B.append(c)
  assert c==int(j%2==0)
  if j in (1,2,3,4):
   counts=[0]*R
   for i,b in enumerate(B):counts[i%R]+=b
   if j in (1,2):assert counts==[t-1]*R
   if j==3:
    if extended:assert len(set(counts))==1,(R,counts)
    else:assert counts==[t-e for e in E]
   if j==4:
    assert 9 not in q and B==B[::-1]
    if extended: assert counts==[1+C+int(i in (L-1,L+1)) for i in range(R)]
    else: assert counts==[1+2*int(i in (0,1,L-1,L+1)) for i in range(R)]
  if c:y.append(c)
  n+=int(s[::-1]);assert n==value(y)
  q=[x+y for x,y in zip(y,y[::-1])]
 assert n!=int(str(n)[::-1]) and len(str(n))==W+3
 if extended:assert n%M==M-9999*10**(L-1)
 return W, n%M
if __name__=='__main__':
 ct=0
 for m,k in [(1,9),(1,11),(1,15),(3,3),(3,5),(3,7),(5,3),(5,5),(7,3),(9,3),(11,3)]:
  for h in range(3):
   for ext in (False,True):
    print(m,k,h,ext,comp(m,k,h,ext));ct+=1
 print('PASS',ct,'parameter cases')
