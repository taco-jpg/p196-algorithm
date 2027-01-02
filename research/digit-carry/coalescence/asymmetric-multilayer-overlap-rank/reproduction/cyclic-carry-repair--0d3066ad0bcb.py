"""Exact cyclic-carry repair; parametric paper result, no Lean acceptance."""
from math import gcd

def evalmod(a,x,M):
 r=0
 for v in reversed(a):r=(r*x+v)%M
 return r

def symmetric_lift(R,target):
 U=(10**R-1)//9;x=pow(10,-1,U);d=gcd(99,U)
 e=target%d; y=((target-e)//d)*pow(99//d,-1,U//d)%(U//d)
 a=[0]*R;a[0]=e
 def addS(k,c):
  a[k%R]+=c;a[-k%R]+=c
 for j in range(R):
  y,v=divmod(y,10)
  if j<=(R-3)//2:addS(j+1,10*v);addS(j,-v)
  else:
   k=R-j-1;addS(k,10*v);addS(k+1,-v)
 assert y==0 and a==[a[-j%R] for j in range(R)]
 shift=max(0,-min(a));a=[v+shift for v in a]
 assert evalmod(a,x,U)==target%U
 return a

def family_hist(R):
 L=(R+1)//2;U=(10**R-1)//9;x=pow(10,-1,U)
 E=[0]*R;D=[0]*R
 for j in [0,0,1,1,L-1,L+1]:E[j]+=1
 for j in [L-1,L+1]:D[j]+=1
 S=[2-D[(j+1)%R] for j in range(R)]
 An=[-sum((-1)**i*E[(j-i)%R] for i in range(R))//2 for j in range(R)]
 assert all(An[j]+An[(j-1)%R]==-E[j] for j in range(R))
 Z=(1+5*x+x*x+(1+2*x+2*x*x)*evalmod(An,x,U)-(x+x*x)*evalmod(S,x,U))%U
 P=symmetric_lift(R,Z*pow(2*x,-1,U)%U)
 T=[2*P[(j+1)%R] for j in range(R)]
 V=[S[(j-1)%R]+T[(j-1)%R]+T[(j-2)%R] for j in range(R)]
 C=max(S[j]+T[j]+V[j]-An[j] for j in range(R))+1
 H=[C+An[j]-S[j]-T[j]-V[j] for j in range(R)]
 if H[0]%2:C+=1;H=[v+1 for v in H]
 for l,A in [(1,S),(2,T),(R-1,V),(R,H)]:
  assert min(A)>=0
  assert all(A[j]==A[(-l-j)%R] for j in range(R))
  assert all(A[j]%2==0 for j in range(R) if j==(-l-j)%R)
 deficit=[0]*R;holes=[0]*R;gain=[0]*R;b5=[1+int(j==0)+5*int(j==1)+int(j==2) for j in range(R)]
 for l,A in [(1,S),(2,T),(R-1,V),(R,H)]:
  for j,n in enumerate(A):
   for i in range(l):deficit[(j+i)%R]+=n
   for i in range(l+2):holes[(j+i)%R]+=n
   for i in ([0,1,2] if l==1 else [0,l+1]):gain[(j+i)%R]+=n
   for i in ([1,2,3] if l==1 else [1,2,3,4] if l==2 else [1,2,l,l+1,l+2]):b5[(j+i)%R]+=n
 assert len(set(deficit))==1
 assert len({E[j]+holes[j] for j in range(R)})==1
 assert len({E[j]+D[j]+gain[j] for j in range(R)})==1
 assert evalmod(b5,x,U)==0
 return [(1,S),(2,T),(R-1,V),(R,H)],deficit[0],b5

def rem(ds,M):return evalmod(ds,10,M)
def step(ds):
 q=[x+y for x,y in zip(ds,reversed(ds))];c=0;y=[];B=[]
 for v in q:c,z=divmod(v+c,10);y.append(z);B.append(c)
 if c:y.append(c)
 return q,B,y

def test(R,h=0):
 assert R>=9 and R%2==1
 L=(R+1)//2;hist,K,B5=family_hist(R);A=sum(sum(a) for _,a in hist)
 t=next(t for t in range(4*A+21,4*A+39) if t%2 and (8*t-6-K)%9==0)+18*h
 W=t*R;p=t//2*R;a=3*R
 d=[8]*W;d[p:p+R]=[4]*R;d[a:a+L]=[6]*(L-1)+[7];d[W-a-L:W-a]=[7]+[6]*(L-1)
 cursor=5*R
 for l,counts in hist:
  for j in range(R):
   j2=(-l-j)%R
   if j>j2:continue
   num=counts[j]//2 if j==j2 else counts[j]
   for _ in range(num):
    b=cursor+(j-cursor)%R;assert b+l+6<p
    assert d[b:b+l]==[8]*l
    d[b:b+l]=[7]*l;d[W-b-l:W-b]=[7]*l
    cursor=b+l+6
 assert d==d[::-1]
 q=d[:];q[0]=q[-1]=17
 x=[v//2 for v in q]
 for i in range(W//2):x[W-1-i]=q[i]-x[i]
 M=10**R-1
 assert rem(x,9)==0
 if rem(x,M)==0:x[1]+=1;x[-2]-=1
 assert rem(x,9)==0 and rem(x,M)!=0 and x[0]!=x[-1]
 x2=x[:];x2[2]+=4;x2[-3]+=5
 assert rem(x2,9)==0 and x2!=x
 _,_,y=step(x2);assert y!=y[::-1];_,_,target=step(y)
 for j in range(8):
  assert len(x)==W+(j+1)//2 and x[-1]>0 and x!=x[::-1]
  if j==2:assert x==target
  if 2<=j<=7:assert rem(x,M)==0,(R,j,rem(x,M))
  if j==7:break
  q,B,y=step(x);assert B[-1]==int(j%2==0) and q[0]==(17 if j%2==0 else 8)
  counts=[0]*R
  for i,b in enumerate(B):counts[i%R]+=b
  if 1<=j<=4:assert len(set(counts))==1
  if j==5:assert counts==B5,(R,counts,B5)
  x=y
 print('PASS',R,h,'width',W,'islands',A,'nonuniform B5 range',min(B5),max(B5),flush=True)
if __name__=='__main__':
 for R in range(9,24,2):
  for h in (0,1):test(R,h)
