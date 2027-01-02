# Exact conditional head port audit and literal finite physical witness.
P=(5,2,3,3,3,16,9,7,18,6,0,1,5,8,13,9,18,12,12,8,12,8,17,9,6,18,9,2,5,3,2,13,10,5,15,8,4,0,1,4,8,3,3,7,12,13,9,6,10,6,6,4,9)
A=tuple(map(int,'010010101101'));W=(0,1,0,0)
def prefix_step(q,a,g):
 l=0;X=[]
 for x in q:l,d=divmod(x+l,10);X.append(d)
 h=1-a;Y=[]
 for x in q[::-1]:h,d=divmod(x+h,10);Y.append(d)
 Y.reverse()
 assert l==a and h==g and (not g or Y[-1]==9*a)
 return tuple(x+y for x,y in zip(X,([1]+Y[:-1]) if g else Y))
def fold(n):
 d=list(map(int,str(n)));m=len(d)//2;return tuple(d[i]+d[-1-i] for i in range(m)),2*d[m] if len(d)%2 else None
def seed(q,c):
 hi=[max(0,x-9) for x in q];lo=[x-y for x,y in zip(q,hi)];hi[0]=1;lo[0]=q[0]-1
 return int(''.join(map(str,hi+([] if c is None else [c//2])+lo[::-1])))
def suffix_step(q,c,a,g):
 q=(9,9)+q;l=a;X=[]
 for x in q:l,d=divmod(x+l,10);X.append(d)
 if c is None:h=l;C=None
 else:h,C=divmod(c+l,10)
 Y=[]
 for x in q[::-1]:h,d=divmod(x+h,10);Y.append(d)
 Y.reverse()
 if h!=1-a:return None
 if g:
  z=[x+y for x,y in zip(X,[9*a]+Y[:-1])]
  if c is None:Cnew=2*Y[-1]
  else:z.append(C+Y[-1]);Cnew=None
 else:z=[x+y for x,y in zip(X,Y)];Cnew=None if C is None else 2*C
 assert z[0]==9
 i=0
 while i<len(z) and z[i]==9:i+=1
 return tuple(z[i:]),Cnew,i-2
def audit(m):
 heads=[P]
 for t in range(12):heads.append(prefix_step(heads[-1],A[t],W[t%4]))
 assert heads[-1]==P
 q,c=(13,0),6
 for t in (10,11):q,c,_=suffix_step(q,c,A[t],W[t%4])
 startq,startc=q,c
 n=seed(P+(9,)*m+q,c);initial=n
 for t in range(17):
  p,cc=fold(n)
  assert cc==c and p[:len(P)]==heads[t%12]
  assert p[len(P):]==(9,)*m+q
  assert m>=2 and str(n)!=str(n)[::-1]
  res=suffix_step(q,c,A[t%12],W[t%4]);assert res is not None
  q,c,dx=res;m+=dx
  v=n+int(str(n)[::-1]);assert len(str(v))-len(str(n))==W[t%4];n=v
 assert suffix_step(q,c,A[17%12],W[17%4]) is None
 assert str(n)!=str(n)[::-1]
 return initial,startq,startc,q,c,m
if __name__=='__main__':
 for m in range(8,33):audit(m)
 print('25 seeds, 425 physical transitions, 450 nonpalindromic rows')
 print('m=8',audit(8))
