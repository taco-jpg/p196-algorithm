from random import Random
from itertools import product

def step(q,c):
 l=0;A=[]
 for x in q:l,a=divmod(x+l,10);A.append(a)
 if c is None:h=l;C=None
 else:h,C=divmod(c+l,10)
 B=[]
 for x in reversed(q):h,b=divmod(x+h,10);B.append(b)
 B.reverse()
 if not h:return [a+b for a,b in zip(A,B)],None if C is None else 2*C,0
 t=[a+b for a,b in zip(A,[1]+B[:-1])]
 return (t,2*B[-1],1) if C is None else (t+[C+B[-1]],None,1)
def fold(n):
 s=list(map(int,str(n)));m=len(s)//2;return [s[i]+s[-1-i] for i in range(m)],2*s[m] if len(s)%2 else None
def realize(q,c):
 hi=[min(9,x) for x in q];lo=[x-h for x,h in zip(q,hi)];return int(''.join(map(str,hi+[c//2]+lo[::-1])))
def anti(w):return all(a+b==18 for a,b in zip(w,w[::-1]))
def audit(L,R,W,m):
 j=len(L);assert j==len(R);q=[8,13]+L+[2]+W+[16]+R;c=6 if m==1 else 16;n=realize(q,c);rows=[n];assert fold(n)==(q,c) and str(n)!=str(n)[::-1]
 q,c,g=step(q,c);n+=int(str(n)[::-1]);rows.append(n);assert fold(n)==(q,c) and str(n)!=str(n)[::-1] and (g,c,q[:2])==(0,12,[17,6]);assert q[2:2+j]==q[-j:]==[9]*j and anti(q[2:]);
 q,c,g=step(q,c);n+=int(str(n)[::-1]);rows.append(n);assert fold(n)==(q,c) and str(n)!=str(n)[::-1] and (g,c,q[:2])==(1,None,[8,14]);assert anti(q[2:]) and q[2:2+j]==[15]+[18]*(j-1) and q[-j:]==[0]*(j-1)+[3];return rows
# Complete local emission classification and gapped word/port regression.
for q,a,b in product(range(19),range(2),range(2)):
 assert (((q+a)%10+(q+b)%10)==9)==(q in (4,9,14) and a+b==1)
for j in range(1,9):
 for w in product((4,9,14),repeat=j):
  s=[x//10 for x in w if x!=9]
  for l,h in product(range(2),repeat=2):
   a=l;A=[]
   for x in w:a,d=divmod(x+a,10);A.append(d)
   b=h;B=[]
   for x in w[::-1]:b,d=divmod(x+b,10);B.append(d)
   actual=all(x+y==9 for x,y in zip(A,B[::-1]))
   extended=[l]+s+[h]
   expect=all(extended[i]+extended[i+2]==1 for i in range(len(s))) if s else l+h==1
   i=0
   for x in w:
    if x==9:expect=expect and extended[i]+extended[i+1]==1
    else:i+=1
   assert actual==expect,(w,l,h,actual,expect)

def gap(s,j,r,l,h):
 ext=[l]+[x//10 for x in s]+[h];slots=[i for i in range(len(s)+1) if ext[i]+ext[i+1]==1];g=[0]*(len(s)+1)
 assert slots or j==len(s)
 for _ in range(j-len(s)):g[r.choice(slots)]+=1
 w=[]
 for i,x in enumerate(s):w += [9]*g[i]+[x]
 return w+[9]*g[-1]
if __name__=='__main__':
 r=Random(196);count=0
 for _ in range(20000):
  k=r.randrange(0,12);m=r.randrange(1,3);z=r.randrange(0,12);j=max(4*k,4*z+m)+r.randrange(0,15)
  L=gap([4,4,14,14]*k,j,r,1,0);R=gap([4,4,14,14]*z+[4]*m,j,r,1,m-1)
  h=[r.randrange(19) for _ in range(r.randrange(0,31))];W=h+[9]*r.randrange(2)+[18-x for x in h[::-1]]
  audit(L,R,W,m);count+=1
 print('PASS',count,'families',2*count,'literal steps',3*count,'safe rows')
 L=[9,4,4,9,14,14,9];R=[9,4,4,9,14,14,4];print('example',audit(L,R,[9],1))
# Exact forward erosion check for a representative subset, using genuine clocks.
r=Random(201); checks=0
for _ in range(1000):
 j=r.randrange(4,81);m=r.randrange(1,3);L=gap([],j,r,1,0);R=gap([4]*m,j,r,1,m-1);rows=audit(L,R,[],m)
 q,c=fold(rows[-1]);a=len(q)-j;b=len(q)-2;F=0;t=0
 while a+t<=b-F:
  assert all(x==0 for x in q[a+t:b-F+1]);assert len(q)-1-(b-F)<=1+t
  q,c,g=step(q,c);F+=1-g;t+=1;checks+=1
print('erosion checks',checks)
