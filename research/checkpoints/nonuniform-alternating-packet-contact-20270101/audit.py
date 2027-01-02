from itertools import combinations
from random import Random

def rev(n): return int(str(n)[::-1])
def step(n):return n+rev(n)
def fold(n):
 s=str(n);return [int(x)+int(y) for x,y in zip(s[:len(s)//2],s[::-1])],int(s[len(s)//2]) if len(s)%2 else None

def realize(q,rng,c=None):
 a=[];b=[]
 for i,x in enumerate(q):
  l=rng.randint(max(int(i==0),x-9),min(x,9));a.append(str(l));b.append(str(x-l))
 return int(''.join(a+([] if c is None else [str(c)])+b[::-1]))

def check(k,r,events,rng):
 x=[13,5]*k
 for j,i in enumerate(events):
  assert 0<i<2*k-1 and i%2==j%2 and (j==0 or i-events[j-1]>=2)
  x[i]+=5 if j%2==0 else -5
 assert len(events)%2==0
 n=realize(x+[18]*r,rng);p=step(n);z=step(p);w=step(z)
 q=[4]+[x[i-1]+x[i]-9 for i in range(1,len(x))]
 if r:
  assert fold(p)==(q+[14]+[18]*(r-1),9)
  assert fold(z)==([9]*(2*k+1)+[18]*(r-1),9)
  assert fold(w)==([10]+[9]*(2*k)+[8]+[18]*(r-1),None)
  y=step(w);assert y==11*10**(2*k+1)*(10**(2*k+2*r)-1)
  assert all(v!=rev(v) for v in (n,p,z,w,y))
  assert [len(str(v)) for v in (n,p,z,w,y)]==[4*k+2*r,4*k+2*r+1,4*k+2*r+1,4*k+2*r+2,4*k+2*r+3]
 else:
  assert fold(p)==(q,5)
  assert fold(z)==([9]*(2*k),0)
  assert w==int('9'*(2*k)+'0'+'9'*(2*k))
  assert n!=rev(n) and p!=rev(p) and z!=rev(z)
 return len(events)>0

def merger(K,J,rng):
 q=[16,4]+[9]*K+[14]+[9]*J
 n=realize(q,rng,2);H=K+J;s=H+1
 rows=[([6,9,12],s,9),([13,9,5],s,9),([4,3,15,14],s,None),([8,7,11,10],s,None),([16,15,3,2],s,None),([7,13,9,5,11],s-1,9),([15,6,9,12,3],s-1,9),([6,12,16,2,6,12],s-1,None),([13,5]*3,s-1,None)]
 for _ in range(3):
  assert n!=rev(n);n=step(n)
 for prefix,r,c in rows:
  assert fold(n)==(prefix+[18]*r,c) and n!=rev(n);n=step(n)
 for _ in range(3):
  assert n!=rev(n);n=step(n)
 assert n==11*10**7*(10**(2*H+6)-1) and n!=rev(n)

def main():
 rng=Random(1901);c=0;non=0
 for k in range(1,10):
  for l in range(0,2*k-1,2):
   for e in combinations(range(1,2*k-1),l):
    if any(i%2!=j%2 or (j and i-e[j-1]<2) for j,i in enumerate(e)):continue
    for r in (0,1,2,5,30):non+=check(k,r,e,rng);c+=1
 for _ in range(1000):
  k=rng.randrange(5,120);e=[];i=2
  while i<2*k-1:
   if rng.randrange(3)==0:e.append(i);i+=3
   else:i+=2
  if len(e)%2:e.pop()
  non+=check(k,rng.randrange(0,100),e,rng);c+=1
 for K in range(1,31):
  for J in (1,2,3,17,60):merger(K,J,rng)
 print('controls',c,'nonempty packets',non,'merger controls',150)
if __name__=='__main__':main()
