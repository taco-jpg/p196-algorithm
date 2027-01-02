from random import Random
from pathlib import Path
# Load only the function definitions, without running the graph search.
import sys
sys.argv=['search.py','3','1','100']
exec(Path('search.py').read_text().split('# Complete edge label')[0])
rng=Random(196);head_checks=joins=0
for _ in range(100000):
 h=[rng.randrange(1,19)]+[rng.randrange(19) for _ in range(rng.randrange(0,9))]
 a=tuple(rng.randrange(19) for _ in range(rng.randrange(4)))
 if a and a[0]==9:continue
 c=rng.choice([-1,*range(0,19,2)])
 if not a and c<0:continue
 k=rng.choice([1,3,7]);v=h+[9]*k+list(a)
 q=v+([c] if c>=0 else [])+v[::-1]
 digits=[max(0,x-9) for x in v]+([c//2] if c>=0 else [])+[min(9,x) for x in v[::-1]]
 n=int(''.join(map(str,digits[::-1])));m=n+int(str(n)[::-1]);D=list(map(int,str(m)[::-1]));g=len(D)-len(q)
 assert g in (0,1)
 C=[0];dd=[]
 for x in q:u,b=divmod(x+C[-1],10);C.append(u);dd.append(b)
 assert D==dd+([1] if g else []) and C[-1]==g
 Q=[x+y for x,y in zip(D,D[::-1])];l=0;H=g;d=g;Y=[]
 for i,x in enumerate(h):
  u,A=divmod(x+l,10);v=C[len(q)-1-i];B=x+v-10*H
  assert 0<=B<10
  Y.append(A+(d if g else B));l,H,d=u,v,B if g else 0
 assert Y==Q[:len(h)];head_checks+=1
 p=int((a[0] if a else c)<9)
 if (l,H,d)!=(p,1-p,9*p if g else 0):continue
 z=cap_step((a,c),g)
 if z is None:continue
 (b,c1),p1=z;assert p==p1
 R=(2*len(a)+(c>=0)+g-2*len(b)-(c1>=0))//2
 tail=list(b)+([c1] if c1>=0 else [])+list(b[::-1])
 assert Q==Y+[9]*(k+R)+tail+[9]*(k+R)+Y[::-1]
 assert str(m)!=str(m)[::-1];joins+=1
print('whole-integer head checks',head_checks,'joined stock/center checks',joins)
