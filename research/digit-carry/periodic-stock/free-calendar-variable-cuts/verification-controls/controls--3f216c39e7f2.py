from search import *
from random import Random
R=Random(196);n=0;deltas={};var=0
for i in range(200000):
 a=tuple(R.randrange(19) for _ in range(R.randrange(12)))
 if a and (a[0]==0 or a[-1]==9):continue
 b=tuple(R.randrange(19) for _ in range(R.randrange(12)));c=R.choice([-1,*range(0,19,2)])
 if (not b and c<0) or (b and b[0]==9):continue
 s=(b,c)
 p=int((b[0] if b else c)<9);z=head_step(a,p)
 if not z:continue
 aa,g=z;t=cap_step(s,g)
 if not t:continue
 delta=audit(a,s,g,p);n+=1;var+=len(a)!=len(aa);deltas[delta]=deltas.get(delta,0)+1
print('physical tests',n*3,'variable exterior transitions',var,'reserve increments',deltas)
