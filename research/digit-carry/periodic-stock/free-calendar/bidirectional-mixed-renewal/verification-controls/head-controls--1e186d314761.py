# Verify reconstructed known exterior using genuine decimal integer arithmetic.
from pathlib import Path
L=[1,0,0,1,0,1,0,1,1,0,1,0]
line=next(s for s in Path('positive.log').read_text().splitlines() if s.startswith('HEAD'))
H=[list(map(int,x.split())) for x in line.split('|')[1:]]
assert len(H)==12 and all(len(x)==53 for x in H)
checks=0
for t,h in enumerate(H):
 p=L[t]; g=int(t%4==0); c=0 if p else 18
 for k in (1,3,7):
  v=h+[9]*k
  d=[max(0,x-9) for x in v]+[c//2]+[min(9,x) for x in v[::-1]]
  n=int(''.join(map(str,d[::-1])));m=n+int(str(n)[::-1]);a=list(map(int,str(m)[::-1]));q=[x+y for x,y in zip(a,a[::-1])]
  assert len(a)==2*len(v)+1+g
  assert q[:len(h)]==H[(t+1)%12] and q[len(h):len(v)]==[9]*k
  assert str(m)!=str(m)[::-1]
  checks+=1
print('reconstructed P53 head integer checks',checks)
