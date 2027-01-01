import json
from pathlib import Path
# Direct whole-integer checks of each emitted true cap cycle, both families.
# Construct an independent actual head for each of the four (g,p) ports.
head={(0,0):[1],(0,1):[1,10],(1,0):[9],(1,1):[10,9]}
checks=0
for file in ['caps3.json','mixed3.json']:
 for row in json.load(open(file)):
  frames=row['cap']
  for i,(a,c,g,p,r) in enumerate(frames):
   b,C,*_=frames[(i+1)%len(frames)]
   for k in (1,3,7):
    h=head[g,p]; v=h+[9]*k+a; q=v+([c] if c>=0 else [])+v[::-1]
    # Realize Q as actual n + rev(n) raw coefficients.
    d=[max(0,x-9) for x in v]+([c//2] if c>=0 else [])+[min(9,x) for x in v[::-1]]
    n=int(''.join(map(str,d[::-1]))); m=n+int(str(n)[::-1]); t=list(map(int,str(m)[::-1])); Q=[x+y for x,y in zip(t,t[::-1])]
    assert len(t)==len(q)+g and str(m)!=str(m)[::-1]
    tail=b+([C] if C>=0 else [])+b[::-1]
    assert Q[len(h):len(Q)-len(h)]==[9]*(k+r)+tail+[9]*(k+r)
    checks+=1
print('whole-integer cap/center checks',checks)
