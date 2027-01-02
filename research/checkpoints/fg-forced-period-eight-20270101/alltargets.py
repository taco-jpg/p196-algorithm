import json
for p in (2,3,4):
 T=4*p; targets={}
 for q,hist in json.load(open(f'bulk{p}.json')):
  # exclude ambiguous all-nine rows from this search, not from mathematical possibilities
  # include all nine
  for i in range(p):
   key=0
   for t,(w,L,H,l,v) in enumerate(hist):
    key|=L[i]<<t|H[i]<<(T+t)
    if t%2:key|=v[(i-1)%p]<<(2*T+4*(t//2))
   targets.setdefault(key,(q,hist,i))
 print(p,len(targets))
 with open(f'target{p}.txt','w') as f:
  for k in targets:f.write(str(k)+'\n')
 with open(f'target{p}.json','w') as f:json.dump(targets,f)
