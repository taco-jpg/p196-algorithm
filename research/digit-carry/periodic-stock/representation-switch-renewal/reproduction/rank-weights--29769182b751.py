import json
J=json.load(open('alternate_rank.json'));f=open('rank_weights.txt','w')
for c,C in enumerate(J):
 d={};o={}
 for k,*a in C['rank']:
  if k=='w':u,i,v=a;d.setdefault(u,[]).append((i,v))
  else:u,v=a;o[u]=v
 for u in C['vertices']:
  w=d.get(u,[]);print(u,c,C['scale'],o.get(u,0),len(w),*(x for t in w for x in t),file=f)
