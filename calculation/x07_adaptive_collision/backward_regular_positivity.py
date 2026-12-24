#!/usr/bin/env python3
"""Exact small-domain test of deeper regular-target paired-column positivity.
Rows are symmetric, outer-positive, bounded by18, with an even odd-width
center. Every edge normalizes the complete weighted sum in base10.
Any witness is separately checked as an ordinary integer orbit.
"""
from collections import defaultdict,deque
from itertools import product
from pathlib import Path
import argparse,hashlib,json,time,resource
ROOT=Path(__file__).resolve().parent
def digits(n):return tuple(map(int,str(n)[::-1]))
def pair(n):
 d=digits(n);return tuple(x+y for x,y in zip(d,reversed(d)))
def step(n):return n+int(str(n)[::-1])
def value(q):return sum(x*10**i for i,x in enumerate(q))
def realize(q):
 L=len(q);d=[0]*L
 for i in range(L//2):d[i],d[L-1-i]=max(0,q[i]-9),min(9,q[i])
 if L%2:d[L//2]=q[L//2]//2
 n=value(d);assert pair(n)==q and step(n)==value(q);return n
def rows(L):
 if L==1:
  yield from ((c,) for c in range(2,19,2));return
 for a in range(1,19):
  for tail in product(range(19),repeat=L//2-1):
   h=(a,)+tail
   if L%2:
    for c in range(0,19,2):yield h+(c,)+tuple(reversed(h))
   else:yield h+tuple(reversed(h))
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--s',type=int,default=2);args=ap.parse_args()
 s=args.s;assert 2<=s<=3
 resource.setrlimit(resource.RLIMIT_AS,(1536*1024**2,1536*1024**2))
 resource.setrlimit(resource.RLIMIT_CPU,(180,180))
 begin=time.monotonic();seed=(10,9)+(9,)*(s-2)+(8,18,8)+(9,)*(s-2)+(9,10)
 target=11*10**s*(10**(s+2)-1);assert value(seed)==target
 incoming=defaultdict(list);count=0
 for L in range(1,len(seed)+1):
  for q in rows(L):
   count+=1;nxt=pair(value(q))
   if len(nxt)<=len(seed):incoming[nxt].append(q)
 queue=deque([seed]);depth={seed:0};following={};found=None
 while queue and found is None:
  q=queue.popleft()
  for prev in incoming[q]:
   if prev in depth:continue
   depth[prev]=depth[q]+1;following[prev]=q
   if 0 in prev:found=prev;break
   queue.append(prev)
 out={'status':'EXACT COMPUTATION; Lean witness pending','s':s,'target':target,
  'enumerated_realizable_rows':count,'visited_ancestors':len(depth),
  'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
  'seconds':time.monotonic()-begin,'has_zero_ancestor':found is not None}
 if found is not None:
  path=[found]
  while path[-1]!=seed:path.append(following[path[-1]])
  orbit=[realize(found)]
  for _ in path:orbit.append(step(orbit[-1]))
  assert orbit[-1]==target and [pair(n) for n in orbit[:-1]]==path
  out.update({'depth_to_target':len(path),'paired_path':path,'ordinary_orbit':orbit,
              'zero_indices':[i for i,x in enumerate(found) if x==0]})
 else:out.update({'maximum_backward_depth':max(depth.values()),
                  'limitations':f'Only s={s},widths<={len(seed)}; no parameter-uniform positivity claim.'})
 out['ancestors']=[{'row':q,'distance_to_immediate_predecessor':d,
   'next':following.get(q)} for q,d in sorted(depth.items(),key=lambda item:(item[1],item[0]))]
 (ROOT/f'backward_regular_positivity_s{s}.json').write_text(json.dumps(out,indent=2)+'\n')
 if s==2:(ROOT/'backward_regular_positivity.json').write_text(json.dumps(out,indent=2)+'\n')
 print(json.dumps(out))
if __name__=='__main__':main()
