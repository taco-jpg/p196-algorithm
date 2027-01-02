# Full local graph closure, independent of numeral width.
from run27_witness import initial,nxt,accept,G,run,S
from collections import deque,Counter
H=(9,1,0);W=(3,4,3,2)
def charge(st):p,a,b=st;return (p-10*a+b)%11
assert {charge(x) for x in S if run({x},W)}=={0,1,2,10}
for P in (4,13):
 for A in range(15):
  for D in range(P+1):
   M=run({H},[A,D,7,P-D,14-A])
   assert all(charge(x)==(21-P-charge(H))%11 for x in M)
   assert not run(M,W)
from run27_witness import valid,advance
Q=deque(initial);seen=set(initial);back={};ends=set();counts=Counter();edges=0
while Q:
 st=Q.popleft();hi,lo,o,a,b,e,j,ca=st
 if j==1 and valid(a,b,e,7,7,0):
  if any(bf==(7+af)//10 and ar==(7+br)//10 for af,bf,ar,br in advance(a,b,7,7,ca)):
   counts['physical center']+=1
   if lo in G(hi,7):
    counts['complementary center']+=1
    if accept(st):ends.add(st);counts['true center']+=1
 J=1-j
 for E in ([0,1] if J else [0]):
  P=9+9*E+5*(-1)**J
  for A in range(P+1):
   for n in nxt(st,(A,P-A,E)):
    edges+=1;back.setdefault(n,set()).add(st)
    if n not in seen:seen.add(n);Q.append(n)
assert (len(seen),edges,len(ends))==(69783,679291,9)
assert counts=={'physical center':1891,'complementary center':26,'true center':9}
live=set(ends);Q=deque(live)
while Q:
 for u in back.get(Q.popleft(),()):
  if u not in live:live.add(u);Q.append(u)
assert len(live)==2577
# Verify strong connectivity via forward/backward traversal restricted to live.
fwd={}
for v in live:
 for u in back.get(v,()):
  if u in live:fwd.setdefault(u,set()).add(v)
def reach(seed,adj):
 seen={seed};q=deque([seed])
 while q:
  for v in adj.get(q.popleft(),()):
   if v in live and v not in seen:seen.add(v);q.append(v)
 return seen
v=next(iter(live))
assert reach(v,fwd)==reach(v,back)==live
print('PASS',len(seen),edges,counts,len(live),'one SCC')
