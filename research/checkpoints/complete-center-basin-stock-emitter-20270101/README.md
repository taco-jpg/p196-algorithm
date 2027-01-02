# Complete true-center basin for four-clock autonomous stock emitters

Intake main 4da4e126a3f82d13a70a4b24f34da2a128597688, README, CURRENT_STATE, issue 506, original LychrelDigitSums definitions, Lean toolchain 4.19.0, requested terminal-scalar-front checkpoint 2988f90fd609a1841e5451016ae96a8bb506e15d reviewed. No accepted existence proof found. Serotine AGENT_LIMIT; lean and lake --version both exit 127. Paper argument and executed Python/C++ only.

Use FGFG starting at even width, with moving coordinates shifting inward one pair on the last G (S). At each cut, trace (L,H,P,Q) gives low incoming and high outgoing carry, P=current low digit on S, Q=previous high digit on first G; unused P,Q=0. At adjacent cut (Lo,h,p,vprev), compute (Lo,l)=divmod(q+L,10) and (H,v)=divmod(q+h,10). On F require q'=l+v; on first G q'=l+Q and vprev=v; on S q'=p+v and l=P. Require q4=q0. Old material columns are preserved, with no uniform stock or fixed center required. At terminal cut genuine center absent at 0,1, present at 2,3. For a,b,L2,L3 in {0,1}, c in 0..9, (H2,d)=divmod(2*c+L2,10), (H3,P)=divmod(2*d+L3,10), terminal trace ((a,a,0,0),(b,b,0,c),(L2,H2,0,0),(L3,H3,P,0)). This exhausts the possible true centers of this class.

Reverse closure: 160 terminal traces, 948 cuts, 1152 labeled edges, maximum shortest center distance 8. Independent forward enumeration agrees. Nine recurrent SCCs sizes 152,30,14,5,5,1,1,1,1; previous checkpoint used only one SCC of 152. At each macro head emits q_new=P3+v3 (last high digit), with cut updated by a predecessor edge labeled q_new and all other head ports matching actual transitions. Any recurrent head+cut gives infinite genuine growth, by induction preserving old stock and using a finite center path; nonpalindromicity must additionally be verified. No cycle found. 1044 actual integer embeddings (4176 clocks, 180 cut traces, 16 center histories, stock lengths up to 8) verify next head + one new column + unchanged old stock and true center. All fixed head widths 3..11 tested without prescribing temporal period: at width11, 603568 emitter source states, 2019915 edges, no cycle. This is not an all-width exclusion.

Arbitrary-width head periods 8 and16 clocks: four possible closed-walk stock targets each; reverse stationary-head closure has 34 and514 states respectively, with exterior (L=0,H=G,Q=G) absent, independently checked in Python and C++. No reliance on forced-prefix lemma. Period24: 58 targets, cap reached after 1376 processed states, 301186 discovered; unresolved. Period32: 116 targets generated, not searched. No all-time safety or existence claim.

The following standalone Python reproduces the complete basin and arbitrary-width 8/16-clock results. It uses the executed backward and forward recurrences and the exact stationary-head transfer. The actual integer tests and larger C++ search are in the separate local reproduction bundle.

```python
from itertools import product
from collections import deque, defaultdict
def terminal():
 for a,b,c,L2,L3 in product(range(2),range(2),range(10),range(2),range(2)):
  H2,d=divmod(2*c+L2,10);H3,P=divmod(2*d+L3,10)
  yield ((a,a,0,0),(b,b,0,c),(L2,H2,0,0),(L3,H3,P,0)),(None,None,c,d)
def backward(b):
 def rec(t,q0,q,a):
  if t==4:
   if q==q0:yield tuple(a),q0
   return
  lo,h,p,vprev=b[t];H,v=divmod(q+h,10)
  if t==1 and vprev!=v:return
  for L in (0,1):
   out,l=divmod(q+L,10)
   if out!=lo:continue
   if t==1:
    for Q in range(10):yield from rec(t+1,q0,l+Q,a+[(L,H,0,Q)])
   else:yield from rec(t+1,q0,l+v if t!=3 else p+v,a+[(L,H,l if t==3 else 0,0)])
 for q in range(19):yield from rec(0,q,q,[])
roots=dict(terminal());seen=set(roots);todo=deque(roots);edges=set()
while todo:
 b=todo.popleft()
 for a,q in backward(b):
  edges.add((a,b,q))
  if a not in seen:seen.add(a);todo.append(a)
assert (len(roots),len(seen),len(edges))==(160,948,1152)
def forward(a):
 def rec(t,q0,q,b):
  if t==4:
   if q==q0:yield tuple(b),q0
   return
  L,H,P,Q=a[t];lo,l=divmod(q+L,10)
  if t==3 and l!=P:return
  for h in (0,1):
   ho,v=divmod(q+h,10)
   if ho!=H:continue
   if t==3:
    for p in range(10):yield from rec(t+1,q0,p+v,b+[(lo,h,p,0)])
   else:yield from rec(t+1,q0,l+(Q if t==1 else v),b+[(lo,h,0,v if t==1 else 0)])
 for q in range(19):yield from rec(0,q,q,[])
assert {(a,b,q) for a in seen for b,q in forward(a) if b in seen}==edges
e=defaultdict(list)
for a,b,q in edges:e[a].append((b,q))
def targets(m):
 ans=set()
 def rec(a,r,p):
  if len(p)==m:
   if a==r:
    t=[]
    for s,b,q in p[::-1]:
     v=q-b[3][2]
     if not 0<=v<=9:return
     t += [(l,h,Q if j==1 else v if j==3 else 0) for j,(l,h,P,Q) in enumerate(b)]
    ans.add(tuple(t))
   return
  for b,q in e[a]:rec(b,r,p+[(a,b,q)])
 for a in seen:rec(a,a,[])
 return ans
def reverse_col(b):
 opts=[];K=len(b)//2
 for j in range(K):
  lf,hf,_=b[2*j];lg,hg,v=b[2*j+1];choices=[]
  for a in range(19):
   for Lf in (0,1):
    of,l=divmod(a+Lf,10);Hf,w=divmod(a+hf,10);q=l+w
    if of!=lf:continue
    Hg,z=divmod(q+hg,10)
    if z!=v:continue
    for Lg in (0,1):
     og,d=divmod(q+Lg,10)
     if og==lg:choices.append((a,d,Lf,Hf,Lg,Hg))
  opts.append(choices)
 if any(not o for o in opts):return
 def rec(p):
  if len(p)==K:
   if not 0<=p[0][0]-p[-1][1]<=9:return
   yield tuple(z for j,(a,d,Lf,Hf,Lg,Hg) in enumerate(p) for z in ((Lf,Hf,0),(Lg,Hg,p[(j+1)%K][0]-d)))
   return
  for c in opts[len(p)]:
   if not p or 0<=c[0]-p[-1][1]<=9:yield from rec(p+[c])
 yield from rec([])
for m,nstates in ((2,34),(4,514)):
 root=tuple((0,j%2,j%2) for j in range(4*m))
 reached=targets(m);todo=deque(reached);n=len(reached);arcs=0
 while todo:
  b=todo.popleft()
  for a in reverse_col(b):
   arcs+=1
   if a not in reached:reached.add(a);todo.append(a)
 assert n==4 and len(reached)==arcs==nstates and root not in reached
 print(4*m,n,len(reached),arcs)
```

Next: bidirectional 24-clock head transfer with the complete 58 targets, or variable temporal stock columns rather than extending the bounded head-width scan.
