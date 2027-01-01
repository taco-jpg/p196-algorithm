"""All-period opposite-nine cap/exterior synthesis. Python 3; not Lean.
Usage: python search.py K max_head_width vertex_limit
A reported quotient cycle requires finite cyclic lifting before extracting digits.
"""
from itertools import product
import sys
K,W,L=map(int,sys.argv[1:4])

def cap_step(s,g):
 a,c=s;p=int((a[0] if a else c)<9)
 q=a+((c,) if c>=0 else ())+a[::-1];d=[];b=p
 for x in q:b,y=divmod(x+b,10);d.append(y)
 if b!=1-p:return
 if g:d.append(9*p)
 w=len(d)//2;A=tuple(d[i]+d[-1-i] for i in range(w));C=2*d[w] if len(d)%2 else -1
 r=0
 while r<len(A) and A[r]==9:r+=1
 if len(A)-r<=K:return (A[r:],C),p

def reverse(E):
 R=[[] for _ in E]
 for i,es in enumerate(E):
  for j,*a in es:R[j].append((i,*a))
 return R

def scc(E):
 R=reverse(E);n=len(E);seen=bytearray(n);order=[]
 for i in range(n):
  if seen[i]:continue
  seen[i]=1;stack=[(i,0)]
  while stack:
   v,k=stack[-1]
   if k==len(E[v]):order.append(v);stack.pop();continue
   stack[-1]=(v,k+1);j=E[v][k][0]
   if not seen[j]:seen[j]=1;stack.append((j,0))
 C=[-1]*n
 for i in reversed(order):
  if C[i]>=0:continue
  C[i]=i;q=[i]
  for v in q:
   for j,*_ in R[v]:
    if C[j]<0:C[j]=i;q.append(j)
 return C

def trim(E):
 C=scc(E);good={C[i] for i,es in enumerate(E) for j,g,*_ in es if g and C[i]==C[j]}
 keep=[i for i in range(len(E)) if C[i] in good];J={i:j for j,i in enumerate(keep)}
 return [[(J[j],*e) for j,*e in E[i] if C[i]==C[j]] for i in keep]

def quotient(E):
 C=[0]*len(E)
 while True:
  M={};D=[]
  for es in E:
   key=frozenset((C[j],*e) for j,*e in es)
   if key not in M:M[key]=len(M)
   D.append(M[key])
  if D==C:break
  C=D
 B=[None]*len(M)
 for i,c in enumerate(C):
  if B[c] is None:B[c]=list(set((C[j],*e) for j,*e in E[i]))
 # Verify strong bisimulation by direct outgoing-set equality for every member.
 assert all(set((C[j],*e) for j,*e in E[i])==set(B[c]) for i,c in enumerate(C))
 return B

def compress(E):
 while True:
  n=len(E);E=quotient(E);E=reverse(quotient(reverse(E)))
  if len(E)==n:return E

def size(E):return len(E),sum(map(len,E))

# Complete edge label (g,p,l,h,d); reserve gain follows from cap lengths.
S=[(a,c) for k in range(K+1) for a in product(range(19),repeat=k) if not a or a[0]!=9 for c in [-1,*range(0,19,2)] if a or c>=0]
I={s:i for i,s in enumerate(S)};E=[]
for s in S:
 es=[]
 for g in (0,1):
  z=cap_step(s,g)
  if z and z[0] in I:es.append((I[z[0]],g,z[1],0,g,g))
 E.append(es)
print('initial',size(E),flush=True);del S,I
E=compress(trim(E));print('initial compressed',size(E),flush=True)
for w in range(1,W+1):
 B=[];I={};choices=range(1 if w==1 else 0,19)
 def idx(i,x):
  key=19*i+x
  if key not in I:I[key]=len(B);B.append([])
  return I[key]
 for i,es in enumerate(E):
  for j,g,p,l,h,d in es:
   for x in choices:
    u,A=divmod(x+l,10)
    for v in (0,1):
     b=x+v-10*h
     if not 0<=b<10:continue
     y=A+(d if g else b)
     if y not in choices:continue
     B[idx(i,x)].append((idx(j,y),g,p,u,v,b if g else 0))
   if len(B)>L:print('LIMIT',w,len(B),flush=True);sys.exit()
 del I
 B=[list(set(es)) for es in B];raw=size(B);E=trim(B);del B
 J=trim([[(j,g,p,l,h,d) for j,g,p,l,h,d in es if (l,h,d)==(p,1-p,9*p if g else 0)] for es in E])
 print('width',w,'raw',raw,'live',size(E),'join',size(J),flush=True)
 if J:
  # A growing edge in an SCC, followed by a path back, is a quotient cycle.
  import collections,json
  i=next(i for i,es in enumerate(J) if any(ed[1] for ed in es));edge=next(ed for ed in J[i] if ed[1]);j=edge[0]
  P={j:None};Q=collections.deque([j])
  while i not in P:
   v=Q.popleft()
   for ed in J[v]:
    z=ed[0]
    if z not in P:P[z]=(v,ed);Q.append(z)
  path=[];v=i
  while v!=j:u,ed=P[v];path.append(ed[1:]);v=u
  print('QUOTIENT CYCLE REQUIRES LIFT',json.dumps([edge[1:]]+path[::-1]),flush=True);break
 if not E:print('EXHAUSTED all temporal periods at width',w,flush=True);break
 E=compress(E);print('quotient',w,size(E),flush=True)
