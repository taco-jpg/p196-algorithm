from itertools import product
from collections import Counter
import json,sys
K=int(sys.argv[1]) if len(sys.argv)>1 else 3
T=int(sys.argv[2]) if len(sys.argv)>2 else 16
L=int(sys.argv[3]) if len(sys.argv)>3 else 100000
# cap state tuple (pairs, center or -1)
def step(s,g):
 a,c=s; p=int((a[0] if a else c)<9); q=a+((c,) if c>=0 else ())+a[::-1];d=[];b=p
 for x in q:b,y=divmod(x+b,10);d.append(y)
 if b!=1-p:return
 if g:d.append(9*p)
 w=len(d)//2; A=tuple(d[i]+d[-1-i] for i in range(w));C=2*d[w] if len(d)%2 else -1
 r=0
 while r<len(A) and A[r]==9:r+=1
 if len(A)-r>K:return
 return (A[r:],C),p,r
S=[]
for k in range(K+1):
 for a in product(range(19),repeat=k):
  if a and a[0]==9:continue
  for c in [-1,*range(0,19,2)]:
   if a or c>=0:S.append((a,c))
I={s:i for i,s in enumerate(S)}; E=[]
for s in S:
 e=[]
 for g in (0,1):
  z=step(s,g)
  if z and z[0] in I:e.append((I[z[0]],g,z[1],z[2]))
 E.append(e)
# delete vertices without both incoming and outgoing support
from collections import deque
R=[[] for _ in S];ind=[0]*len(S);out=[len(e) for e in E]
for i,e in enumerate(E):
 for j,*_ in e:R[j].append(i);ind[j]+=1
Q=deque(i for i in range(len(S)) if not ind[i] or not out[i]);dead=set(Q)
while Q:
 i=Q.popleft()
 for j,*_ in E[i]:
  ind[j]-=1
  if not ind[j] and j not in dead:dead.add(j);Q.append(j)
 for j in R[i]:
  out[j]-=1
  if not out[j] and j not in dead:dead.add(j);Q.append(j)
# enumerate simple cycles bounded length; each least vertex root, retain calendar up to rotation
D={};counts=Counter();paths=0
for root in range(len(S)):
 if root in dead:continue
 path=[];seen={root}
 def dfs(i):
  global paths
  for j,g,p,r in E[i]:
   if j<root or j in dead:continue
   path.append((i,g,p,r))
   if j==root:
    if any(t[1] for t in path):
     gp=tuple(2*g+p for _,g,p,_ in path); m=min(range(len(gp)),key=lambda x:gp[x:]+gp[:x]);key=gp[m:]+gp[:m];counts[len(gp)]+=1
     D.setdefault(key,path[m:]+path[:m])
   elif len(path)<T and j not in seen:
    seen.add(j);dfs(j);seen.remove(j)
   path.pop()
   paths+=1
   if paths>=L:return
 dfs(root)
 if paths>=L:break
print('states',len(S),'edges',sum(map(len,E)),'live',len(S)-len(dead),'paths',paths,'counts',dict(sorted(counts.items())),'calendars',len(D),file=sys.stderr)
json.dump([{'gp':list(k),'cap':[[list(S[i][0]),S[i][1],g,p,r] for i,g,p,r in v]} for k,v in sorted(D.items(),key=lambda a:(len(a[0]),a[0]))],sys.stdout)
