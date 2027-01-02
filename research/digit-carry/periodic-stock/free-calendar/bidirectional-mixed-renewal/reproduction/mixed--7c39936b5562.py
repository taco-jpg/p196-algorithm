# Reuse exact cap graph construction from caps.py (before cycle enumeration).
from pathlib import Path
exec(Path(__file__).with_name('caps.py').read_text().split('# enumerate simple cycles')[0])
# Product with exact first leading coefficient temporal dynamics. The cut is
# not joined here: remaining physical columns are checked by meet.cpp.
A=[(i,x) for i in range(len(S)) if i not in dead for x in range(1,19)];J={a:j for j,a in enumerate(A)}
F=[];RR=[[] for _ in A];ind=[0]*len(A)
for a,(i,x) in enumerate(A):
 e=[]
 for j,g,p,r in E[i]:
  if j in dead:continue
  for v in (0,1):
   h,B=divmod(x+v,10)
   if h!=g:continue
   y=x%10+(1 if g else B)
   if y<=0:continue
   b=J[j,y];z=(b,g,p,r)
   if z not in e:e.append(z);RR[b].append(a);ind[b]+=1
 F.append(e)
out=list(map(len,F));Q=deque(i for i in range(len(A)) if not ind[i] or not out[i]);bad=set(Q)
while Q:
 i=Q.popleft()
 for j,*_ in F[i]:
  ind[j]-=1
  if not ind[j] and j not in bad:bad.add(j);Q.append(j)
 for j in RR[i]:
  out[j]-=1
  if not out[j] and j not in bad:bad.add(j);Q.append(j)
# Any cyclic walk in this graph is a genuine cap cycle, with a necessary
# leading clock. Simple product cycles may revisit the cap state.
D={};counts=Counter();paths=0;mixed=0
for root in range(len(A)):
 if root in bad:continue
 path=[];seen={root}
 def dfs(i):
  global paths,mixed
  for j,g,p,r in F[i]:
   if j<root or j in bad:continue
   path.append((i,g,p,r))
   if j==root:
    if any(t[1] for t in path):
     gp=tuple(2*g+p for _,g,p,_ in path);m=min(range(len(gp)),key=lambda x:gp[x:]+gp[:x]);key=gp[m:]+gp[:m];counts[len(gp)]+=1
     if len({A[i][0] for i,*_ in path})<len(path):mixed+=1
     D.setdefault(key,path[m:]+path[:m])
   elif len(path)<T and j not in seen:
    seen.add(j);dfs(j);seen.remove(j)
   path.pop();paths+=1
   if paths>=L:return
 dfs(root)
 if paths>=L:break
print('cap states',len(S),'cap edges',sum(map(len,E)),'product states',len(A),'product edges',sum(map(len,F)),'live',len(A)-len(bad),'paths',paths,'mixed cycles',mixed,'counts',dict(sorted(counts.items())),'calendars',len(D),file=sys.stderr)
json.dump([{'gp':list(k),'cap':[[list(S[A[i][0]][0]),S[A[i][0]][1],g,p,r] for i,g,p,r in v]} for k,v in sorted(D.items(),key=lambda a:(len(a[0]),a[0]))],sys.stdout)
