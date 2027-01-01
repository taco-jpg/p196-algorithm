from collections import defaultdict,deque

def dec(v):
 q,c=divmod(v,11);return tuple(x for x in (q&31,(q>>5)&31,(q>>10)&31) if x!=31),(q>>15)&3,q>>17,c-1

def extend(sig,x,alpha,eq):
 n,last,mask=sig
 if x not in alpha:return None
 j=alpha.index(x)
 if j>n:return None
 if n and last==j and not eq>>j&1:return None
 if n:mask|=1<<(3*last+j)
 return max(n,j+1),j,mask

def terminal(s,alpha,last,eq):
 n,l,m=s
 return n==len(alpha) and l==last and sum(((m>>(4*j))&1)<<j for j in range(n))==eq

def refine(v,w):
 A,al,ae,c=dec(v);B,bl,be,C=dec(w);g=int((c<0)!=(C<0)); E=set()
 start=((0,0,0),(0,0,0),0,g,1 if g else 0,False)
 seen={start};Q=[start]
 for a,b,l,h,p,safe in Q:
  if terminal(a,A,al,ae):
   outc=-1;b2=b;s=safe
   if c<0:
    ok=l==h
    if g:outc=p
   else:
    z=2*c+l;ok=z//10==h;s=s or (2*c not in (0,11) if g else 2*c>=10)
    if g:b2=extend(b,z%10+p,B,be)
    else:outc=z%10
   if ok and s and outc==C and b2 is not None and terminal(b2,B,bl,be):E.add(((v,a[2]),(w,b2[2])))
  for x in A:
   if a[0]==0 and x==0:continue
   a2=extend(a,x,A,ae)
   if a2 is None:continue
   lo=(x+l)%10;L=(x+l)//10
   for H in (0,1):
    if (x+H)//10!=h:continue
    dh=(x+H)%10;y=lo+(p if g else dh)
    b2=extend(b,y,B,be)
    if b2 is None:continue
    t=(a2,b2,L,H,dh if g else 0,safe or (x not in (0,11) if g else x>=10))
    if t not in seen:seen.add(t);Q.append(t)
 return E,len(seen)


from collections import defaultdict
from functools import lru_cache
edges=[tuple(map(int,l.split()[1:])) for l in open('coarse3.out') if l.startswith('E')]
coarse=defaultdict(set);C={v for e in edges for v in e}
for a,b in edges:coarse[a].add(b)
SCC=[];remaining=set(C)
while remaining:
 a=min(remaining);S={a};Q=[a]
 for v in Q:
  for w in coarse[v]:
   if w not in S:S.add(w);Q.append(w)
 assert all(a in coarse[v] or len(S)>1 for v in S)
 assert S<=remaining
 remaining-=S;SCC.append(S)
E=set();states=0
for a,b in edges:
 e,n=refine(a,b);E|=e;states+=n
V={v for e in E for v in e};adj=defaultdict(set)
for a,b in E:adj[a].add(b)
anchors={(1600731,171),(1600738,171)}
# Forbid the next edge after leaving an anchor, by the two-clock prefix contradiction.
# On other paths there is no restriction.
@lru_cache(None)
def dp(v,previous_anchor):
 if previous_anchor:return 0
 return max([0]+[1+dp(w,v in anchors) for w in adj[v]])
weights={}
for S in SCC:
 vs=[v for v in V if v[0] in S]
 m=max(dp(v,False) for v in vs)
 print('coarse scc size',len(S),'fine vertices',len(vs),'max internal',m)
 for v in S:weights[v]=m
with open('weights3.txt','w') as f:
 for v,m in sorted(weights.items()):f.write(f'{v} {m}\n')
