from itertools import product
from collections import defaultdict
from random import Random
import sys
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
# Exact interior G relation with arbitrary boundary ports.
S=list(product(range(19),range(2),range(2)))
E={k:defaultdict(set) for k in range(19)}
for s,t in product(S,repeat=2):
 q,u,v=s; r,U,V=t
 if U!=int(r+u>=10) or v!=int(q+V>=10):continue
 x=r-10*U+V+q-10*v+u
 if 0<=x<=18:E[x][s].add(t)
def path(p):
 z=set(S)
 for x in p:z={t for s in z for t in E[x][s]}
 return z
for d in range(1,9):
 for p in ([d-1,d+10]*2,[d+10,d-1]*2):assert not path(p)
print('PASS 16 alternating carry exclusion certificates')
def seed_q(lens,choices):
 half=[11]+[0]*16
 starts=[]
 for j,l in enumerate(lens):
  starts.append(len(half)); half.extend([12,9,0,16 if choices[j][i] else 7][k] for i in range(l) for k in range(4)); half.extend([0]*(19+j))
 return half+[0]+half[::-1],starts
def number(q):
 w=len(q); assert q==q[::-1] and q[w//2]%2==0
 ds=[0]*w
 for i in range(w//2):ds[i]=max(0,q[i]-9); ds[-1-i]=min(9,q[i])
 ds[w//2]=q[w//2]//2
 n=int(''.join(map(str,ds[::-1]))); assert len(str(n))==w
 return n
def word(n):
 s=list(map(int,str(n)[::-1])); return [a+b for a,b in zip(s,s[::-1])]
def step(n):return n+int(str(n)[::-1])
patterns=[[12,9,0,7],[10,2,10,7],[0,6,0,16],[1,12,1,12],[4,4,4,4],[8,8,8,8]]
rng=Random(196); cases=0; total=0
for lens in [(a,b,c) for a,b,c in product((5,13,31),(6,17),(7,21))]+[(101,207,311)]:
 choices=[[rng.randrange(2) for _ in range(l)] for l in lens]
 q,starts=seed_q(lens,choices); z,ss=seed_q(lens,[[1-x for x in c] for c in choices]); assert starts==ss
 n=number(q); m=number(z); assert n!=m and n!=int(str(n)[::-1]) and m!=int(str(m)[::-1]); W=len(q)
 for t in range(6):
  w=word(n); v=word(m)
  assert n!=int(str(n)[::-1]) and m!=int(str(m)[::-1])
  assert len(w)==W+(t>=1)+(t>=5)
  if t>=1:assert w==v
  if t>=2:assert n==m
  for a,l in zip(starts,lens):
   for i in range(a+2*t,a+4*l-2*t):
    if t:assert w[i]==patterns[t][(i-a)%4],(t,a,i,w[i],patterns[t])
   if t==4:assert len(set(w[a+8:a+4*l-8]))==1
  if t<5:
   nn=step(n); mm=step(m); assert len(str(nn))-len(str(n))==int(t in (0,4)); n,m=nn,mm
  total+=1
 cases+=1
print('PASS',cases,'actual independent-texture macro cases;',total,'states, GFFFG, all nonpal, coalescence at clock 2')
def digits(q):
 w=len(q); ds=[0]*w
 for i in range(w//2):ds[i]=max(0,q[i]-9);ds[-1-i]=min(9,q[i])
 if w%2:ds[w//2]=q[w//2]//2
 assert ds[-1]>0
 return ds
def addrev(ds):
 c=0; out=[]
 for a,b in zip(ds,reversed(ds)):
  c,y=divmod(a+b+c,10);out.append(y)
 if c:out.append(c)
 return out
def res(ds,M):
 r=0
 for x in reversed(ds):r=(10*r+x)%M
 return r
for R in (2,3):
 half=[11]+[0]*16+[12,9,0,7]*8+[0]*19
 z=next(i for i in range(1,R+1) if (2*len(half)+i)%R==0)
 B=half+[0]*z+half[::-1]; M=10**R-1; q=B*M; W=len(q)
 ds=digits(q)
 if res(ds,M)==0:ds[0]+=1;ds[-1]-=1
 assert res(ds,M)!=0 and sum(ds)%9==0 and ds!=ds[::-1]
 for t in range(1,6):
  dd=addrev(ds);assert len(dd)-len(ds)==int(t in (1,5)); ds=dd
  assert ds!=ds[::-1]
  assert res(ds,M)==(0 if t<=4 else (10-10**(R-1))%M),(R,t,res(ds,M))
 print('PASS exact rank macro R=',R,'source width',W,'fifth-clock residue',res(ds,M))
