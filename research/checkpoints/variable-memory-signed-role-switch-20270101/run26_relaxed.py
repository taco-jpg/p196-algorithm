from collections import deque
from functools import lru_cache
S=tuple((p,a,b) for p in range(19) for a in range(2) for b in range(2) if (p<=9 if a==0 else p>=9))
@lru_cache(None)
def G(s,v):
 p,a,b=s
 return tuple((r,c,d) for d in range(2) for r in range(19) if (c:=(r+a)//10)>=0 and (p+d)//10==b and r+a+p+d==v+10*(b+c))
@lru_cache(None)
def B(s,v): return tuple(z for z in S if s in G(z,v))
def run(st,w):
 for v in w: st={z for x in st for z in G(x,v)}
 return st
H=(9,1,0); K={(2,0,0),(12,1,0),(1,0,1),(11,1,1)}
def valid(a,b,e,A,B,E):
 q=(A,a+B,b);t=9+10*E-e
 return max(q)<=18 and sum(max(0,z-9) for z in q)<=t<=sum(min(9,z) for z in q)
# carry state (af incoming at a_j, bf outgoing at b_j,
# ar outgoing at a_j, br incoming at b_j)
@lru_cache(None)
def advance(a,b,A,B,ca):
 af,bf,ar,br=ca
 ao=(a+af)//10; bo=(B+bf)//10
 if a+B>18 or ao+bo>1 or (a+B+af+bf)//10!=ao+bo:return ()
 res=[]
 for arnew in (0,1):
  if (a+arnew)//10!=ar:continue
  for brnew in (0,1):
   if (B+brnew)//10!=br:continue
   if ar+br>1 or (a+B+arnew+brnew)//10!=ar+br:continue
   res.append((ao,bo,arnew,brnew))
 return tuple(res)
# start at a0,b0. Reverse carry from arbitrary interior b1 is guessed.
Q=deque();prev={}
for l in S:
 for p in B(l,4):
  for o in run({l},[4,14,4,4]):
   for br in (0,1):
    state=((9,0,1),p,o,10,4,0,0,(0,0,1,br),True);prev[state]=None;Q.append(state)
print('initial',len(Q))
end=None
while Q:
 st=Q.popleft();hi,lo,o,a,b,e,j,ca,first=st
 # U starts at a=12,b=2; preceding forward a carry can be either but B=2 reset,
 # reverse a carry at 12 is 1, reverse b incoming at b=2 is 0 (b next=3).
 if j==1 and hi==H and lo in K and H in G(o,a+2) and valid(a,b,e,12,2,0) and any(c[2:]==(1,0) for c in advance(a,b,12,2,ca)):end=st;break
 J=1-j
 for E in ([0,1] if J else [0]):
  P=9+9*E+5*(-1)**J
  for A in range(P+1):
   Bv=P-A
   if not valid(a,b,e,A,Bv,E):continue
   for c in advance(a,b,A,Bv,ca):
    for hh in G(hi,A):
     for ll in B(lo,Bv):
      for oo in G(o,a+Bv):
       n=(hh,ll,oo,A,Bv,E,J,c,False)
       if n not in prev:prev[n]=st;Q.append(n)
print('visited',len(prev),'end',end)
if end:
 path=[]
 while end is not None:path.append(end);end=prev[end]
 print(*path[::-1],sep='\n')
# At an even-length prefix boundary, inspect each progressively stronger gate.
a0=[z for z in prev if z[5]==1 and z[0]==H]
a1=[z for z in a0 if z[1] in K]
a2=[z for z in a1 if H in G(z[2],z[3]+2)]
print('high inlet, low inlet too, overlap inlet too:',len(a0),len(a1),len(a2))
from collections import Counter
def charge(st):p,a,b=st;return (p-10*a+b)%11
print('possible final charges at high+low ports (including absent next transitions):',Counter((z[3]+2-charge(z[2]))%11 for z in a1))
print('possible final overlap states:',Counter(q for z in a1 for q in G(z[2],z[3]+2)))
assert len(prev)==69787 and end is None and (len(a0),len(a1),len(a2))==(568,32,0)
