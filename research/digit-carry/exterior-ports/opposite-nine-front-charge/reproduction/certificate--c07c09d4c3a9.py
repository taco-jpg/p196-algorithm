"""Exact carry-strip and front charge checks; no Lean or existence claim."""
from collections import defaultdict

def edges(s):
    a,b,c,d,p=s
    for q in range(19):
        for h in range(2):
            if (q+h)//10!=b: continue
            r=(q+a)%10+p
            for j in range(2):
                if (r+j)//10!=d: continue
                y=(r+c)%10+(r+j)%10
                yield q,r,y,((q+a)//10,h,(r+c)//10,j,(q+h)%10)

# Each ordinary column has exact telescoping GF charge identity modulo 9.
# Delta = y - 4*q; use boundary potential 2*(a-b+p)+(c-d).
def potential(s):
    a,b,c,d,p=s
    return 2*(a-b+p)+(c-d)

def alternating_potential(s):
    a,b,c,d,p=s
    return 2*(a-b+p)+c+d

count=0
for a in range(2):
 for b in range(2):
  for c in range(2):
   for d in range(2):
    for p in range(10):
     s=a,b,c,d,p
     for q,r,y,t in edges(s):
      assert (y-4*q - potential(s)+potential(t))%9==0,(s,q,r,y,t)
      assert (y-alternating_potential(s)-alternating_potential(t))%11==0
      count+=1
print('local telescoping cases',count)
start=(0,1,0,0,1)
ends=((0,1,1,1,5),(1,0,0,0,4))
for e,sign in zip(ends,(1,-1)):
 assert (potential(start)-potential(e))%9==sign%9
 assert alternating_potential(start)==0 and alternating_potential(e)==10
 for x in range(9):
  y=x; period=0
  while True:
   y=(4*y+sign)%9;period+=1
   if y==x:break
  assert period==9
print('all 18 residue orbits have minimal period 9')
expected={(17,5,0):(17,6,11),(17,6,11):(17,8,17),(17,8,17):(17,13,14),(17,13,14):(17,5,0)}
for head in (17,18):
    ed=defaultdict(set)
    def walk(s,q=(),y=()):
        if len(q)==3:
            ed[q].add(y);return
        for x,r,z,t in edges(s):
            if not q and (x!=head or z!=head):continue
            walk(t,q+(x,),y+(z,))
    walk(start)
    nodes=set(ed)|{v for vs in ed.values() for v in vs}
    print('head',head,'initial',len(nodes),sum(map(len,ed.values())))
    while True:
        dest={v for u in nodes for v in ed.get(u,()) if v in nodes}
        live={u for u in nodes if ed.get(u,set()) & nodes and u in dest}
        if nodes==live:break
        nodes=live
    core={u:ed[u]&nodes for u in nodes}
    assert core==({u:{v} for u,v in expected.items()} if head==17 else {})
    print('head',head,'cyclic core',len(nodes),sum(map(len,core.values())))
print('OPP9_CHARGE_HEAD_PASS; period divisible by lcm(9,4)=36')

def fold(n):
    s=list(map(int,str(n)));m=len(s)//2
    return [s[i]+s[-1-i] for i in range(m)]

def seed(L,M):
    left=[1]+[0]*L+[8,2,10,17,4]
    q=left+[9]*M+[18-v for v in reversed(left)]
    hi=[max(0,v-9) for v in q];lo=[v-h for v,h in zip(q,hi)]
    hi[0]=1;lo[0]-=1
    return int(''.join(map(str,hi+lo[::-1])))

checks=0
for L in range(24,41):
 for M in range(24,41):
    n=seed(L,M);mid=L+6+M//2
    for _ in range(8):
        q=fold(n);k=1+max(i for i in range(mid) if q[i]!=9)
        s=1 if q[k-1]<9 else -1
        assert str(n)!=str(n)[::-1]
        n1=n+int(str(n)[::-1]);q1=fold(n1)
        k1=1+max(i for i in range(mid) if q1[i]!=9)
        assert (sum(q1[:k1])-2*sum(q[:k])-s)%9==0
        assert str(n1)!=str(n1)[::-1]
        n=n1;checks+=1
print('variable-calendar literal charge checks',checks)
