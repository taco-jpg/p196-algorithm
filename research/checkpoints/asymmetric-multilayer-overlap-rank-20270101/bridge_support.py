"""Exact generalized arc-consistency exclusion for the 40-clock GF bridge.
Run: python bridge_support.py 0 6
Each depth counts FREE columns between the forced three-column prefix and the first tile column.
This is a necessary-constraint refutation, not a search for finite safe orbits.
"""
from itertools import product
from collections import deque
T=40
Z=[(q,a,b,int(q+a>=10),int(q+b>=10)) for q in range(19) for a,b in product(range(2),repeat=2)]
def f(z):
    q,a,b,u,v=z
    return 2*q+a+b-10*(u+v)
def g(i,o):
    q,a,b,u,v=i;p,d,e,w,x=o
    return q-10*u+v+p-10*x+w
rows=[[18,9,2,9,18,0,9,16,9,0],[8,12,12,8,9,10,6,6,10,9],[18,5,5,18,9,0,13,13,0,9],[8,14,10,14,8,10,4,8,4,10]]
P=[]
for r in rows:
    sol=[]
    for a,b in product(range(2),repeat=2):
        low=[a];high=[b]
        for i in range(10):
            low.append(int(r[9-i]+low[-1]>=10))
            high.append(int(r[i]+high[-1]>=10))
        if low[-1]==a and high[-1]==b:
            sol.append([(q,low[9-j],high[j],low[10-j],high[j+1]) for j,q in enumerate(r)])
    assert len(sol)==1
    P.append(sol[0])
ALL=(1<<len(Z))-1
Q=[sum(1<<i for i,z in enumerate(Z) if z[0]==q) for q in range(19)]
F=[(i,j) for i,x in enumerate(Z) for j,y in enumerate(Z) if f(x)==y[0]]
A=[(i,j) for i,x in enumerate(Z) for j,y in enumerate(Z) if x[3]==y[1] and x[2]==y[4]]
G=[(i,j,g(y,x)) for i,j in A for x,y in [(Z[i],Z[j])] if 0<=g(y,x)<=18]
def test(depth,offset,headphase=0):
    W=depth+4;D=[ALL]*(W*T);cs=[];inc=[[] for _ in D]
    def ix(x,t):return x*T+t%T
    C=[(17,5,0),(17,6,11),(17,8,17),(17,13,14)]
    for t in range(T):
        if t%2==0:
            for x,q in enumerate(C[(t//2+headphase)%4]):D[ix(x,t)] &=Q[q]
        D[ix(0,t)] &=sum(1<<i for i,z in enumerate(Z) if z[1]==0 and z[4]==(t%2==0) and z[0]==(17 if t%2==0 else 8))
        D[ix(W-1,t)]=1<<Z.index(P[t%4][(offset+(t+1)//4)%10])
    def add(vs,typ):
        k=len(cs);cs.append((vs,typ))
        for v in vs:inc[v].append(k)
    for x in range(W):
        for t in range(T):
            if t%2:add((ix(x,t),ix(x,t+1)),'F')
            elif x>0:add((ix(x-1,t),ix(x,t),ix(x,t+1)),'G')
            if x>0 and t%2:add((ix(x-1,t),ix(x,t)),'A')
    queue=deque(range(len(cs)));queued=set(queue);cnt=0
    while queue:
        k=queue.popleft();queued.remove(k);vs,typ=cs[k];cnt+=1
        old=[D[v] for v in vs];new=[0]*len(vs)
        if typ=='G':
            a,b,c=old
            for i,j,q in G:
                if a>>i&1 and b>>j&1 and c&Q[q]:
                    new[0]|=1<<i;new[1]|=1<<j;new[2]|=c&Q[q]
        else:
            a,b=old
            for i,j in F if typ=='F' else A:
                if a>>i&1 and b>>j&1:new[0]|=1<<i;new[1]|=1<<j
        for v,o,n in zip(vs,old,new):
            if n==0:return False,cnt
            if n!=o:
                D[v]=n
                for k2 in inc[v]:
                    if k2!=k and k2 not in queued:queue.append(k2);queued.add(k2)
    return True,sum(d.bit_count() for d in D)
if __name__=='__main__':
    import sys
    for d in range(int(sys.argv[1]),int(sys.argv[2])+1):
        out=[test(d,j,h) for j in range(10) for h in range(4)]
        print(d,sum(a for a,b in out),max(b for a,b in out),flush=True)
        if d<=6:assert not any(a for a,b in out)
