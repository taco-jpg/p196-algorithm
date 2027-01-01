"""Exact local Opp9 -> robust p3 seam, variable F/G, collar width <= 2.
Python 3 + networkx. The finite graph is not a Lean proof.
"""
from itertools import permutations, product
from collections import Counter
import networkx as nx
R=sorted({p for a in range(9) for p in permutations((a,9,18-a))})

def step(q,l,h,g,pending):
    a=[]; b=[0]*len(q)
    for x in q:
        l,v=divmod(x+l,10); a.append(v)
    for i in range(len(q)-1,-1,-1):
        h,b[i]=divmod(q[i]+h,10)
    return tuple(x+y for x,y in zip(a,([pending]+b[:-1]) if g else b)),h

def ring(q,g):
    return step(q*5,0,0,g,0)[0][6:9]

def junction(C,r,g):
    q=C+tuple(r[i%3] for i in range(len(C),len(C)+18))
    e=int(q[0]<9); assert q[0]!=9
    y,h=step(q,e,0,g,9*e); assert h==1-e
    b=ring(r,g)
    assert b in R
    assert all(y[i]==b[i%3] for i in range(len(C)+4,len(C)+12))
    d=next(i for i,x in enumerate(y) if x!=9)
    z=tuple(y[i] for i in range(d,len(C)+12)); b=b[d%3:]+b[:d%3]
    k=max((i+1 for i,x in enumerate(z) if x!=b[i%3]),default=0)
    return (z[:k],b),d,e

def physical_control(C,r,g,ans,odd):
    # Exact physical head chooses g. Last head coefficient forces the low port e.
    (Cp,rp),d,e=ans
    q=(2+10*g,2+10*e)+(9,)*5+C+tuple(r[i%3] for i in range(len(C),len(C)+30))
    left=''.join(str(min(v,9)) for v in q)
    right=''.join(str(v-min(v,9)) for v in q[::-1])
    digits=left+('4' if odd else '')+right
    n=int(digits); s=str(n+int(digits[::-1]))
    assert len(s)-len(digits)==g
    y=tuple(int(a)+int(b) for a,b in zip(s[:len(s)//2],s[::-1]))
    assert all(y[i]==9 for i in range(4,7+d))
    assert y[7+d:7+d+len(Cp)]==Cp
    for i in range(len(Cp),len(Cp)+9): assert y[7+d+i]==rp[i%3]

def run(maxk,controls=False):
    states=[(C,r) for r in R for k in range(maxk+1) for C in product(range(19),repeat=k) if (C or r)[0]!=9 and (not C or C[-1]!=r[(k-1)%3])]
    idx={s:i for i,s in enumerate(states)}; edges={}; G=nx.DiGraph(); G.add_nodes_from(range(len(states))); checks=0
    for i,(C,r) in enumerate(states):
        for g in (0,1):
            ans=junction(C,r,g); t,d,e=ans
            if controls:
                for odd in (False,True): physical_control(C,r,g,ans,odd); checks+=1
            if t not in idx: continue
            j=idx[t]; assert (i,j) not in edges
            edges[i,j]=(g,d,e); G.add_edge(i,j)
    comps=[s for s in nx.strongly_connected_components(G) if len(s)>1 or any(G.has_edge(i,i) for i in s)]
    summaries=[]
    for s in comps:
        for cyc in nx.simple_cycles(G.subgraph(s)):
            es=[edges[i,j] for i,j in zip(cyc,cyc[1:]+cyc[:1])]
            growth=sum(e[0] for e in es); drift=sum(e[1] for e in es)
            assert drift==2*growth
            summaries.append((len(cyc),growth,drift))
    counts=Counter(summaries)
    assert (len(states),len(edges),len(comps))==({0:(36,54,2),1:(972,574,3),2:(18468,10710,6)}[maxk])
    assert counts==Counter({0:{(10,0,0):2},1:{(10,0,0):3,(11,1,2):2,(12,2,4):1},2:{(10,0,0):6,(11,1,2):2,(12,2,4):1}}[maxk])
    print('width',maxk,'states',len(states),'edges',len(edges),'cyclic SCCs',len(comps),'cycle counts',sorted(counts.items()),'integer controls',checks)

if __name__=='__main__':
    for k in (0,1,2): run(k,controls=(k==2))
    for q in ((4,9,14),(14,9,4)):
        (s,d,e)=junction((),q,1); assert d==0
        (t,d2,e2)=junction(*s,0); assert d2==2
        assert t==junction((),q,0)[0]
    print('exact GF/F replacement at both complementary profiles')

def head_constraint(maxk):
    # Product with two necessary constraints on the actual clock. A physical
    # head is positive and its incoming high bit selects F/G; no free local clock.
    from collections import deque
    states=[(C,r) for r in R for k in range(maxk+1) for C in product(range(19),repeat=k) if (C or r)[0]!=9 and (not C or C[-1]!=r[(k-1)%3])]
    idx={s:i for i,s in enumerate(states)}; N=len(states); es=[]
    for i,(C,r) in enumerate(states):
        for g in (0,1):
            t,d,e=junction(C,r,g)
            if t in idx: es.append((i,idx[t],g))
    for mode in ('flat4','head'):
        M=5 if mode=='flat4' else 18
        out=[[] for _ in range(N*M)]; indeg=[0]*(N*M)
        for i,j,g in es:
            for a in range(M):
                if mode=='flat4': bs=[0] if g else ([a+1] if a<4 else [])
                else:
                    q=a+1
                    bs=sorted({(q%10+1 if g else 2*q+h)-1 for h in (0,1) if (q+h)//10==g})
                for b in bs:
                    assert 0<=b<M
                    out[i*M+a].append(j*M+b); indeg[j*M+b]+=1
        queue=deque(i for i,d in enumerate(indeg) if d==0); dist=[0]*(N*M); ct=0
        while queue:
            i=queue.popleft(); ct+=1
            for j in out[i]:
                dist[j]=max(dist[j],dist[i]+1); indeg[j]-=1
                if indeg[j]==0: queue.append(j)
        assert ct==N*M
        expected={0:(9,8),1:(15,13),2:(19,16)}[maxk][mode=='head']
        assert max(dist)==expected
        print(maxk,mode,'states',N*M,'edges',sum(map(len,out)),'topo',ct,'max',max(dist))

if __name__=='__main__':
    for k in (0,1,2): head_constraint(k)
