"""Variable-width exterior and center, opposite-nine stock. Python 3.
A growing product cycle is a candidate; reconstruct concrete cycles before claiming existence.
"""
from itertools import product
from collections import deque
import sys

def head_step(a,p):
    # Normalize two halves from their actual incoming carries.
    b=0;lo=[]
    for x in a:b,y=divmod(x+b,10);lo.append(y)
    if b!=p:return
    b=1-p;hi=[]
    for x in reversed(a):b,y=divmod(x+b,10);hi.append(y)
    g=b;hi.reverse()
    if g:
        A=tuple(x+y for x,y in zip(lo+[9*(1-p)], [1]+hi))
    else:A=tuple(x+y for x,y in zip(lo,hi))
    while A and A[-1]==9:A=A[:-1]
    if A and A[0]==0:return
    return A,g

def cap_step(s,g):
    a,c=s;p=int((a[0] if a else c)<9)
    q=a+((c,) if c>=0 else ())+a[::-1];d=[];b=p
    for x in q:b,y=divmod(x+b,10);d.append(y)
    if b!=1-p:return
    if g:d.append(9*p)
    w=len(d)//2;A=tuple(d[i]+d[-1-i] for i in range(w));C=2*d[w] if len(d)%2 else -1
    r=0
    while r<len(A) and A[r]==9:r+=1
    if not A[r:] and C<0:return
    return (A[r:],C),p

def reverse(E):
    R=[[] for _ in E]
    for i,es in enumerate(E):
        for j,g,p in es:R[j].append((i,g,p))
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
    C=scc(E);good={C[i] for i,es in enumerate(E) for j,g,p in es if g and C[i]==C[j]}
    keep=[i for i in range(len(E)) if C[i] in good];J={i:j for j,i in enumerate(keep)}
    return [[(J[j],g,p) for j,g,p in E[i] if C[i]==C[j]] for i in keep],keep

def size(E):return len(E),sum(map(len,E))

def head_graph(H):
    S=[()]+[a for h in range(1,H+1) for a in product(range(19),repeat=h) if a[0] and a[-1]!=9]
    I={s:i for i,s in enumerate(S)};E=[]
    for a in S:
        es=[]
        for p in (0,1):
            z=head_step(a,p)
            if z and z[0] in I:es.append((I[z[0]],z[1],p))
        E.append(es)
    print('head raw',H,size(E),flush=True); E,keep=trim(E);print('head live',H,size(E),flush=True)
    return E,[S[i] for i in keep]

def cap_graph(K):
    S=[(a,c) for k in range(K+1) for a in product(range(19),repeat=k) if not a or a[0]!=9 for c in [-1,*range(0,19,2)] if a or c>=0]
    I={s:i for i,s in enumerate(S)};E=[]
    for s in S:
        es=[]
        for g in (0,1):
            z=cap_step(s,g)
            if z and z[0] in I:es.append((I[z[0]],g,z[1]))
        E.append(es)
    print('cap raw',K,size(E),flush=True);E,keep=trim(E);print('cap live',K,size(E),flush=True)
    return E,[S[i] for i in keep]

def full(a,s,k):
    b,c=s;return a+(9,)*k+b+((c,) if c>=0 else ())+b[::-1]+(9,)*k+a[::-1]

def physical(q):
    b=0;d=[]
    for x in q:b,y=divmod(x+b,10);d.append(y)
    if b:d.append(b)
    return tuple(x+y for x,y in zip(d,d[::-1])),b,int(''.join(map(str,d[::-1])))

def audit(a,s,g,p):
    aa,gg=head_step(a,p);ss,pp=cap_step(s,g);assert gg==g and pp==p
    b,c=s;bb,cc=ss;old=2*len(b)+(c>=0);new=2*len(bb)+(cc>=0);r=(old+g-new)//2
    delta=len(a)-len(aa)+r
    for k in (3,8,15):
        q=full(a,s,k);Q,G,n=physical(q)
        assert G==g and Q==full(aa,ss,k+delta),(a,s,g,p,aa,ss,k,delta,Q)
        assert n!=int(str(n)[::-1])
        # Independent actual decimal arithmetic, not just coefficient refolding.
        m=n+int(str(n)[::-1]);assert m==sum(x*10**i for i,x in enumerate(Q))
    return delta

def run(H,K):
    A,AS=head_graph(H);B,BS=cap_graph(K)
    # All surviving individual cycles are retained. Product edges are deterministic:
    # cap fixes p, head fixes g. A product cycle can be found by functional walking.
    # Index matching current p (from cap) and one outgoing head/cap edge.
    print('cartesian upper',len(A)*len(B),flush=True)
    if len(A)*len(B)>100_000_000:print('product not attempted: limit',flush=True);return
    n=len(B);done=bytearray(len(A)*n);checked=0;mx=0;cyc=0
    for i,es in enumerate(A):
        for j,fs in enumerate(B):
            v=i*n+j
            if done[v]:continue
            path=[];at={};edges=[]
            while not done[v] and v not in at:
                at[v]=len(path);path.append(v);x,y=divmod(v,n)
                matches=[(a*n+b,g,p) for a,g,p in A[x] for b,gg,pp in B[y] if (g,p)==(gg,pp)]
                assert len(matches)<=1
                if not matches:break
                w,g,p=matches[0];edges.append((g,p));v=w;checked+=1
            else:
                if v in at:
                    start=at[v];cycle=path[start:];ee=edges[start:];cyc+=1
                    if any(g for g,p in ee):
                        data=[(AS[z//n],BS[z%n],g,p) for z,(g,p) in zip(cycle,ee)]
                        print('GROWING CYCLE',data,flush=True)
                        print('stock gain',sum(audit(*z) for z in data),flush=True);return
            mx=max(mx,len(path))
            for z in path:done[z]=1
    print('product exhausted',H,K,'edges followed',checked,'longest path',mx,'nongrowing cycles',cyc,flush=True)

if __name__=='__main__':run(*map(int,sys.argv[1:3]))
