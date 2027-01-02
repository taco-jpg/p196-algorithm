"""Exact affine run-stock transport across physical decimal reverse-and-add.
Python 3; exact integer feasibility, no external dependencies.
"""
from itertools import groupby
from random import Random
from collections import defaultdict, Counter
import sys

def full(h,c):return h+(() if c is None else (c,))+h[::-1]
def split(q):return q[:len(q)//2],q[len(q)//2] if len(q)%2 else None

def normalize(q):
    cs=[0]; d=[]
    for x in q:
        b,y=divmod(x+cs[-1],10);cs.append(b);d.append(y)
    if cs[-1]:d.append(1)
    return tuple(d),cs

def step(q):
    d,cs=normalize(q)
    return tuple(x+y for x,y in zip(d,d[::-1])),cs

def safe(q):return bool(q and q[0] and any(x>=10 for x in q) and any(x not in (0,11) for x in q))

def runs(q,threshold=3):
    h,c=split(q);r=[];i=0
    for a,xs in groupby(h):
        n=len(tuple(xs));r.append((i,i+n,a,n>=threshold));i+=n
    return r,c

def key(q,threshold=3):
    r,c=runs(q,threshold);return tuple((a,0 if e else j-i) for i,j,a,e in r),c

def inflate(q,extra,threshold=3):
    r,c=runs(q,threshold);k=iter(extra);h=tuple(a for i,j,a,e in r for _ in range(j-i+(next(k) if e else 0)))
    assert next(k,None) is None
    return full(h,c)

def edge(q,threshold=3):
    """Return actual successor and exact elastic-coordinate map, or None map.
    Every source elastic run must be transported; output elastic runs may be born.
    """
    Q,cs=step(q);g=cs[-1];n=len(q);r,c=runs(q,threshold);R,C=runs(Q,threshold)
    if not safe(q) or not safe(Q):return Q,None
    S=[(i,j,a) for i,j,a,e in r if e];T=[(i,j,a) for i,j,a,e in R if e]
    targets=[]
    for i,j,a in S:
        found=None
        for k in range(i+1,j):
            h=n+g-k;l,b=cs[k],cs[h]
            if (a+l)//10!=l or (a+b)//10!=b:continue
            if g and q[n-k]!=a:continue
            y=2*a-9*(l+b)
            for t,(u,v,w) in enumerate(T):
                if u<=k<=v and y==w:
                    found=t;break
            if found is not None:break
        if found is None:return Q,None
        targets.append(found)
    A=tuple(j-i for i,j,a in S);B=tuple(j-i for i,j,a in T)
    return Q,(A,B,tuple(targets))

def apply(e,v):
    A,B,M=e
    if len(v)!=len(A) or any(x<a for x,a in zip(v,A)):return None
    w=list(B)
    for x,a,j in zip(v,A,M):w[j]+=x-a
    return tuple(w)

def realize(q,v,threshold):
    r,_=runs(q,threshold);A=tuple(j-i for i,j,a,e in r if e)
    return inflate(q,tuple(x-a for x,a in zip(v,A)),threshold)

def check_edge(q,Q,e,extra,threshold):
    A,B,M=e;v=tuple(a+x for a,x in zip(A,extra));w=apply(e,v)
    x=realize(q,v,threshold);y=realize(Q,w,threshold)
    assert step(x)[0]==y
    digits,_=normalize(x);n=int(''.join(map(str,digits[::-1])))
    assert n!=int(str(n)[::-1]);m=n+int(str(n)[::-1]);d,_=normalize(y)
    assert m==int(''.join(map(str,d[::-1])))

# Known exact P53 split source, copied from P53NeutralSplitRelay.lean shape0.
A=(2,11,1,1,11,17,14,3,9,3,0,0,12,13,16,4,9,6,6,4,6,4,8,14,12,18,14,0,12,11,0,16,14,12,7,4,2,0,0,12,3,11,11,3,6,6,14,12,14,12,12,11,14)
B=(4,7,6,6,4,6,4,12,12,15,7,7,15,6,18,18,16,14,11,6,4,2,18,7,6,18,4,0,6,4,10,14,12,14,12,12,9,14,2,5,6,18,18,15,9,15,4,1,7,17,17,7,16)
C=(16,7,17,17,7,1,4,15,9,15,18,18,6,5,2,14,9,12,12,14,12,14,10,4,6,0,4,18,6,7,18,2,4,6,11,14,16,18,18,6,15,7,7,15,12,12,4,6,4,6,6,7,4)
D=(15,0,6,11,6,7,9,16,11,0,10,0,0,7,1,10,1,16,10,11,15,11,10,14,10,13,11,15,14,10,15,16,1,15,14,11,8,9,15,6,6,11,6,1,6,6,9,13,4,10,17,14)
E=(0,16,6,10,14,7,5,15,10,0,5,10,1,4,15,4,11,16,1,5,10,15,6,8,2,0,11,4,1,0,1,5,0,15,14,6,10,4,16,16,1,11,5,0,7,6,5,5,10,13,1,12)
def p53(v):
    a,b,c,d,e=v;return full(A+(9,)*a+B+(18,)*b+C+(9,)*c+D+(9,)*d+E+(9,)*e+(4,7),None)

def trial(R,i):
    if i%4==0:return p53(tuple(R.randrange(5,26) for _ in range(5)))
    n=R.randrange(2,22);h=[]
    for j in range(n):
        a=R.randrange(1 if j==0 else 0,19)
        h.extend([a]*R.choice((1,1,1,2,3,5,8,12)))
    return full(tuple(h),R.choice((None,*range(0,19,2))))

def find_cycle(E):
    # Find directed cycles using DFS; returned cycle is a concrete edge list.
    state={};parent={};ncycles=0
    for root in E:
        if root in state:continue
        state[root]=1;stack=[(root,iter(E[root]))]
        while stack:
            u,it=stack[-1]
            try:v,e=next(it)
            except StopIteration:state[u]=2;stack.pop();continue
            if state.get(v)==1:
                path=[(u,v,e)];w=u
                while w!=v:
                    w,ee=parent[w];path.append(ee)
                yield path[::-1]
            elif v not in state:
                parent[v]=(u,(u,v,e));state[v]=1;stack.append((v,iter(E.get(v,()))))

def selfcover(path):
    # Exact integer solution. Each original variable follows one destination;
    # the affine constant and all guard subsets are propagated without relaxation.
    n=len(path[0][0])
    if not n:return None
    groups=[{i} for i in range(n)];b=[0]*n;guards=[]
    for A,B,M in path:
        assert len(A)==len(groups)
        guards.extend((set(g),a-c) for g,a,c in zip(groups,A,b))
        G=[set() for _ in B];z=list(B)
        for i,j in enumerate(M):G[j]|=groups[i];z[j]+=b[i]-A[i]
        groups,b=G,z
    assert len(groups)==n and sum(map(len,groups))==n
    if sum(b)<=0:return None
    f=[None]*n
    for j,G in enumerate(groups):
        for i in G:f[i]=j
    pred=[set() for _ in range(n)]
    for i,j in enumerate(f):pred[j].add(i)
    # Remove predecessor-tree nodes in leaf order, taking their maximum
    # permissible stock. These choices maximize every remaining guard.
    from collections import deque
    degree=list(map(len,pred));Q=deque(i for i,d in enumerate(degree) if not d)
    U=[None]*n;w=b[:]
    while Q:
        i=Q.popleft();U[i]=w[i]
        if U[i]<0:return None
        j=f[i];w[j]+=U[i];degree[j]-=1
        if degree[j]==0:Q.append(j)
    # Remaining nodes are disjoint directed cycles. Set offsets around each
    # cycle, then add a common K (all offsets and guards become nonnegative).
    cyclic={i for i in range(n) if U[i] is None};seen=set();off=[0]*n
    for r in sorted(cyclic):
        if r in seen:continue
        seen.add(r);j=f[r];i=r
        while j!=r:
            seen.add(j);off[j]=off[i]+w[j];i,j=j,f[j]
        if off[i]+w[r]<0:return None
    K=max([0]+[-off[i] for i in cyclic])
    for G,a in guards:
        C=G&cyclic;base=sum(off[i] if i in C else U[i] for i in G)
        if C:K=max(K,(a-base+len(C)-1)//len(C))
        elif base<a:return None
    v=tuple(K+off[i] if i in cyclic else U[i] for i in range(n));z=v
    for e in path:
        z=apply(e,z)
        assert z is not None
    assert all(a<=c for a,c in zip(v,z)) and any(a<c for a,c in zip(v,z))
    return v

def fromkey(key,v):
    r,c=key;it=iter(v);h=tuple(a for a,n in r for _ in range(n if n else next(it)))
    assert next(it,None) is None
    return full(h,c)

def check_cycle(path,v,threshold):
    initial=v
    for a,b,e in path:
        q=fromkey(a,e[0]);Q=fromkey(b,e[1]);QQ,ee=edge(q,threshold)
        assert QQ==Q and ee==e
        check_edge(q,Q,e,tuple(x-y for x,y in zip(v,e[0])),threshold)
        v=apply(e,v)
    assert path[0][0]==path[-1][1] and all(x<=y for x,y in zip(initial,v))
    d,_=normalize(fromkey(path[0][0],initial));print('candidate finite seed',int(''.join(map(str,d[::-1]))))

def run(trials=500,horizon=180,threshold=4):
    R=Random(196);E=defaultdict(set);stats=Counter();seen=set();cross=0
    for i in range(trials):
        q=trial(R,i)
        for t in range(horizon):
            if not safe(q):break
            Q,e=edge(q,threshold);stats['rows']+=1
            if e:
                stats['elastic_edges']+=1
                a,b=key(q,threshold),key(Q,threshold)
                if a in seen:stats['reused_source_shapes']+=1
                seen.add(a)
                if len(e[0]) and len(e[1]):
                    E[a].add((b,e));stats['nonempty_edges']+=1
                if stats['elastic_edges']%11==0 or i<4:
                    check_edge(q,Q,e,tuple(R.randrange(0,12) for _ in e[0]),threshold);stats['integer_controls']+=1
                if len(set(e[2]))<len(e[2]):stats['merger_edges']+=1
                if len(e[1])>len(set(e[2])):stats['birth_edges']+=1
            q=Q
    print('stats',dict(stats),'source shapes',len(E),'unique edges',sum(map(len,E.values())),flush=True)
    cyc=0
    for path in find_cycle(E):
        cyc+=1;v=selfcover([e for a,b,e in path])
        if v:
            check_cycle(path,v,threshold)
            print('SELF-COVER CERTIFICATE',v,path,flush=True);break
    print('DFS backedge cycles tested',cyc,flush=True)

if __name__=='__main__':run(*map(int,sys.argv[1:]))
