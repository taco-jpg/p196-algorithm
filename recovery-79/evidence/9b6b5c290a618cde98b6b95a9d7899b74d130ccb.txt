"""Exact GF prefix elimination and moving-center carry graph.
Paper-level projection, executable finite certificates; no Lean receipt or existence claim.
"""
from itertools import product
from math import gcd, lcm

def transition(q,b,G):
    u=[0]
    for x in q:u.append(int(x+u[-1]>=10))
    v=[b]
    for x in reversed(q):v.append(int(x+v[-1]>=10))
    v=v[::-1]
    if v[0]!=G:return None
    if G:
        y=[1+q[0]%10]+[q[i]-10*u[i+1]+v[i]+q[i-1]-10*v[i-1]+u[i] for i in range(1,len(q))]
    else:y=[2*x+u[i]+v[i+1]-10*(u[i+1]+v[i]) for i,x in enumerate(q)]
    return tuple(y) if all(0<=x<=18 for x in y) and y[0]>0 else None

def prefix_certificate():
    V=list(product(range(1,19),range(19),range(19)));A={}
    for q in V:
        out=set()
        for b in (0,1):
            p=transition(q,b,True)
            if p is not None:
                for c in (0,1):
                    r=transition(p,c,False)
                    if r is not None:out.add(r)
        A[q]=out
    live=set(V);counts=[len(live)]
    while True:
        n={q for q in live if A[q]&live}
        if n==live:break
        live=n;counts.append(len(live))
    assert counts==[6498,2926,1444,722,361,292,221,138,99,83,71,63,61]
    assert sum(len(A[q]&live) for q in live)==81
    C=[(17,5,0),(17,6,11),(17,8,17),(17,13,14)]
    assert all(A[q]&live=={C[(i+1)%4]} for i,q in enumerate(C))
    rest=live-set(C);counts=[len(rest)]
    while rest:
        n={q for q in rest if A[q]&rest};assert n!=rest
        rest=n;counts.append(len(rest))
    assert counts==[57,47,37,27,20,11,7,2,0]
    print('PASS exact infinite GF prefix funnel: unique terminal four-macro cycle')

# z=(q,a,b,u,v): coefficient, outer low input, inner high input,
# low and high outgoing carries.
def z(q,a,b):return q,a,b,int(q+a>=10),int(q+b>=10)
def f(Z):q,a,b,u,v=Z;return 2*q+a+b-10*(u+v)
def g(inner,outer):
    q,a,b,u,v=inner;p,d,e,w,x=outer
    return q-10*u+v+p-10*x+w

def roots():
    out=set()
    for q0,q1 in product(range(19),repeat=2):
        for a0,a1,a2,a3 in product(range(2),repeat=4):
            u0=int(q0+a0>=10);Z0=z(q0,a0,u0)
            c1=2*(q0+u0-10*Z0[4]);assert 0<=c1<=18
            u1=int(q1+a1>=10);C1=z(c1,u1,u1);Z1=z(q1,a1,C1[3]);q2=f(Z1);c2=f(C1)
            if not 0<=q2<=18:continue
            u2=int(q2+a2>=10);C2=z(c2,u2,u2);Z2=z(q2,a2,C2[3]);q3=g(C2,Z2)
            if not 0<=q3<=18:continue
            u3=int(q3+a3>=10);Z3=z(q3,a3,u3)
            if f(Z3)==q0:out.add((Z0,Z1,Z2,Z3))
    return sorted(out)

def expand(inner):
    I0,I1,I2,I3=inner
    opts=[]
    for I in inner:
        opts.append([Z for q in range(19) for a in range(2) if (Z:=z(q,a,I[4]))[3]==I[1]])
    out=[]
    for O0 in opts[0]:
        if g(I0,O0)!=I1[0]:continue
        for O1 in opts[1]:
            q2=f(O1)
            for O2 in opts[2]:
                if O2[0]!=q2:continue
                q3=g(I2,O2)
                for O3 in opts[3]:
                    if O3[0]==q3 and f(O3)==O0[0]:out.append((O0,O1,O2,O3))
    return out

def center_graph():
    P=roots();n=len(P);H={p:i for i,p in enumerate(P)};E=[]
    for x in P:
        ns=[]
        for y in expand(x):
            if y not in H:H[y]=len(P);P.append(y)
            ns.append(H[y])
        E.append(ns)
    assert n==308 and len(P)==1954 and sum(map(len,E))==2470
    return P,E,n

ROOT=95
C=[380,624,897,1279,990,471,687,986,1346,893]
def val(row):return sum(x*10**i for i,x in enumerate(row))
def center_certificate():
    P,E,n=center_graph();assert ROOT<n
    assert C[0] in E[ROOT] and all(b in E[a] for a,b in zip(C,C[1:]+C[:1]))
    rows=[[P[i][t][0] for i in C] for t in range(4)]
    assert rows==[[18,9,2,9,18,0,9,16,9,0],[8,12,12,8,9,10,6,6,10,9],[18,5,5,18,9,0,13,13,0,9],[8,14,10,14,8,10,4,8,4,10]]
    D=lcm(99,99999)
    for r in rows:
        assert sum(r)==90 and all(r[i]+r[i+5]==18 for i in range(5))
        assert val(r)%D==val(r[::-1])%D==0
    for x in ([9,4,0,4,9,0,5,9,5,0],[9,3,0,5,9,0,6,9,4,0]):
        y=[q-d for q,d in zip(rows[0],x)]
        assert all(0<=d<=9 for d in y)
        for w in (x,y):assert val(w)%D==val(w[::-1])%D==0
    assert (10**10-1)//D==9091
    print('PASS exact center-outward graph 308 roots, 1954 vertices, 2470 edges; length-10 traveling tile, rank-neutral charge')
    return P

def replay(P):
    from temporal_cap_certificate import graph,PATHS,CYCLES,seed,folded,ports
    S,_=graph()
    for k in (10,15,20):
        ids=[ROOT]+C*k
        left=[S[i][0][0] for i in PATHS[0]+CYCLES[0]*8]+[P[i][0][0] for i in ids[::-1]]
        N=seed(left,None)
        for t in range(41):
            s=str(N);q=folded(s);u,v=ports(q);h=len(q)//2;p=t%4
            assert len(s)==2*len(left)+(t+1)//2
            assert s!=s[::-1] and u[0]==v[-1]==0
            for j,i in enumerate(ids[:41],1):
                a=h-j
                assert (q[a],u[a],v[a+1],u[a+1],v[a])==P[i][p]
            if p in (1,2):assert q[h]==(10 if p==1 else 2)
            if t<40:N+=int(s[::-1])
        print('PASS',k,'center stock copies; 41 columns, 41 physical phases; final width',len(s))

if __name__=='__main__':
    prefix_certificate()
    replay(center_certificate())
