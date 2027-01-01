#!/usr/bin/env python3
"""Exact inverse GFFF for GF-erasing decorated neutral source. Scoped cofinal ancestor, not recurrence."""
from collections import deque,defaultdict
import json
A=[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12]
M=[4,4,14,14]
# State = (G source cut 20*l+10*h+d, F1,F2,F3 cuts 2*l+h, safety mask).
F=[[[] for _ in range(19)] for _ in range(4)]
G=[[[] for _ in range(19)] for _ in range(40)]
for p in range(4):
    l,h=divmod(p,2)
    for q in range(19):
        for H in range(2):
            if (q+H)//10!=h:continue
            L=(q+l)//10;a=(q+H)%10;b=(q+l)%10
            F[p][a+b].append((q,2*L+H,a!=b))
for p in range(40):
    l,p0=divmod(p,20);h,d=divmod(p0,10)
    for q in range(19):
        for H in range(2):
            if (q+H)//10!=h:continue
            L=(q+l)//10;a=(q+H)%10;b=(q+l)%10
            G[p][d+b].append((q,20*L+10*H+a,d!=b))
cache={}
def edges(S,x):
    key=S,x
    if key not in cache:
        p,a,b,c,m=S;V=[]
        for q3,c1,k3 in F[c][x]:
            for q2,b1,k2 in F[b][q3]:
                for q1,a1,k1 in F[a][q2]:
                    for q0,p1,k0 in G[p][q1]:
                        mask=m|k0|(k1<<1)|(k2<<2)|(k3<<3)
                        V.append(((p1,a1,b1,c1,mask),(q0,q1,q2,q3,x)))
        cache[key]=V
    return cache[key]
def terminal(S):
    p,a,b,c,mask=S
    if mask!=15:return None
    l,p0=divmod(p,20);h,d=divmod(p0,10)
    if l!=h:return None
    C=[None,2*d]
    for f in (a,b,c):
        L,H=divmod(f,2)
        if (C[-1]+L)//10!=H:return None
        C.append(2*((C[-1]+L)%10))
    return C if C[-1]==4 else None
def prefix():
    P={(11,0,0,0,0):[]}
    for i,x in enumerate(A):
        Q={}
        for p,path in P.items():
            for s,e in edges(p,x):
                if i==0 and any(q==0 for q in e):continue
                Q.setdefault(s,path+[e])
        P=Q
    return P
def forward(q,c):
    m=len(q);l=[0];h=[0]*(m+1)
    for x in q:l.append((x+l[-1])//10)
    h[m]=l[m] if c is None else (c+l[m])//10
    for i in reversed(range(m)):h[i]=(q[i]+h[i+1])//10
    g=h[0];a=[(x+h[i+1])%10 for i,x in enumerate(q)];b=[(x+l[i])%10 for i,x in enumerate(q)]
    d=[g]+a;Q=[b[i]+(d[i] if g else a[i]) for i in range(m)]
    if g:
        if c is None:C=2*d[m]
        else:Q.append(d[m]+(c+l[m])%10);C=None
    else:C=None if c is None else 2*((c+l[m])%10)
    return Q,C,g
def literal(E,C):
    W=[list(col) for col in zip(*E)]
    q=W[0];L=[max(0,x-9) for x in q];R=[x-y for x,y in zip(q,L)]
    assert L[0]>0
    n=int(''.join(map(str,L))+''.join(map(str,reversed(R))))
    for t in range(5):
        s=str(n);m=len(s)//2;q=[int(s[i])+int(s[-1-i]) for i in range(m)]
        c=None if len(s)%2==0 else 2*int(s[m])
        assert q==W[t] and c==C[t] and n!=int(s[::-1]),(t,q,c)
        if t<4:
            Q,D,g=forward(q,c);assert [Q,D,g]==[W[t+1],C[t+1],[1,0,0,0][t]]
            n+=int(s[::-1])
    return W,n

# 9^>=2 (4 9+ 14 9+)^* with at least two final nine cells;
# between completed marker pairs one nine is sufficient.
DFA={0:((9,1),),1:((9,2),),2:((9,2),(4,3)),3:((9,4),),4:((9,4),(14,5)),5:((9,6),),6:((9,2),(4,3))}
MAXV=100000;MAXE=2000000;MAXWORK=20000000
class Cap(Exception):pass
def advance(s,word):
    P={s:[]}
    for x in word:
        Q={}
        for p,path in P.items():
            for w,e in edges(p,x):Q.setdefault(w,path+[e])
        P=Q
    return P
def graph(P):
    roots=[(0,s,0) for s in P]
    ID={v:i for i,v in enumerate(roots)};V=roots[:];E=[[] for _ in V];R=[[] for _ in V];parent=[None]*len(V)
    count=0;work=0;i=0
    def add(v,L,k):
        nonlocal count,work
        work+=1
        if work>MAXWORK:raise Cap('work')
        if v not in ID:
            if len(V)>=MAXV:raise Cap('vertices')
            ID[v]=len(V);V.append(v);E.append([]);R.append([]);parent.append((i,L,k))
        j=ID[v]
        if count>=MAXE:raise Cap('edges')
        E[i].append((j,L,k));R[j].append((i,L,k));count+=1
    try:
        while i<len(V):
            stage,s,d=V[i]
            for x,e0 in DFA[d]:
                for w,e in edges(s,x):add((stage,w,e0),[e],False)
            if stage==0 and d==2:
                for w,L in advance(s,M).items():add((1,w,0),L,True)
            i+=1
    except Cap as e:
        print(json.dumps({'status':'UNKNOWN graph cap','reason':str(e),'V':len(V),'E':count,'expanded':i,'work':work}))
        return None
    return V,E,R,parent,len(roots),count,work
def scc(E,R):
    n=len(E);seen=set();order=[]
    for i in range(n):
        if i in seen:continue
        seen.add(i);stack=[(i,0)]
        while stack:
            v,k=stack[-1]
            if k==len(E[v]):
                stack.pop();order.append(v);continue
            stack[-1]=(v,k+1);w=E[v][k][0]
            if w not in seen:seen.add(w);stack.append((w,0))
    C=[-1]*n;groups=[]
    for v in reversed(order):
        if C[v]!=-1:continue
        g=len(groups);stack=[v];C[v]=g;group=[]
        while stack:
            x=stack.pop();group.append(x)
            for y,_,_ in R[x]:
                if C[y]==-1:C[y]=g;stack.append(y)
        groups.append(group)
    cyclic=set()
    for g in groups:
        if len(g)>1 or any(w==g[0] for w,_,_ in E[g[0]]):cyclic.update(g)
    return C,cyclic
def reverse_reach(R,seeds):
    P={v:None for v in seeds};todo=deque(seeds)
    while todo:
        v=todo.popleft()
        for w,L,k in R[v]:
            if w not in P:P[w]=(v,L,k);todo.append(w)
    return P
def follow(start,p):
    v=start;L=[]
    while p[v] is not None:
        w,e,k=p[v];L.append((e,k));v=w
    return v,L
def getloop(v,E,C):
    prev={v:None};todo=deque([v])
    while todo:
        x=todo.popleft()
        for w,e,k in E[x]:
            if C[w]!=C[v]:continue
            assert not k
            if w==v:
                path=[e];y=x
                while prev[y] is not None:
                    z,L=prev[y];path.append(L);y=z
                return [a for L in reversed(path) for a in L]
            if w not in prev:prev[w]=(x,e);todo.append(w)
    raise AssertionError('cycle')
def decorated(s):
    d=0
    for x in s:
        q=dict(DFA[d]);assert x in q
        d=q[x]
    assert d==2
def verify(E,C,u,v):
    import short_neutral_dual as B
    W,n=literal(E,C)
    target=W[-1]
    assert target[:len(A)]==A and target[len(A)+u:len(A)+u+4]==M
    left=target[len(A):len(A)+u];right=target[len(A)+u+4:]
    assert len(right)==v
    decorated(left);decorated(right)
    q,c=target,C[-1]
    for i,g in enumerate([1,0,0],1):
        q,c,g0=forward(q,c);assert g==g0
        n+=int(str(n)[::-1]);assert n!=int(str(n)[::-1])
        s=str(n);m=len(s)//2
        assert q==[int(s[j])+int(s[-1-j]) for j in range(m)] and c==(2*int(s[m]) if len(s)%2 else None)
        if i>=2:assert (q,c)==B.expected(i,u,v)
    return W
def main():
    # First verify explicit paired markers in both pumped stocks against the birth.
    import short_neutral_dual as B
    q,c=B.expected(0,10,10)
    for i in (54,68):q[i]=4
    for i in (57,71):q[i]=14
    assert all(q[i]==9 for i in (51,52,59,60,65,66,73,74))
    n=B.canonical(q,c)
    for i,g in enumerate([1,0,0],1):
        q,c,g0=forward(q,c);n+=int(str(n)[::-1])
        assert g0==g and B.folded(n)==(q,c) and n!=int(str(n)[::-1])
        if i>=2:assert (q,c)==B.expected(i,10,10)
    P=prefix();result=graph(P)
    if result is None:return
    V,E,R,parent,nroots,count,work=result
    C,cyclic=scc(E,R)
    T={i:terminal(s) for i,(stage,s,d) in enumerate(V) if stage==1 and d==2 and terminal(s) is not None}
    good=reverse_reach(R,list(T))
    rc=[i for i in cyclic if V[i][0]==1 and i in good]
    pre=reverse_reach(R,rc)
    lc=[i for i in cyclic if V[i][0]==0 and i in pre]
    stats={'V':len(V),'E':count,'work':work,'prefix':len(P),'terminals':len(T),'cyclic_left':sum(V[i][0]==0 for i in cyclic),'cyclic_right':sum(V[i][0]==1 for i in cyclic),'live_right_cycles':len(rc),'live_left_cycles':len(lc)}
    if not lc:
        print(json.dumps({'status':'complete no cofinal decorated GFFF ancestry',**stats}));return
    l=lc[0];r,bridge=follow(l,pre);z,end=follow(r,good)
    assert V[l][0]==0 and V[r][0]==1 and z in T
    path=[];x=l
    while parent[x] is not None:
        y,L,k=parent[x];assert not k;path.append((L,k));x=y
    path.reverse();prefixlabels=P[V[x][1]]
    preL=prefixlabels+[e for L,k in path for e in L]
    bridgeL=[e for L,k in bridge for e in L];endL=[e for L,k in end for e in L]
    # exactly one collar transition on bridge.
    assert sum(k for _,k in bridge)==1
    u0=len(preL)-len(A)
    for L,k in bridge:
        if k:break
        u0+=len(L)
    E0=preL+bridgeL+endL;v0=len(E0)-len(A)-u0-4
    ll=getloop(l,E,C);rl=getloop(r,E,C)
    T0=T[z];W=verify(E0,T0,u0,v0)
    for a,b in ((1,0),(0,1),(2,2)):
        EE=preL+ll*a+bridgeL+rl*b+endL
        verify(EE,T0,u0+a*len(ll),v0+b*len(rl))
    print(json.dumps({'status':'cofinal decorated GFFF inverse ancestry',**stats,'centers':T0,'u':u0,'v':v0,'rows':W,'left_cut':len(preL),'right_cut':len(preL)+len(bridgeL),'left_loop':ll,'right_loop':rl,'cut_states':(V[l],V[r],V[z])}))
if __name__=='__main__':main()
