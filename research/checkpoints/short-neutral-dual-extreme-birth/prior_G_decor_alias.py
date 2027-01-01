#!/usr/bin/env python3
"""Prescribed prior-G ancestors of the positive decorated-short GFFF source's G-shadow class."""
from collections import deque
import json
import short_neutral_dual as birth
BASE=[10,4,6,4,1,7,9,11,2,9,0,9,6,9,17,4,0,3,0,2,1,1,3,4,2,7,0,0,15,9,0,7,9,15,7,4,6,3,6,9,2,3,2,9,3,9,5,1,1,5,15,9,2,0,9,18,16,9,2,1,11,8,0,3,3,6,3,9,5,4,2,0,3,9,9,0,0,9,0,9]
E=[1,2,9,16,8,16,9,2]
LEFT=53;RIGHT=59
def enc(l,h,d):return 20*l+10*h+d
def dec(p):
    l,r=divmod(p,20);h,d=divmod(r,10);return l,h,d
def zval(p):
    l,h,d=dec(p);return d+l-h
# All physical ordinary G edges at a full cut port p, by emitted q.
GO=[[] for _ in range(40)]
GI=[[[] for _ in range(19)] for _ in range(40)]
for p in range(40):
    l,h,d=dec(p)
    for q in range(19):
        for H in range(2):
            if (q+H)//10!=h:continue
            L=(q+l)//10;b=(q+l)%10;a=(q+H)%10
            p1=enc(L,H,a)
            GO[p].append((q,p1,d+b))
            GI[p][d+b].append((q,p1))
def shadow(q):
    _,P,g=birth.physical(q,None)
    assert g==1
    return [d+l-h for l,h,d in P]
Z=shadow(BASE)
PREF=Z[1:LEFT+1];MID=Z[LEFT+1:RIGHT+1];SUFF=Z[RIGHT+1:]
LOOP=[1,2,-1,7,8,7,10,2]
for a,b in ((1,0),(0,1),(1,1)):
    q=BASE[:LEFT]+E*a+BASE[LEFT:RIGHT]+E*b+BASE[RIGHT:]
    assert shadow(q)==[0]+PREF+LOOP*a+MID+LOOP*b+SUFF
cache={}
def edges(s,z):
    key=s,z
    if key not in cache:
        p,t=s;out=[]
        for x,t1,y in GO[t]:
            if zval(t1)!=z:continue
            for q,p1 in GI[p][x]:out.append(((p1,t1),(q,x)))
        cache[key]=out
    return cache[key]
def advance(P,word):
    for z in word:
        Q={}
        for s,path in P.items():
            for w,e in edges(s,z):Q.setdefault(w,path+[e])
        P=Q
    return P
def finish(s):
    """Suffix last symbol is prior odd-source G extra, with target even matched terminal."""
    T={}
    for (p,t),path in advance({s:[]},SUFF[:-1]).items():
        l,h,d=dec(p)
        for x,t1,_ in GO[t]:
            L,H,_=dec(t1)
            if zval(t1)!=SUFF[-1] or L!=H:continue
            for c in range(0,19,2):
                if (c+l)//10==h and d+(c+l)%10==x:
                    T.setdefault(c,path+[(None,x)])
    return T
def graph(P):
    roots=[(0,s) for s in P];V=roots[:];ID={v:i for i,v in enumerate(V)}
    E=[[]for _ in V];R=[[]for _ in V];parent=[None]*len(V);i=0;count=0
    while i<len(V):
        stage,s=V[i]
        choices=[(stage,w,L,False) for w,L in advance({s:[]},LOOP).items()]
        if stage==0:choices +=[(1,w,L,True)for w,L in advance({s:[]},MID).items()]
        for st,w,L,k in choices:
            v=st,w
            if v not in ID:
                ID[v]=len(V);V.append(v);E.append([]);R.append([]);parent.append((i,L,k))
            j=ID[v];E[i].append((j,L,k));R[j].append((i,L,k));count+=1
        i+=1
    return V,E,R,parent,count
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
        g=len(groups);group=[];stack=[v];C[v]=g
        while stack:
            x=stack.pop();group.append(x)
            for y,_,_ in R[x]:
                if C[y]==-1:C[y]=g;stack.append(y)
        groups.append(group)
    cyclic=set()
    for g in groups:
        if len(g)>1 or any(w==g[0] for w,_,_ in E[g[0]]):cyclic.update(g)
    return C,cyclic
def backward(R,seeds):
    P={v:None for v in seeds};todo=deque(seeds)
    while todo:
        v=todo.popleft()
        for w,L,k in R[v]:
            if w not in P:P[w]=(v,L,k);todo.append(w)
    return P
def follow(v,P):
    L=[]
    while P[v] is not None:
        w,e,k=P[v];L.append((e,k));v=w
    return v,L
def getloop(v,E,C):
    P={v:None};todo=deque([v])
    while todo:
        x=todo.popleft()
        for w,L,k in E[x]:
            if C[w]!=C[v]:continue
            assert not k
            if w==v:
                path=[L];y=x
                while P[y] is not None:
                    z,A=P[y];path.append(A);y=z
                return [e for L in reversed(path) for e in L]
            if w not in P:P[w]=(x,L);todo.append(w)
    raise AssertionError('cycle')
def canonical(q,c):
    L=[];R=[]
    for i,x in enumerate(q):
        b=min(9,x)
        if i==0 and x-b==0:b=x-1
        L.append(x-b);R.append(b)
    return int(''.join(map(str,L))+str(c//2)+''.join(map(str,reversed(R))))
def verify(E0,c,a,b):
    q=[x for x,_ in E0 if x is not None]
    target=[y for _,y in E0]
    assert len(q)+1==len(target)
    orig=BASE[:LEFT]+E*a+BASE[LEFT:RIGHT]+E*b+BASE[RIGHT:]
    assert shadow(target)==shadow(orig)
    n=canonical(q,c);assert birth.folded(n)==(q,c) and n!=birth.reverse(n)
    target0,g0,g=birth.physical(q,c);assert target0==(target,None) and g==1
    n+=birth.reverse(n);assert birth.folded(n)==(target,None) and n!=birth.reverse(n)
    orig_next,_,g=birth.physical(orig,None);assert g==1
    Q,C=target,None
    for i,g_expected in enumerate([1,0,0,0,1,0,0],1):
        target0,_,g=birth.physical(Q,C);Q,C=target0
        n+=birth.reverse(n);assert birth.folded(n)==(Q,C) and n!=birth.reverse(n)
        assert g==g_expected
        if i==1:assert (Q,C)==orig_next
        if i==7:assert (Q,C)==birth.expected(3,2+8*a,23+8*b)
    return q,target
def main():
    # True target G head with z1=1 must have raw q0=10, since q0=1 cannot emit a high carry.
    # Prior true G emitted q0=10=1+(q0 mod10), hence prior q0=9 (only 0..18 candidate with growth).
    # Filter the first physical step BEFORE state deduplication, preserving every valid path.
    P={w:[e] for w,e in edges((11,11),PREF[0]) if e==(9,10)}
    counts=[len(P)]
    for r in PREF[1:]:
        P=advance(P,[r]);counts.append(len(P))
        if not P:break
    if not P:
        print(json.dumps({'status':'complete exact physical prefix empty','prefixCounts':counts,'prefixDeathCut':len(counts),'V':0,'E':0}))
        return
    V,Etab,R,parent,count=graph(P);C,cyc=scc(Etab,R)
    terminals={i:T for i,(stage,s) in enumerate(V) if stage==1 and (T:=finish(s))}
    good=backward(R,list(terminals))
    rc=[i for i in cyc if V[i][0]==1 and i in good];pre=backward(R,rc)
    lc=[i for i in cyc if V[i][0]==0 and i in pre]
    stats={'prefix':len(P),'V':len(V),'E':count,'terminals':len(terminals),'liveRightCycles':len(rc),'liveLeftCycles':len(lc)}
    if not lc:print(json.dumps({'status':'complete no cofinal prior-G aliases',**stats}));return
    l=lc[0];r,bridge=follow(l,pre);z,end=follow(r,good)
    path=[];x=l
    while parent[x] is not None:
        y,L,k=parent[x];assert not k;path.append((L,k));x=y
    path.reverse();prefix=P[V[x][1]]
    preL=prefix+[e for L,k in path for e in L]
    bridgeL=[e for L,k in bridge for e in L];endL=[e for L,k in end for e in L]
    assert sum(k for _,k in bridge)==1
    a0=(len(preL)-len(PREF))//8
    for L,k in bridge:
        if k:break
        a0+=len(L)//8
    c,suffix=next(iter(terminals[z].items()))
    X=preL+bridgeL+endL+suffix
    b0=(len(X)-len(BASE))//8-a0
    ll=getloop(l,Etab,C);rl=getloop(r,Etab,C);assert len(ll)%8==len(rl)%8==0
    q,target=verify(X,c,a0,b0)
    for aa,bb in ((1,0),(0,1),(2,2)):
        verify(preL+ll*aa+bridgeL+rl*bb+endL+suffix,c,a0+aa*len(ll)//8,b0+bb*len(rl)//8)
    print(json.dumps({'status':'cofinal prior-G alias ancestor','a':a0,'b':b0,'center':c,'source':q,'target':target,'leftCut':len(preL),'rightCut':len(preL)+len(bridgeL),'leftLoop':ll,'rightLoop':rl,'cutStates':(V[l],V[r],V[z]),**stats}))
if __name__=='__main__':main()
