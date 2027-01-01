#!/usr/bin/env python3
"""Exact inverse GFFF for the fixed short-neutral source. Scoped cofinal ancestor, not recurrence."""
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
def addfixed(P,word):
    for x in word:
        Q={}
        for p,path in P.items():
            for s,e in edges(p,x):Q.setdefault(s,path+[e])
        P=Q
    return P
def close9(P): # arbitrary count, augmented saturated length to ensure >=2
    Q={(p,0):path for p,path in P.items()};todo=deque(Q)
    while todo:
        v=todo.popleft();p,k=v
        for s,e in edges(p,9):
            w=s,min(k+1,2)
            if w not in Q:Q[w]=Q[v]+[e];todo.append(w)
    return {p:path for (p,k),path in Q.items() if k==2}
def loop9(s):
    # nonempty actual same-state loop over target9, exact BFS and label receipt
    Q={s:[]};todo=deque([s])
    while todo:
        v=todo.popleft()
        for w,e in edges(v,9):
            z=Q[v]+[e]
            if w==s:return z
            if w not in Q:Q[w]=z;todo.append(w)
    return None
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
    return W
def main():
    P=prefix();L=close9(P)
    # To obtain both independent loops, commit to a reachable left cycle,
    # then traverse arbitrary extra nine cells before the collar and right cycle.
    LC={};rcache={};tested=0
    for l,lp in L.items():
        loop=loop9(l)
        if loop is None:continue
        LC[l]=loop
        # May leave the loop immediately, or follow any further 9-path.
        after=close9({l:[]});after[l]=[]
        # close9 includes paths of length>=2; also allow length1
        for w,e in edges(l,9):after.setdefault(w,[e])
        K=addfixed(after,M)
        # prefix/left paths retained and right paths measured separately
        RR=close9(K)
        for r,rp in RR.items():
            if r not in rcache:rcache[r]=loop9(r)
            rl=rcache[r]
            if rl is None:continue
            # In particular allow exact terminal at the right loop state,
            # or a finite final 9-path.
            End=close9({r:[]});End[r]=[]
            for w,e in edges(r,9):End.setdefault(w,[e])
            for z,zp in End.items():
                C=terminal(z)
                if C is None:continue
                tested+=1
                E=lp+rp+zp
                # rp includes left loop exit + 4 collar + right prefix.
                i=len(lp);j=len(lp)+len(rp)
                # both loop seam states are exact physical G/F cut vectors,
                # and masks remain unchanged along full loops.
                W=literal(E,C)
                for a,b in [(1,0),(0,1),(2,2)]:
                    literal(E[:i]+loop*a+E[i:j]+rl*b+E[j:],C)
                print(json.dumps({'status':'cofinal GFFF inverse ancestry','prefix_states':len(P),'left_states':len(L),'left_loop_states_seen':len(LC),'right_loop_tests':len(rcache),'terminal':C,'source':W[0],'target':W[-1],'left_cut':i,'right_cut':j,'left_loop':loop,'right_loop':rl,'full_rows':W,'cut_states':(l,r,z)}))
                return
    print(json.dumps({'status':'complete no independent-two-loop GFFF ancestor','prefix_states':len(P),'left_states':len(L),'left_loop_states':len(LC),'right_loop_tests':len(rcache),'cache':len(cache),'tested':tested}))
if __name__=='__main__':main()
