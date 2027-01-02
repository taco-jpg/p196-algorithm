#!/usr/bin/env python3
"""Exact stationary temporal spatial-language / moving true terminal T14.
GFGFGFF×2, explicit actual head5 cycle; three new folded columns per macro.
Prefix arbitrary finite spatial path, then cyclic terminal blocks. No fixed
cap/period sweep. Shared 100k vertices,2m edges,20m branch work.
Usage python3 T14_terminal.py parity_alias.py (exact283dbe... phys).
"""
from collections import deque
import itertools,json,sys,importlib.util
sp=importlib.util.spec_from_file_location('p',sys.argv[1]);M=importlib.util.module_from_spec(sp);sp.loader.exec_module(M);phys=M.phys
G=(1,0,1,0,1,0,0)*2;T=len(G)
H=((16,16,9,9,10),(7,14,7,0,1),(15,8,15,0,3),(6,14,14,6,3),(13,9,9,13,6),(4,4,0,4,10),(8,8,0,9,1),(16,16,0,18,3),(7,14,7,9,12),(15,8,16,9,5),(6,14,15,6,15),(13,9,11,14,11),(4,4,2,7,7),(8,8,4,14,14))
assert tuple(t for t in range(T) if not any(q>9 for q in H[t]))==(6,12)
# t6 H5=1 certifies some high in any actual finite row; q0=8.
# Only t12 needs a stationary explicit high witness (q0=4). 
MISS=(12,)
VCAP=100000;ECAP=2000000;WCAP=20000000
work=edges=0
class Cap(Exception):pass
def tick():
    global work
    work+=1
    if work>WCAP:raise Cap('branch work cap')
def dec(p):return p//20,p//10%2,p%10
def headports():
    P=[]
    for t,q in enumerate(H):
        l=[0]
        for x in q:l.append(int(x+l[-1]>=10))
        Z=set()
        for h5 in (0,1):
            h=[0]*6;h[5]=h5
            for i in range(4,-1,-1):h[i]=int(q[i]+h[i+1]>=10)
            if h[0]!=G[t]:continue
            a=[(x+l[i])%10 for i,x in enumerate(q)];b=[(x+h[i+1])%10 for i,x in enumerate(q)]
            y=tuple(a[i]+(b[i] if not G[t] else b[i-1] if i else 1) for i in range(5))
            if y==H[(t+1)%T]:Z.add(20*l[5]+10*h5+(b[-1] if G[t] else 0))
        assert Z,(t,'head waveform')
        if t==6:assert all(dec(p)[1]==1 for p in Z)
        P.append(sorted(Z))
    C=list(itertools.product(*P));assert len(C)==64
    return C
def columns(C,forced=None):
    # Exact backward support: for each temporal index and raw value, a
    # 19-bit set of possible terminal raw values. This only removes paths
    # that cannot close q_T=q_0; ALL distinct right-port paths are retained.
    t0=0 if forced is None else forced[0];Q0=range(19) if forced is None else (forced[1],)
    opts=[]
    for k in range(T):
        t=(t0+k)%T;l,h,d=dec(C[t]);R=[]
        for q in range(19):
            lo=int(q+l>=10);a=(q+l)%10;Z=[]
            for hn in (0,1):
                tick()
                if int(q+hn>=10)!=h:continue
                b=(q+hn)%10
                Z.append((a+(d if G[t] else b),20*lo+10*hn+(b if G[t] else 0)))
            R.append(Z)
        opts.append(R)
    sup=[[0]*19 for _ in range(T)]+[[1<<q for q in range(19)]]
    for k in range(T-1,-1,-1):
        for q in range(19):
            for v,p in opts[k][q]:
                tick();sup[k][q]|=sup[k+1][v]
    qprof=[0]*T;right=[0]*T
    def dfs(k,q,init):
        if k==T:
            assert q==init
            Q=tuple(qprof);mask=sum(1<<i for i,t in enumerate(MISS) if Q[t]>9)
            yield tuple(right),Q,mask
            return
        t=(t0+k)%T;qprof[t]=q
        for v,p in opts[k][q]:
            tick()
            if not (sup[k+1][v]>>init&1):continue
            right[t]=p;yield from dfs(k+1,v,init)
    for q in Q0:
        if sup[0][q]>>q&1:yield from dfs(0,q,q)
def advance(C,c,t):
    # Fixed physical terminal cut until next odd-source G birth.
    while t<T:
        l,h,d=dec(C[t])
        if c is None:
            if h!=l:return None
            if G[t]:c=2*d
        else:
            if not 0<=c<=18 or c%2 or h!=int(c+l>=10):return None
            cd=(c+l)%10
            if G[t]:return ('birth',t+1,d+cd)
            c=2*cd
        t+=1
    return ('done',c)
def terminal_edges(s):
    C,c=s
    def rec(C,c,t,k,profiles):
        R=advance(C,c,t)
        if R is None:return
        if R[0]=='done':
            if k==3:yield (C,R[1]),profiles
            return
        if k>=3:return
        _,tn,q=R
        for D,Q,_ in columns(C,(tn%T,q)):
            yield from rec(D,None,tn,k+1,profiles+(Q,))
    seen=set()
    for dst,pr in rec(C,c,0,0,()):
        if dst not in seen:seen.add(dst);yield dst,pr
PP={};TP={};TE={};pq=deque();tq=deque()
def putP(s,parent):
    if s in PP:return
    if len(PP)+len(TP)>=VCAP:raise Cap('vertex cap')
    PP[s]=parent;pq.append(s)
def putT(s,parent):
    if s in TP:return
    if len(PP)+len(TP)>=VCAP:raise Cap('vertex cap')
    TP[s]=parent;tq.append(s)
def countedge():
    global edges
    edges+=1
    if edges>ECAP:raise Cap('edge cap')
def findcycle():
    color={};parent={}
    for a in TE:
        if a in color:continue
        color[a]=1;W=[(a,0)]
        while W:
            u,i=W[-1];E=TE.get(u,[])
            if i==len(E):color[u]=2;W.pop();continue
            W[-1]=(u,i+1);v,pr=E[i]
            if v not in color:
                color[v]=1;parent[v]=(u,v,pr);W.append((v,0))
            elif color[v]==1:
                cyc=[(u,v,pr)];x=u
                while x!=v:
                    e=parent[x];cyc.append(e);x=e[0]
                return cyc[::-1]
    return None
def raw(n):
    s=str(n);return tuple(int(s[i])+int(s[-1-i]) for i in range(len(s)//2)),None if len(s)%2==0 else 2*int(s[len(s)//2])
def certificate(cyc):
    v=cyc[0][0];path=[]
    while TP[v][0]=='edge':
        _,u,pr=TP[v];path.append((u,v,pr));v=u
    path.reverse();root=v;Pkey=TP[v][1]
    cols=[]
    while PP[Pkey] is not None:
        Pkey,Q=PP[Pkey];cols.append(Q)
    pref=[tuple(H[t][i] for t in range(T)) for i in range(5)]+cols[::-1]
    q=tuple(C[0] for C in pref);c=root[1]
    hi=[min(9,x) for x in q];lo=[x-y for x,y in zip(q,hi)]
    n=int(''.join(map(str,hi+([] if c is None else [c//2])+lo[::-1])));seed=n
    profiles=list(pref);state=root;ages=0;checks=[]
    for u,v,append in path+cyc:
        assert state==u and c==u[1] and len(append)==3
        born=0
        for t,g in enumerate(G):
            q=tuple(P[t] for P in profiles)
            assert raw(n)==(q,c) and str(n)!=str(n)[::-1]
            assert (any(x>9 for x in q) or (c is not None and c>9)) and q[0]!=11,(ages,'safety witness')
            old=c;Y,C,gg,_=phys(q,c);assert gg==g
            n+=int(str(n)[::-1]);ages+=1
            if g and old is not None:profiles.append(append[born]);born+=1
            assert Y==tuple(P[(t+1)%T] for P in profiles) and raw(n)==(Y,C),(ages,'true center/birth')
            c=C
        assert born==3 and c==v[1];state=v;checks.append({'age':ages,'pairs':len(profiles),'c':c})
    assert state==cyc[0][0]
    return {'seed':str(seed),'prefix_profiles':pref,'initial_center':root[1],
            'terminal_preamble':path,'terminal_cycle':cyc,'literal_checks':checks,'period_growth_pairs':3*len(cyc)}
def stats():
    return {'prefix':len(PP),'terminal':len(TP),'terminal_expanded':len(TE),'edges':edges,'work':work}
def main():
    for C in headports():putP((C,0),None)
    nextcheck=1
    try:
        while pq or tq:
            if pq:
                s=pq.popleft();C,mask=s
                if mask==1:
                    for c in (None,)+tuple(range(0,19,2)):
                        if advance(C,c,0) is not None:putT((C,c),('root',s))
                seen=set()
                for D,Q,M in columns(C):
                    v=D,mask|M
                    if v in seen:continue
                    seen.add(v);countedge();putP(v,(s,Q))
            if tq:
                s=tq.popleft();R=[]
                for v,pr in terminal_edges(s):
                    countedge();R.append((v,pr));putT(v,('edge',s,pr))
                TE[s]=R
                if len(TE)>=nextcheck:
                    nextcheck*=2;cyc=findcycle()
                    if cyc:
                        print(json.dumps({'status':'POSITIVE exact growing terminal recurrence, independent formal proof pending','stats':stats(),'certificate':certificate(cyc)}));return
        cyc=findcycle()
        if cyc:print(json.dumps({'status':'POSITIVE exact growing terminal recurrence, independent formal proof pending','stats':stats(),'certificate':certificate(cyc)}))
        else:print(json.dumps({'status':'COMPLETE no stationary temporal T14 terminal cycle with fixed head5 and stationary t12 high witness','stats':stats()}))
    except Cap as e:
        cyc=findcycle()
        if cyc:print(json.dumps({'status':'POSITIVE exact growing terminal recurrence, independent formal proof pending','stats':stats(),'certificate':certificate(cyc)}))
        else:print(json.dumps({'status':'UNKNOWN '+str(e),'stats':stats()}))
if __name__=='__main__':main()
