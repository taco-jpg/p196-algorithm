#!/usr/bin/env python3
"""Exact A-target finite inverse wire grammar. N=4*j+5. Even ancestor
G F F G F F G -> odd target A. Matched-cross F² subset, strict G aliases.
No arbitrary width/depth scan; exact finite graph on fixed four-symbol block."""
from collections import deque
import json
def tau(z):return 10 if z==-1 else -1 if z==10 else z
# P,B: prior/current 2-F carry stack; z: prior G-shadow at cut;
# l: low-in earlier G; req: required high-out (-1 free); mask: high witnesses.
def step(S,w,head=False):
    P,B,z,l,req,mask=S
    out=[]
    for q2 in (w,w+9):
        if head and q2!=13:continue
        C=(q2-P)%4;v=q2-P-C+20*B
        assert v%4==0
        q0=v//4
        if not 0<=q0<=18 or head and q0!=3:continue
        q=q0;qs=[];ok=True
        for shift in (1,0):
            p=(P>>shift)&1;b=(B>>shift)&1;n=(C>>shift)&1
            if int(q+p>=10)!=b or int(q+n>=10)!=b:ok=False;break
            q=(q+p)%10+(q+n)%10;qs.append(q)
        if not ok:continue
        q1,x=qs;assert x==q2
        zz=q0-z
        if not -1<=zz<=10:continue
        zz=tau(zz);mm=mask|int(q0>9 and q0!=11)|2*int(q1>9 and q1!=11)
        for h in (0,1):
            if req!=-1 and h!=req:continue
            for lo in (0,1):
                r=zz+10*h-lo
                if not 0<=r<=18 or head and (r!=12 or h!=1):continue
                if int(r+l>=10)!=lo:continue
                hs=[k for k in (0,1) if int(r+k>=10)==h]
                if not hs:continue
                nr=hs[0] if len(hs)==1 else -1
                out.append(((B,C,zz,lo,nr,mm),(r,q0,q1,q2,zz)))
    return out
def seq(S,W,head=False):
    D={S:()}
    for i,w in enumerate(W):
        E={}
        for s,path in D.items():
            for t,rec in step(s,w,head and i==0):E.setdefault(t,path+(rec,))
        D=E
    return D
def terminal(S):
    P,B,z,l,req,mask=S
    if req!=-1 and req!=l:return None
    if not 0<=z<=9 or mask!=3:return None
    c=2*z;c0=c
    for shift in (1,0):
        lo=(P>>shift)&1;h=(B>>shift)&1
        if int(c+lo>=10)!=h:return None
        c=2*((c+lo)%10)
    return c0 if c==2 else None
def phys(q,c):
    l=[0]
    for x in q:l.append(int(x+l[-1]>=10))
    if c is None:h=l[-1];cd=None
    else:h=int(c+l[-1]>=10);cd=(c+l[-1])%10
    H=[0]*(len(q)+1);H[-1]=h
    for i in range(len(q)-1,-1,-1):H[i]=int(q[i]+H[i+1]>=10)
    g=H[0];a=[(x+l[i])%10 for i,x in enumerate(q)];b=[(x+H[i+1])%10 for i,x in enumerate(q)]
    if not g:return tuple(x+y for x,y in zip(a,b)),None if cd is None else 2*cd,g
    Y=tuple(a[i]+(1 if i==0 else b[i-1]) for i in range(len(q)))
    return (Y,2*b[-1],g) if cd is None else (Y+(b[-1]+cd,),None,g)
def replay(record,c0):
    m=len(record);N=m-4;j=(N-5)//4
    assert N>=5 and N%4==1
    q=tuple(r[0] for r in record);c=None;initial=q
    assert q[0]==12
    H=tuple([4,5,4]+[9]*(N-4)+[14,14,9,4,4,5])
    W=tuple([8,10]+[9]*(N+1)+[8,10])
    V=tuple([17,0]+[9]*(N+1)+[18,1])
    A=tuple([8,8,10]+[9]*N+[8,10])
    rows=[]
    for t,g in enumerate((1,0,0,1,0,0,1)):
        assert any(x>9 and x!=11 for x in q) or (c is not None and c>9)
        rows.append({'q':q,'c':c,'g':g})
        q,c,gg=phys(q,c);assert gg==g,(t,'clock',gg)
        if t==0:assert (q,c)==(tuple(r[1] for r in record),c0)
        elif t==1:assert q==tuple(r[2] for r in record)
        elif t==2:assert (q,c)==(tuple(r[3] for r in record),2)
        elif t==3:assert (q,c)==(H,None)
        elif t==4:assert (q,c)==(W,None)
        elif t==5:assert (q,c)==(V,None)
        elif t==6:assert (q,c)==(A,2)
    rows.append({'q':q,'c':c})
    a=[min(9,x) for x in initial];b=[x-y for x,y in zip(initial,a)]
    n=int(''.join(map(str,a+b[::-1])));seed=n
    for r in rows:
        s=str(n);assert s!=s[::-1]
        assert tuple(int(s[i])+int(s[-1-i]) for i in range(len(s)//2))==tuple(r['q'])
        assert (None if len(s)%2==0 else 2*int(s[len(s)//2]))==r['c']
        if 'g' in r:n+=int(s[::-1])
    return {'N':N,'j':j,'seed':str(seed),'rows':rows}
def main():
    roots=seq((0,0,0,0,1,0),(4,1,3),True)
    Q=list(roots);seen=set(Q);parent={r:None for r in roots};E={};rev={};ends={}
    for s in Q:
        T=seq(s,(6,8,6,3,1,3))
        ac=[(t,path,terminal(t)) for t,path in T.items() if terminal(t) is not None]
        if ac:ends[s]=ac[0]
        D=seq(s,(6,3,6,3));E[s]=D
        for t,path in D.items():
            rev.setdefault(t,[]).append(s)
            if t not in seen:
                seen.add(t);Q.append(t);parent[t]=(s,path)
    live=set(ends);Z=list(live);nxt={}
    for t in Z:
        for s in rev.get(t,()):
            if s not in live:live.add(s);Z.append(s);nxt[s]=t
    recurrent=set(live)
    while True:
        dead=[s for s in recurrent if not any(t in recurrent for t in E[s])]
        if not dead:break
        recurrent.difference_update(dead)
    stats={'starts':len(roots),'states':len(Q),'edges':sum(len(x) for x in E.values()),'terminal':len(ends),'live':len(live),'recurrent':len(recurrent)}
    print(json.dumps(stats),flush=True)
    if not ends:return
    def prefix(s):
        path=[]
        while parent[s] is not None:
            p,r=parent[s];path.append(r);s=p
        return roots[s]+tuple(x for r in reversed(path) for x in r)
    def finish(s):
        path=[]
        while s not in ends:
            t=nxt[s];path.extend(E[s][t]);s=t
        _,r,c=ends[s];path.extend(r)
        return tuple(path),c
    if not recurrent:
        s=next(iter(ends));p=prefix(s);r,c=finish(s)
        print(json.dumps({'status':'finite genealogy only','sample':replay(p+r,c)}));return
    s=next(iter(recurrent));walk=[];index={}
    while s not in index:
        index[s]=len(walk);t=next(t for t in E[s] if t in recurrent);walk.append((s,t,E[s][t]));s=t
    p=prefix(s);C=tuple(x for _,_,r in walk[index[s]:] for x in r);assert C
    r,c=finish(s)
    samples=[replay(p+C*k+r,c) for k in (0,1)]
    print(json.dumps({'status':'COFINAL exact finite three-growth inverse genealogy (not recursive all-time proof)','prefix':p,'cycle':C,'suffix':r,'c0':c,'cycle_blocks':len(C)//4,'samples':samples}),flush=True)
if __name__=='__main__':main()
