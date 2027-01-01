#!/usr/bin/env python3
"""Exact one cap-length3 direct physical attachment to discovered A/B p3
variable-calendar body, not arbitrary head bits or period/cap sweep.
Graph on body rotations and arbitrary real q prefix3, actual clock derived
from periodic inward carries. True center checked at any cyclic candidate.
Resource cap 100000 valid edges; UNKNOWN if reached.
"""
import math,json,itertools
K=3;CAP=100000
A=((10,4,10),(1,10,1),(3,0,3),(6,0,6),(12,0,12),(5,2,5))
B=((10,7,7),(0,15,15),(2,11,11),(6,3,3),(12,6,6),(4,13,13))
C=((9,9,12),(0,0,6),(0,0,12),(1,1,4),(2,2,8))
BODY=sorted({p[j:]+p[:j] for p in A+B+C for j in range(3)})
def ring(p):
    assert len(set(p))==2 and any(x!=9 for x in p)
    def carry(i,d):
        while p[i%3]==9:i+=d
        return int(p[i%3]>=10)
    l=[carry(i-1,-1) for i in range(3)]
    h=[carry(i,1) for i in range(3)]
    a=[(p[i]+l[i])%10 for i in range(3)]
    b=[(p[i]+h[(i+1)%3])%10 for i in range(3)]
    Y=[tuple(a[i]+b[i] for i in range(3)),tuple(a[i]+b[(i-1)%3] for i in range(3))]
    return l,h,b,Y
R={p:ring(p) for p in BODY};I={p:i for i,p in enumerate(BODY)}
def good(q):
    return any(x>9 and x!=11 for x in q) or (any(x>9 for x in q) and (q[0]!=11 or any(x not in (0,11) for x in q[1:])))
def edge(p,H):
    l0,h0,b0,Y=R[p]
    # Exact cut at K+6=9, two complete periodic periods.
    q=H+p+p
    l=[0]
    for x in q:l.append(int(x+l[-1]>=10))
    h=[0]*(len(q)+1);h[-1]=h0[0]
    for i in range(len(q)-1,-1,-1):h[i]=int(q[i]+h[i+1]>=10)
    g=h[0];pn=Y[g]
    if pn not in I or not good(q):return None
    a=[(x+l[i])%10 for i,x in enumerate(q)]
    b=[(x+h[i+1])%10 for i,x in enumerate(q)]
    out=tuple(a[i]+(b[i] if not g else b[i-1] if i else 1) for i in range(len(q)))
    # Verify all six actual body columns, plus exact final carry/pending
    # (strict anchor within one period makes repeated body continuation unique).
    if out[K:]!=pn+pn:return None
    if l[-1]!=l0[0] or h[-1]!=h0[0] or (g and b[-1]!=b0[-1]):return None
    Hn=out[:K]
    if not Hn[0]:return None
    return (pn,Hn),g
def align(p,m,c):
    if c is None:return all(p[i]==p[(2*m-1-i)%3] for i in range(3))
    return c==p[m%3] and c%2==0 and all(p[i]==p[(2*m-i)%3] for i in range(3))
def phys(q,c):
    l=[0]
    for x in q:l.append(int(x+l[-1]>=10))
    if c is None:h=l[-1];cd=None
    else:h=int(c+l[-1]>=10);cd=(c+l[-1])%10
    H=[0]*(len(q)+1);H[-1]=h
    for i in range(len(q)-1,-1,-1):H[i]=int(q[i]+H[i+1]>=10)
    g=H[0];a=[(x+l[i])%10 for i,x in enumerate(q)];b=[(x+H[i+1])%10 for i,x in enumerate(q)]
    P=tuple(20*l[i]+10*H[i]+(1 if i==0 and g else b[i-1] if g and i else 0) for i in range(len(q)+1))
    if not g:return tuple(x+y for x,y in zip(a,b)),None if cd is None else 2*cd,g,P
    Y=tuple(a[i]+(1 if i==0 else b[i-1]) for i in range(len(q)))
    return (Y,2*b[-1],g,P) if cd is None else (Y+(b[-1]+cd,),None,g,P)
def certificate(cyc,E,odd):
    p,H=cyc[0];G=sum(E[s][1] for s in cyc)
    if G==0:return None
    # Genuine even reflection alignment; repeat enough for growth mod6.
    m=next(m for m in range(K+9,K+12) if align(p,m,p[m%3] if odd else None))
    c=p[m%3] if odd else None;start_c=c;q=H+tuple(p[i%3] for i in range(K,m));start=q
    hi=[min(9,x) for x in q];lo=[x-y for x,y in zip(q,hi)]
    n=int(''.join(map(str,hi+([] if c is None else [c//2])+lo[::-1])));seed=n
    reps=6//math.gcd(G,6);log=[]
    state=cyc[0]
    for t in range(len(cyc)*reps):
        p,H=state
        if not align(p,len(q),c) or q[:K]!=H or q[K:]!=tuple(p[i%3] for i in range(K,len(q))):return None
        s=str(n)
        assert tuple(int(s[i])+int(s[-1-i]) for i in range(len(s)//2))==q
        assert (None if len(s)%2==0 else 2*int(s[len(s)//2]))==c
        if s==s[::-1] or not good(q+(() if c is None else (c,))):return None
        Y,C,g,ports=phys(q,c);n+=int(s[::-1])
        dest,gg=E[state]
        if g!=gg:return None
        j=K+3
        assert len(q)>=j+3
        # Exact arbitrary extra periodic-body tile at fixed full-port loop.
        if ports[j]!=ports[j+3]:return None
        Z,D,hg,_=phys(q[:j]+q[j:j+3]+q[j:],c)
        if hg!=g or D!=C or Z!=Y[:j]+Y[j:j+3]+Y[j:]:return None
        log.append({'p':p,'cap':H,'g':g,'c':c,'loop_port':ports[j]})
        q,c=Y,C;state=dest
    if state!=cyc[0] or c!=start_c or len(q)<=len(start):return None
    d=len(q)-len(start);assert d%3==0
    if q!=start+tuple(cyc[0][0][(len(start)+i)%3] for i in range(d)):return None
    # All rows good and exact closed cut loops; additional copies can be
    # inserted inductively, hence this exact macro repeats on growing rows.
    return {'seed':str(seed),'period':len(log),'growth':2*d,'pairs_gain':d,'rows':log}
def main():
    E={};attempts=0
    for p in BODY:
      for H in itertools.product(range(1,19),range(19),range(19)):
        attempts+=1;r=edge(p,H)
        if r is not None:
            E[p,H]=r
            if len(E)>CAP:
                print(json.dumps({'status':'UNKNOWN valid-edge cap','body':len(BODY),'attempts':attempts,'edges':len(E)}));return
    seen=set();cycles=[]
    for s in E:
        if s in seen:continue
        W=[];idx={};u=s
        while u in E and u not in seen and u not in idx:
            idx[u]=len(W);W.append(u);u=E[u][0]
        if u in idx:cycles.append(W[idx[u]:])
        seen.update(W)
    growth=[w for w in cycles if any(E[s][1] for s in w)]
    print(json.dumps({'status':'complete exact cap3 body graph','body':len(BODY),'attempts':attempts,'edges':len(E),'cycles':len(cycles),'growth_cycles':len(growth),'cycle_lengths':[len(w) for w in cycles]}),flush=True)
    for w in growth:
        for odd in (False,True):
            z=certificate(w,E,odd)
            if z is not None:
                print(json.dumps({'status':'POSITIVE exact full physical growing recurrence, Lean/formal independent verification pending','certificate':z}),flush=True);return
    print(json.dumps({'status':'no certified growing return in this exact cap3 body architecture','growth_candidates':len(growth)}))
if __name__=='__main__':main()
