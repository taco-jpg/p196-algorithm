#!/usr/bin/env python3
"""Exact odd/even parameter B parity-changing alternate G-alias FGFG macros.
Finite carry-loop proof for any repetitions; true center, numeric samples.
No assertion of all-time recurrence.
"""
import json
G=(0,1,0,1)
def phys(q,c):
    l=[0]
    for x in q:l.append(int(x+l[-1]>=10))
    if c is None:h=l[-1];cd=None
    else:
        assert 0<=c<=18 and c%2==0
        h=int(c+l[-1]>=10);cd=(c+l[-1])%10
    H=[0]*(len(q)+1);H[-1]=h
    for i in range(len(q)-1,-1,-1):H[i]=int(q[i]+H[i+1]>=10)
    g=H[0];a=[(x+l[i])%10 for i,x in enumerate(q)];b=[(x+H[i+1])%10 for i,x in enumerate(q)]
    P=tuple(20*l[i]+10*H[i]+(1 if i==0 and g else b[i-1] if g and i else 0) for i in range(len(q)+1))
    if not g:return tuple(x+y for x,y in zip(a,b)),None if cd is None else 2*cd,g,P
    Y=tuple(a[i]+(1 if i==0 else b[i-1]) for i in range(len(q)))
    return (Y,2*b[-1],g,P) if cd is None else (Y+(b[-1]+cd,),None,g,P)
def source(kind,r):
    if kind=='odd2':return tuple([8,18,7]+[11,7]*r+[11,0]),2,3,2*r+1
    if kind=='odd12':return tuple([8,18,7]+[11,7]*r+[11,4]),12,3,2*r+1
    if kind=='even4':return tuple([8,18,7,11,0,11]+[7,11]*r+[3,3]),4,6,2*r+4
    if kind=='even14':return tuple([8,18,7,11,0,11]+[7,11]*r+[3,7]),14,6,2*r+4
    raise ValueError(kind)
def expected(kind,r):
    q,c,j,N=source(kind,r)
    if kind.startswith('odd'):
        D=tuple([17,16,16]+[2,16]*r+[2,1 if kind=='odd2' else 10])
        W=tuple([8,15,14]+[9]*N+[3,5])
        C1=4
    else:
        D=tuple([17,16,16,2,2,2]+[16,2]*r+[7,6 if kind=='even4' else 15])
        W=tuple([8,15,14,9,4,4]+[9]*(N-3)+[13,14])
        C1=8
    # odd2 also reaches same W via last alias1, then V^+.
    V=tuple([17,11]+[9]*(N+1)+[7,10])
    B=tuple([8,10,1]+[9]*N+[17,8])
    return [(q,c),(D,C1),(W,None),(V,None),(B,2)],j,N
def replay(kind,r):
    E,j,N=expected(kind,r);rows=[]
    q,c=E[0]
    hi=[min(9,x) for x in q];lo=[x-y for x,y in zip(q,hi)]
    n=int(''.join(map(str,hi+[c//2]+lo[::-1])));seed=n
    for t,g in enumerate(G):
        s=str(n)
        assert s!=s[::-1]
        assert tuple(int(s[i])+int(s[-i-1]) for i in range(len(s)//2))==q
        assert (None if len(s)%2==0 else 2*int(s[len(s)//2]))==c
        assert any(x>9 and x!=11 for x in q) or c is not None and c>9
        Y,C,gg,P=phys(q,c)
        assert gg==g and (Y,C)==E[t+1],(kind,r,t,(Y,C),E[t+1])
        rows.append({'q':q,'c':c,'g':g,'p':P})
        n+=int(s[::-1]);q,c=Y,C
    s=str(n);assert s!=s[::-1]
    assert tuple(int(s[i])+int(s[-i-1]) for i in range(len(s)//2))==q
    assert 2*int(s[len(s)//2])==c
    rows.append({'q':q,'c':c,'p':()})
    return {'kind':kind,'r':r,'N':N,'seed':str(seed),'target':str(n),'cut':j,'rows':rows}
def main():
    result=[]
    for kind in ('odd2','odd12','even4','even14'):
        z=[replay(kind,r) for r in (0,1,2,3,4)]
        # Isolate a strictly interior tile, not the first tile's pending-delay transient.
        # Base r=3 has a full period on both sides; r=0,1,2 are literal checked.
        j=z[3]['cut']+2;loops=[]
        for t in range(4):
            Q=z[3]['rows'][t]['q'];P=z[3]['rows'][t]['p']
            assert P[j]==P[j+2],(kind,t,'closed tile')
            Y=z[3]['rows'][t+1]['q'];tile=Q[j:j+2];emit=Y[j:j+2]
            # Same concrete full-port tile insertion, including actual moving center.
            assert z[4]['rows'][t]['q']==Q[:j]+tile+Q[j:]
            assert z[4]['rows'][t+1]['q']==Y[:j]+emit+Y[j:]
            assert z[4]['rows'][t]['c']==z[3]['rows'][t]['c']
            assert z[4]['rows'][t+1]['c']==z[3]['rows'][t+1]['c']
            loops.append({'t':t,'port':P[j],'tile':tile,'emit':emit})
        result.append({'kind':kind,'loopproof':loops,'samples':z})
    print(json.dumps({'status':'PASS four exact all-repetition finite safe macros; recurrence not proved','result':result}))
if __name__=='__main__':main()
