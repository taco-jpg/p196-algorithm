"""Exact arithmetic replay, not Lean or an existence proof. Python 3."""
P='''0 :4667<9@@=02:A70B65B4B>9>8<A:46405 5B481?405
1 15:<=:37>;4239?79?;>==>55=;;95::45 :>=<97:45
2 2;16817?939479:@9;4:889;;7439<119; 1:859@09;
3 523<@2?:97B8?91>03:0AA933?87943392 40A;9<292
4 :475=6;19@@B:9481702??977:A>B866B4 81?4055B4
5 15;<9:83;6>@:0><98728<5A>89=>A><?= <97:45:>=
6 2;3601A72>9>12959A>4A4<?9B97:@:6<8 59@09;1:8
7 527<03>?590934B;9?9:>:5<0A9@1>1>4A ;9<29240A
8 :4?4179;;B0B69A40<02:1<42?0=4848:? 4055B481?
9 15::58A14;99?@7<4332324768648<<<97 :45:>=<97
10 2;11;A>39300<=@49664648><@<8A5659@ 09;1:859@
11 52333@97B60158=9B<<8<8A96>5B>;<;9< 29240A;9<'''
rows=[]
for row in P.splitlines():
    t,p,b=row.split()
    assert len(p)==34 and len(b)==9
    rows.append([ord(c)-48 for c in p+b*5])
def G(t): return t%4==0
A=[];B=[];H=[]
for t,q in enumerate(rows):
    a=[0];h=[1]
    for x in q: a.append((x+a[-1])//10)
    bb=[0]*(len(q)+1)
    for i in range(len(q)-1,-1,-1): bb[i]=(q[i]+bb[i+1])//10
    assert bb[0]==int(G(t))
    for i,x in enumerate(q): h.append(x+bb[i+1]-10*bb[i])
    A.append(a);B.append(bb);H.append(h)
for t in range(12):
    for i in range(34+18):
        q=rows[t][i]
        lo=q+A[t][i]-10*A[t][i+1]
        hi=q+B[t][i+1]-10*B[t][i]
        assert 0<=lo<=9 and 0<=hi<=9
        assert rows[(t+1)%12][i]==lo+(H[t][i] if G(t) else hi)
assert sum(A[t][34]<<t for t in range(12))==3492
assert sum(B[t][34]<<t for t in range(12))==674
assert sum(H[t][34]<<(t//4*4) for t in range(0,12,4))==1349

def cycle(parity,i=34,t0=0,verbose=False):
    c9=0;a11=1;c11=0
    for k in range(72):
        t=(k+t0)%12;g=G(t)
        a,b,h=A[t][i],B[t][i],H[t][i]
        consume=g and parity==1
        d=a-b+g*h-(rows[(t+1)%12][i] if consume else 0)
        c9=(2*c9+d)%9
        f=2 if parity else 0
        e=a-((-1)**parity)*b+g*h*((-1)**parity)
        if consume:
            lo=rows[t][i]+a-10*A[t][i+1]
            f=-f;e=-e+lo-h
        a11=f*a11%11;c11=(f*c11+e)%11
        if verbose and k%12==11:
            print('sheet',k//12,'cut',i+consume,'charge9',c9,'moment11',a11,c11)
        if consume: i+=1
        parity^=g
    return c9,a11,c11

def make_outer(T=216,p0=0,offset=0,t0=0):
    assert T%72==0
    a=[];b=[];h=[];l=[];i=34+offset;p=p0
    for k in range(T):
        t=(t0+k)%12;g=G(t);j=34+(i-34)%9
        a.append(A[t][j]);b.append(B[t][j])
        h.append(H[t][j] if g and not p else None)
        l.append(rows[(t+1)%12][j]-H[t][j] if g and p else None)
        if g and p: i+=1
        p^=g
    assert i==34+offset+T//8 and p==p0
    return a,b,h,l

def parity_trace(T,p0,t0):
    p=[]
    for t in range(T):
        p.append(p0);p0^=G(t+t0)
    return p

def edge(left,right,p0=0,t0=0):
    a,b,h,l=left;aa,bb,hh,ll=right;T=len(a)
    p=parity_trace(T,p0,t0)
    q=[None]*T
    for t in range(T):
        if G(t+t0) and p[t]: q[t]=l[t]-a[t]+10*aa[t]
    for start in range(T):
        if not (G(start+t0) and p[start]): continue
        for delta in range(8):
            t=(start+delta)%T;nt=(t+1)%T;x=q[t]
            if not 0<=x<=18: return None
            lo=x+a[t]-10*aa[t];hi=x+bb[t]-10*b[t]
            if not (0<=lo<=9 and 0<=hi<=9): return None
            if not G(t+t0): y=lo+hi
            elif p[t]:
                if lo!=l[t]: return None
                y=hi+ll[t]
            else:
                if hi!=hh[t]: return None
                y=lo+h[t]
            if q[nt] is not None and q[nt]!=y: return None
            q[nt]=y
    return q

def terminal(port,p0=0,t0=0):
    a,b,h,l=port;T=len(a);p=parity_trace(T,p0,t0)
    for t in range(T):
        if not p[t] and a[t]!=b[t]: return False
        if G(t+t0) and not p[t]:
            inds=[(t+j)%T for j in range(1,5)]
            av=sum(a[i]<<(3-j) for j,i in enumerate(inds))
            bv=sum(b[i]<<(3-j) for j,i in enumerate(inds))
            if 16*h[t]+av!=10*bv+l[inds[-1]]: return False
    return True

def force(port,p0=0,t0=0):
    a,b,h,l=port;p=parity_trace(len(a),p0,t0)
    return [a[t]-b[t]+(0 if not G(t+t0) else -l[t] if p[t] else h[t]) for t in range(len(a))]

def monodromy(port,p0=0,t0=0):
    c=0
    for f in force(port,p0,t0): c=(2*c+f)%9
    return c

def test_terminal():
    for h in range(10):
        for a in range(16):
            d=h;b=0
            for s in (3,2,1,0):
                carry,d=divmod(2*d+((a>>s)&1),10);b=2*b+carry
            assert 16*h+a==10*b+d
            for bb in range(16):
                y=16*h+a-10*bb
                assert (0<=y<=9)==(bb==b and y==d)
    print('terminal block: 2560 exact local carry combinations verified')

if __name__=='__main__':
    for p in (0,1): print('parity',p,cycle(p,verbose=True))
    test_terminal()
    for p in (0,1):
        for t in range(12):
            assert {cycle(p,34+j,t)[0] for j in range(9)}=={(-sum(rows[t][34:43]))%9}
    print('all 216 phase/parity/offset charges checked')
    for T in (72,216):
        for p0 in (0,1):
            for t0 in range(12):
                for j in range(9):
                    l=make_outer(T,p0,j,t0)
                    r=make_outer(T,p0,(j+1)%9,t0)
                    q=edge(l,r,p0,t0);assert q is not None
                    fl=force(l,p0,t0);fr=force(r,p0,t0)
                    assert all((fl[t]-fr[t]-q[(t+1)%T]+2*q[t])%9==0 for t in range(T))
                    assert monodromy(l,p0,t0)==monodromy(r,p0,t0)==(-(T//72)*sum(rows[t0][34:43]))%9
    print('local charge cocycle verified on all 432 periodic relative-cut traces')
    for t,r in enumerate(rows):
        pa=sum((-1)**i*x for i,x in enumerate(r[:34]))
        ba=sum((-1)**i*x for i,x in enumerate(r[34:43]))
        assert (2*pa+ba)%11==0
        lo=[r[i]+A[t][i]-10*A[t][i+1] for i in range(34)]
        hi=[H[t][i] if G(t) else r[i]+B[t][i+1]-10*B[t][i] for i in range(34)]
        assert hi[0]>0 and any(a!=b for a,b in zip(lo,hi))
    print('all 12 alternating stock moments and exterior safety witnesses verified')
