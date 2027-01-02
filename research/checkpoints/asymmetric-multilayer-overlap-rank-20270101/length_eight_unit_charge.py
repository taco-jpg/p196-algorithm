"""Independent seventh-charge compensation. Exact digit-array replay, not renewal."""
from math import gcd
from itertools import pairwise
S=(1,0,-1); J=(2,-1,-1); K=(1,-1,0)
T={'A':(S,K),'B':(S,J,K),'D':(S,J,J,K),'H':(S,J,J,J,J,K),'L':(S,)+(J,)*6+(K,),
   'C':(S,J,K,(9,-1,1),(18,0,0),(9,1,-1),(0,0,0))}
X={'C':'8420095','c':'5900248','A':'77','B':'838','D':'8448','H':'845548','L':'84555548'}
I={'C':'010000','c':'000010','A':'1','B':'00','D':'010','H':'00000','L':'0000000'}

def normalize(q):
    out=bytearray();c=0
    for x in q:
        c,d=divmod(x+c,10);out.append(d)
    if c:out.append(c)
    return out

def step(a):return normalize(x+y for x,y in zip(a,reversed(a)))
def res(a,Q):
    n=0
    for d in reversed(a):n=(10*n+d)%Q
    return n

def pad(n):
    assert n>=2 or n==0
    return 'B'*(n%2)+'A'*((n-3*(n%2))//2)

def plan(m):
    Q=10**m-1; R=Q//gcd(Q,99)
    k=(R-1)//2;j=101*pow(200,-1,R)%R
    assert (1+2*k)%R==0 and (200*j-101)%R==0
    blocks=['CB']; n=10; offsets=[]
    for l in (4,6,8,6):
        g=2+((-l//2-n-2)%m)
        blocks.append(pad(g));n+=g; offsets.append(n)
        blocks.append(None);blocks.append('B');n+=l+3
    g=2+((-n-3-2)%m);blocks.append(pad(g)+'B');n+=g+3
    assert n%m==0 and all((p+l//2)%m==0 for p,l in zip(offsets,(4,6,8,6)))
    copies=Q*((max(k,10*j,101*j,1)+Q-1)//Q)
    words=[]
    for z in range(copies):
        variants=iter(('D' if z<k else 'AA','BB' if z<k else 'H','L' if z<10*j else 'BAB','BB' if z<101*j else 'H'))
        words.append(''.join(next(variants) if b is None else b for b in blocks))
    return ''.join(words),n*copies*2,k,j

def check(m):
    w,W,k,j=plan(m);Q=10**m-1
    q=bytearray();r=bytearray()
    for key in w:
        P=T[key]
        for s,t in pairwise(P+(S,)):
            q.append(s[0]);v=s[0]+s[1]-10*t[1]
            assert 0<=v<=18 and v==t[0]+t[2]-10*s[2];r.append(v)
    assert r[-1]==0
    a=normalize(q+q[::-1]);assert a==normalize(r+r[-2::-1]) and len(a)==W
    for short,word in [(False,q),(True,r)]:
        lo=bytearray(x//2 for x in word);hi=bytearray(x-y for x,y in zip(word,lo))
        source=lo+(hi[-2::-1] if short else hi[::-1]);assert source[-1] and source!=source[::-1] and len(source)==W-int(short)
        assert step(source)==a
    v=w+w[::-1].replace('C','c');x=''.join(X[c] for c in v)
    b=''.join(str(int(int(X[v[i-1]][-1])+int(X[c][0])>=14))+I[c] for i,c in enumerate(v))
    assert len(b)==len(x)==W
    B=0
    for d in b:B=(10*B+int(d))%Q
    assert 99*(10*B+1)%Q==0
    widths=[]
    for t in range(8):
        assert a!=a[::-1] and res(a,Q)==0,(m,t,res(a,Q))
        widths.append(len(a)-W)
        if t==5:
            c=0;actual=bytearray()
            for d,e in zip(a,reversed(a)):
                c=(d+e+c)//10;actual.append(48+c)
            assert actual==b.encode()+b'1'
        if t<7:a=step(a)
    assert widths==[0,0,0,0,1,1,2,2]
    assert a[-1]==9 and a[0]==8
    z=step(a);assert len(z)==W+3 and z[0]==7 and z[-1]==1 and z!=z[::-1]
    print('PASS rank',m,'width',W,'old pairs',k,'new groups',j,'8 rank-safe states; next actual G safe, not coalescence target',flush=True)

if __name__=='__main__':
    assert 10*(12222221-12111121)-101*10*(122221-121121)==0
    assert 10*(10000000-10011100)+101*10*(100100-100000)==-10000
    for m in (3,4):check(m)
