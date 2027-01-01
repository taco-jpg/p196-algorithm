"""Exact integer replay of the arbitrary-word physical carry certificate.
Not an all-time Lychrel proof. Python standard library only.
"""
from collections import Counter
from random import Random
import sys
Q=10**12
CAP=(156194078440,219142272173)
PAIRS=[
((237930199681,97823056553),(113588119900,261989508863)),
((395584218910,27872005454),(148908085152,293857127301)),
((245920199960,49225138392),(157516319023,253992947100)),
((123701379891,360922374943),(203896916661,247983718283)),
((201471606181,248745693433),(339349255140,101256117313)),
((153189309003,190625927160),(327950983851,9794299902)),
((218591007341,127960622233),(278998897752,258379158801))]
def R(x):
    assert 0<=x<Q
    return int(str(x).zfill(12)[::-1])
def rows(ab,cap=False):
    a,b=ab; p,q=a+b,R(a)+R(b)
    assert 0<=p<Q and 0<=q<Q
    u,v=p+R(q),q+R(p)
    assert 0<=u<Q and 0<=v<Q
    l,r=u+R(v),v+R(u)
    assert Q<=l<2*Q-1 and Q<=r<2*Q-1
    x,y=l+1-Q,r+(0 if cap else 1)-Q
    return a,R(b),p,q,u,v,x,y
def charge(ab,cap=False):
    a,b,p,q,u,v,x,y=rows(ab,cap)
    vals=[a+b,p+q,u+v,x+y+int(cap),x+y+10*(R(x)+R(y))+2*int(cap)]
    return tuple((z%3,z%37,z%101) for z in vals)
def add(a,b):
    return tuple(tuple((x+y)%m for x,y,m in zip(c,d,(3,37,101))) for c,d in zip(a,b))
ZERO=((0,0,0),)*5
C0=charge(CAP,True); C=[add(charge(a),charge(b)) for a,b in PAIRS]
assert C0==((0,0,37),(0,13,0),(0,0,79),(0,25,44),(0,16,8))
assert C==[
((0,0,0),(0,0,0),(0,0,0),(0,0,20),(0,31,0)),
((0,0,0),(0,0,0),(0,0,0),(0,2,24),(0,31,89)),
((0,0,0),(0,0,0),(0,0,0),(0,3,83),(0,0,6)),
((0,0,0),(0,0,0),(0,0,0),(0,25,24),(0,15,6)),
((0,0,0),(0,0,0),(0,0,0),(0,24,2),(0,6,2)),
((0,0,0),(0,0,0),(0,0,0),(0,12,22),(0,3,69)),
((0,0,0),(0,0,0),(0,0,0),(0,12,44),(0,2,89))]
def sumc(ids,base=ZERO):
    for i in ids:base=add(base,C[i])
    return base
PREFIX_COUNTS=(0,0,0,0,2,1,3)
NEUTRAL_COUNTS=((2,8,2,15,3,0,1),(5,1,8,12,4,1,7))
def expand(counts):
    return tuple(i for i,c in enumerate(counts) for _ in range(c))
PREFIX=expand(PREFIX_COUNTS)
NEUTRAL=[expand(c) for c in NEUTRAL_COUNTS]
TARGET=sumc(PREFIX,C0)
assert TARGET==((0,0,37),(0,13,0),(0,0,79),(0,10,0),(0,0,45))
assert all(sumc(q)==ZERO for q in NEUTRAL)
def concat(xs):
    n=0
    for x in xs:n=n*Q+x
    return n
def actual_reverse(n):return int(str(n)[::-1])
def run(ids):
    assert sumc(ids,C0)==TARGET
    blocks=[CAP]+[ab for i in ids for ab in PAIRS[i]]
    data=[rows(ab,i==0) for i,ab in enumerate(blocks)];m=len(data)
    expected=[]
    for j in range(4):
        l=[r[2*j] for r in data];rr=[r[2*j+1] for r in reversed(data)]
        n=concat(l+rr)+(Q**(2*m) if j==3 else 0)
        expected.append(n)
    expected.append(expected[-1]+actual_reverse(expected[-1]))
    for t,n in enumerate(expected):
        assert len(str(n))==24*m+(t>=3)
        assert n!=actual_reverse(n)
        assert (n%3,n%37,n%101)==TARGET[t]
        if t:assert expected[t-1]+actual_reverse(expected[t-1])==n
    assert expected[0]%111==expected[2]%111==expected[4]%111==0
    assert expected[1]%3333==expected[3]%3333==0
    assert expected[0]%101 and expected[2]%101 and expected[4]%101
    assert expected[1]%37 and expected[3]%37
    return expected
if __name__=='__main__':
    if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
    print('CAP',C0,'PACKET CHARGES',C,sep='\n')
    print('PREFIX',PREFIX,'TARGET',TARGET)
    print('NEUTRAL',[dict(Counter(x)) for x in NEUTRAL])
    base=run(PREFIX)
    print('minimal seed width',len(str(base[0])),'stage widths',[len(str(x)) for x in base])
    print('heads/tails',[(str(x)[:16],str(x)[-16:]) for x in base])
    print('stage0-4 residues mod 111,3333:',[(x%111,x%3333) for x in base])
    print('seed',base[0])
    rng=Random(20270101)
    for w in ((),(0,),(1,),(0,1),(1,0),(0,0,1)):
        ids=list(PREFIX)+[i for j in w for i in NEUTRAL[j]];rng.shuffle(ids)
        ns=run(ids);print('mixed check',w,'width',len(str(ns[0])))
    print('PASS literal checks; see README for symbolic arbitrary-word proof; no all-time renewal claimed.')
