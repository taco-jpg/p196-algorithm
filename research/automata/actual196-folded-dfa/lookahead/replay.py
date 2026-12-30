"""Replay the on-demand preimage collisions using the original S6 table."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
import sys
import numpy as np
assert __debug__
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'round3'))
from context import fold,orbit,value,step
T=np.fromfile(sys.argv[1],sep=' ',dtype=np.int32)
assert T[0]==740849 and T.size==1+20*T[0]
T=T[1:].reshape(-1,20)
def init(z):
    if z[0]<=9 and max(z)<=9:return 1
    if z[0]==11 and set(z)<={0,11}:return 2
    return 3
@lru_cache(24000)
def side(z):
    # Normalize low digits by exact base-ten arithmetic. The unpaired
    # last high digit is remembered only in the overflow branch.
    def integer(digits):
        n=0
        for x in digits:n=10*n+x
        return n
    n=len(z)
    left=str(integer(z[::-1])).zfill(n+1)
    right=integer(z)
    low=bytes(map(int,left[:0:-1]))
    parts=[init(z),int(left[0])]
    kinds=[]
    for carry in [0,1]:
        high=str(right+carry).zfill(n+1)
        parts.append(int(high[-1]) if high[0]=='1' else -1)
        high=high[:n] if high[0]=='1' else high[1:]
        kinds.append(bytes(a+int(b) for a,b in zip(low,high)))
    return tuple(parts),tuple(kinds)
@lru_cache(16000)
def sixth(z):
    j=0
    for x in z:j=int(T[j,1+x])
    return j
@lru_cache(100000)
def same(p,q,k):
    if k==6:return sixth(p)==sixth(q)
    a,u=side(p);b,v=side(q)
    return a==b and all(same(x,y,k-1) for x,y in zip(u,v))
def sums(z):
    assert 'A'<=z[-1]<='K' and z[0]>'a' and all('a'<=c<='s' for c in z[:-1])
    return bytes(ord(c)-97 for c in z[:-1])
def verify(k,t,z,d):
    w=actual[t]
    assert z[-1]==w[-1]
    assert same(sums(w),sums(z),k),(k,t,z)
    n=value(z)
    for i in range(d+1):
        s=str(n)
        assert (s==s[::-1])==(i==d)
        if i<d:n+=int(s[::-1])
    return n
cases=[]
for file in sys.argv[2:]:
    for row in Path(file).read_text().splitlines():
        h,t,w,d,*_=row.split()
        cases.append((int(h),int(t),w,int(d)))
assert cases
wanted={x[1] for x in cases}
actual={t:w for t,w in orbit(1+max(wanted)) if t in wanted}
files=Path(sys.argv[1]).parent
layers=[None]+[np.fromfile(files/('filter%d.dfa'%i),sep=' ',dtype=np.int32)[1:].reshape(-1,20) for i in range(1,6)]+[T]
def run(a,p):
    i=0
    for x in p:i=int(a[i,1+x])
    return i
counts=Counter();joint=Counter()
for case in sorted(set(cases)):
    h,t,w,d=case
    pal=verify(*case)
    if not counts[h]:print(h,t,w,d,pal,flush=True)
    counts[h]+=1
    x=sums(actual[t]);y=sums(w)
    if all(run(layers[k],x)==run(layers[k],y) for k in range(1,7)) and all(same(x,y,k) for k in range(7,h)):
        joint[h]+=1
assert counts==joint
print('PASS',len(cases),'records;',sum(counts.values()),'unique',sorted(counts.items()))
print('Jointly equal through the stated depth',sorted(joint.items()))

if counts[18]:
    full={w for h,t,w,d in cases if h==18 and t==4381}
    assert len(full)==32 and 'qcidfeeB' in full
    assert all(len(w)==8 and w[-1]=='B' for w in full)
    assert len(actual[4381])==917 and actual[4381][-1]=='B'
    n=700000004453829
    assert fold(n)=='qcidfeeB'
    for i in range(1,30):
        n=step(n)
        assert (str(n)==str(n)[::-1])==(i==29)
    assert n==897834774354585453477438798
    print('Position 4381: 916 pairs vs 7 pairs, shared center 0, difference 909 pairs')
    print('Example: 700000004453829 first reaches',n,'after 29 steps')
