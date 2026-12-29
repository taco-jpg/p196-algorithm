"""Re-evaluate two raw seven-step states. Use the saved six-step table and literal high- and low-side carries."""
import numpy as np,sys
from pathlib import Path
from context import fold,orbit,value
assert __debug__
raw=np.fromfile(sys.argv[1],sep=' ',dtype=np.int32)
assert raw[0]==740849
T=raw[1:].reshape(740849,20)
def state(w):
    p=[ord(c)-97 for c in w[:-1]]
    assert p[0]==17
    # A leading 17 already rules out both immediately forbidden patterns.
    low=0;digits=[]
    for x in p:
        digits.append((x+low)%10)
        low=(x+low)//10
    response=[]
    for bit in (0,1):
        high=bit;opposite=[]
        for x in reversed(p):
            opposite.append((x+high)%10)
            high=(x+high)//10
        assert high==1
        pairs=[u+v for u,v in zip(digits,[1]+opposite[::-1])]
        j=0
        for x in pairs:j=int(T[j,x+1])
        response.append((j,opposite[0]))
    return (3,low,*response,w[-1])
s=dict(orbit(63))[62];v=fold(8409)
assert s=='ramcrdbbogjobieA' and v=='reA'
print(s,state(s))
print(v,state(v))
assert state(s)==state(v)
n=8409
for k in range(1,13):
    n+=int(str(n)[::-1])
    assert (str(n)==str(n)[::-1])==(k==12)
assert n==8836886388
print('PASS',n)
