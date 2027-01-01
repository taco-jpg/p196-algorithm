import json
from functools import lru_cache
P=(17,5,0,2,1,9,15,18,14,9,3,4,4,14,1,5,11,7,1,15,12,7,9,9,12,14,4,0,6,5,17)
G=(1,0,1,0,1,0,1,0)
H=((17,5,0),(8,13,5),(17,6,11),(8,14,8),(17,8,17),(8,16,16),(17,13,14),(8,12,9))
start=tuple((0,g,g) for g in G)
@lru_cache(None)
def arc(s,x,col):
    def go(i,q,ports):
        if i==8:
            if q==x:yield ports
            return
        if col<3 and q!=H[i][col]:return
        l,h,d=s[i];g=G[i]
        for b in (0,1):
            if (q+b)//10!=h:continue
            out=(q+l)%10+(d if g else (q+b)%10)
            yield from go(i+1,out,ports+(((q+l)//10,b,(q+b)%10 if g else 0),))
    return tuple(go(0,x,()))
def step(S,x,col=3):return frozenset(t for s in S for t in arc(s,x,col))
def run(S,w,start_col=3):
    for i,x in enumerate(w,start_col):S=step(S,x,min(3,i))
    return S
def charge(s,k):
    l,h,d=s[6];lf,hf,_=s[7]
    a=(-1)**k*(-2*(l-h+d)-lf-hf)%11
    b=sum(2**(7-i)*(-l+h-g*d) for i,((l,h,d),g) in enumerate(zip(s,G)))
    assert b%3==0
    return a,(-b//3)%3
D=json.load(open('neutral.json'));W=tuple(D['w']);U=tuple(D['u'])
S=run(frozenset((start,)),P,0)
assert len(S)==16
assert run(S,W)==S and run(S,U)==S
assert len(W)==104 and len(U)==118
assert sum(W)-9*len(W)==-36 and sum(U)-9*len(U)==36
assert sum((-1)**i*x for i,x in enumerate(W))==sum((-1)**i*x for i,x in enumerate(U))==0
assert W+U!=U+W
# Audit exact prefix charge transport at every certificate cut.
checks=0
for w in [P,P+W,P+U,P+W+U,P+U+W]:
    S0=frozenset((start,));m=a=0
    for i,x in enumerate(w):
        S0=step(S0,x,min(3,i));assert S0
        m+=x;a+=(-1)**i*x
        for s in S0:
            assert charge(s,i+1)==(a%11,m%3)
            checks+=1
print('exact subset return:',len(S),'lengths:',len(W),len(U),'charge checks:',checks)
print('root charge:',charge(next(iter(S)),len(P)))
