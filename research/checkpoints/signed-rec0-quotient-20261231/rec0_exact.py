"""Physical rec0 coefficient recurrence and independent decimal controls.
Source: P196/SeamPeriod76/AssemblyModEleven/Data.lean, rootHeads/outerBands.
All rows are LSB first. Python integers supply a separate arithmetic engine.
"""
import random,sys
B=[
[17,5,0,1,13,4,14,12,9,8,15,16,17,13,17,9,1,4,4,11,8,16,0,9,14,11,9,11,6,13,18,9,4,7,17,15,9,7,13],
[8,13,5,1,5,8,9,8,2,18,14,13,15,12,12,7,11,5,8,6,10,15,7,10,4,7,2,2,8,10,13,8,14,11,15,14,5,17,11],
[17,6,11,2,10,16,18,16,5,17,10,8,12,6,5,16,2,11,16,13,1,11,16,0,9,14,4,4,17,1,7,18,9,4,12,9,12,15,4],
[8,14,8,4,3,8,16,16,12,13,9,9,11,9,11,12,9,4,9,11,5,3,9,7,10,4,9,8,12,9,8,16,8,14,7,3,3,9,10],
[17,8,17,8,6,17,13,14,6,8,0,0,4,0,4,5,9,10,9,2,11,6,18,15,0,9,18,17,4,9,18,12,18,8,15,6,7,9,1],
[8,16,16,16,14,14,12,9,11,14,8,0,4,4,4,9,15,0,0,12,4,8,15,15,6,10,8,17,12,14,8,12,12,17,14,12,13,16,10],
[17,13,14,14,10,10,6,0,4,9,17,0,8,8,9,9,10,1,1,4,9,17,11,11,14,0,18,15,6,9,18,5,6,16,10,6,8,14,1],
[8,12,9,10,6,2,7,6,4,14,7,8,8,16,18,9,0,2,2,5,14,7,10,4,7,5,9,15,12,16,8,14,11,13,8,7,14,13,6]]
W=[
[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],
[12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],
[6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],
[10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],
[2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],
[3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],
[7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],
[8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]]
def norm(a,c=0):
    d=[]
    for x in a:
        c,y=divmod(x+c,10);d.append(y)
    return d,c
def pairs(d):return [x+y for x,y in zip(d,d[::-1])]
def wordstep(a):
    d,c=norm(a);return pairs(d+([c] if c else []))
def val(a):
    n=0
    for x in reversed(a): n=10*n+x
    return n
def numeric(n):return n+int(str(n)[::-1])
def frame(t,k,c):
    f=W[t]*k;return f+c+f[::-1]
def template(t,k,c):return B[t]+frame(t,k,c)+B[t][::-1]
LOW=[norm(b)[1] for b in B]
HIGH=[norm(w[::-1])[1] for w in W]
GAMMA=[norm(b[::-1],h)[1] for b,h in zip(B,HIGH)]
MARK=[[norm(b[::-1],h)[0][0]] if g else [] for b,h,g in zip(B,HIGH,GAMMA)]
def inside(c):
    y=frame(0,1,c)
    for t in range(8):
        d,k=norm(y,LOW[t]);assert k==HIGH[t]
        y=pairs(d+MARK[t])
    return y
def macro(c):
    y=inside(c);k=0
    while len(y)>=40 and y[:20]==W[0] and y[-20:]==W[0][::-1]:
        y=y[20:-20];k+=1
    return y,k-1
def verify():
    rng=random.Random(731)
    h=W[0][:];h[2]=10;positive=h+[8]+h[::-1]
    controls=[[],[0],[18],[9,9],positive]
    for j in range(600):
        h=[rng.randrange(19) for _ in range(rng.randrange(80))]
        controls.append(h+([2*rng.randrange(10)] if j%2 else [])+h[::-1])
    rows=0
    for c in controls:
        y,delta=macro(c)
        for q in (2,3,8):
            p=template(0,q,c);n=val(p)
            assert p==p[::-1]
            for t in range(9):
                f=B[t%8]+W[t%8]
                assert len(p)>=2*len(f) and p[:len(f)]==f and p[-len(f):]==f[::-1]
                assert val(p)==n and str(n)!=str(n)[::-1]
                rows+=1
                if t<8:
                    p=wordstep(p);n=numeric(n)
            assert p==template(0,q+delta,y)
            assert len(y)==len(c)+4-40*delta
    assert macro(positive)==([17,9,10,9,17],1)
    print('LOW',LOW,'HIGH',HIGH,'GAMMA',GAMMA,'MARK',MARK)
    print('independent integer / full-word / complete phase guard rows:',rows)
    print('positive source:',positive,'target:',macro(positive))
if __name__=='__main__':verify()
