"""Four-clock exact cut-only reconstruction (see README).
Paper proof; no passing cap16 witness or Lean check claimed.
Standalone extraction of the locally tested decoder.
"""
from random import Random

def local_column(q, cut, g):
    l, h, d = cut
    for b in (0, 1):
        if (q+b)//10 != h:
            continue
        yield ((q+l)%10 + (d if g else (q+b)%10),
               ((q+l)//10, b, (q+b)%10 if g else 0))

def decode_block(a, b):
    if len(a) != 4 or len(b) != 4:
        return None
    for v in (a,b):
        for t,(l,h,d) in enumerate(v):
            if l not in (0,1) or h not in (0,1) or not 0<=d<=9 or (t and d):
                return None
    def after_growth(c):
        l,h,d=c[0]
        return (h-l-d)%11
    r=(-after_growth(a)-after_growth(b))%11
    l,h,d=a[1]
    ll,hh,dd=b[1]
    choices=[x for x in range(r,19,11) if (x+l)//10==ll and (x+hh)//10==h]
    if len(choices)!=1:
        return None
    q1=choices[0]
    l,h,d=a[0]
    ll,hh,dd=b[0]
    q0=q1-d+10*ll-l
    if not 0<=q0<=18:
        return None
    q=q0
    row=[q]
    for t in range(4):
        z=[x for x,y in local_column(q,a[t],t==0) if y==b[t]]
        if len(z)!=1:
            return None
        q=z[0]
        row.append(q)
    assert row[1]==q1
    return tuple(row)

def block_tests():
    rng=Random(712196)
    pos=neg=0
    for _ in range(50000):
        q=rng.randrange(19)
        a=[]; b=[]
        for t in range(4):
            l=rng.randrange(2)
            h_in=rng.randrange(2)
            g=t==0
            d=rng.randrange(10) if g else 0
            h,hi=divmod(q+h_in,10)
            ll,lo=divmod(q+l,10)
            a.append((l,h,d))
            b.append((ll,h_in,hi if g else 0))
            q=lo+(d if g else hi)
        if rng.randrange(2)==0:
            i=rng.randrange(4)
            l,h,d=b[i]
            b[i]=(1-l,h,d)
        A=(a[0][1]-a[0][0]-a[0][2])%11
        B=(b[0][1]-b[0][0]-b[0][2])%11
        ex=[]
        for q0 in range(19):
            q=q0;v=[q]
            for t in range(4):
                z=[x for x,y in local_column(q,a[t],t==0) if y==b[t]]
                if len(z)!=1: break
                q=z[0];v.append(q)
            else:
                if (v[1]+A+B)%11==0: ex.append(tuple(v))
        got=decode_block(a,b)
        assert len(ex)<=1 and (got is None if not ex else got==ex[0])
        if ex: pos+=1
        else: neg+=1
    print('four-clock noncyclic tile accept',pos,'reject',neg)
    assert (pos,neg)==(25046,24954)

if __name__=='__main__':
    block_tests()
