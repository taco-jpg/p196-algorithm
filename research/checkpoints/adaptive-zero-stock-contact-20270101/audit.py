"""Exact regressions of adaptive zero-stock identities; not an infinite proof."""
import random
from itertools import product

def R(x,w):
    assert 0 <= x < 10**w
    return int(str(x).zfill(w)[::-1])

def step(x): return x + int(str(x)[::-1])
def word(A,B,h,M,m,r):
    return int(str(A).zfill(h)+'0'*r+str(M).zfill(m)+'0'*r+str(B).zfill(h))

def adaptive(A,B,h,M,m,r):
    H,J=10**h,10**m
    P,S,T=A+R(B,h),B+R(A,h),M+R(M,m)
    g,l,b=P//H,S//H,T//J
    a=max(g,l); d=a+max(0,b-g)
    assert r>=1
    if r<d:
        assert (r,g,l,b,a,d)==(1,0,1,1,1,2)
        return (10*P+1,S,h+1,T-J,m,0),(g,l,b),d
    return (P*10**(a-g),S,h+a,T*10**(d-a),m+g-2*a+2*d,r-d),(g,l,b),d

graph=set()
for q,l,k in product(range(19),range(2),range(2)):
    u,v=(q+l)//10,(q+k)//10
    if (q+l)%10+(q+k)%10==9:
        graph.add(((l,v),q,(u,k)))
assert graph=={((0,0),4,(0,1)),((0,1),14,(1,1)),((1,1),14,(1,0)),((1,0),4,(0,0)),((0,1),9,(0,1)),((1,0),9,(1,0))}

rng=random.Random(19620270101)
counts={}; collisions=0; n=0
for _ in range(30000):
    h=rng.randint(1,5);m=rng.randint(1,6);r=rng.randint(1,8)
    A=rng.randrange(10**(h-1),10**h);B=rng.randrange(10**h);M=rng.randrange(1,10**m)
    if M<10**(m-1) and M%10==0: continue
    args=(A,B,h,M,m,r);new,flags,d=adaptive(*args)
    assert step(word(*args))==word(*new)
    a2,b2,h2,m2,w2,r2=new
    assert len(str(word(*new)))==2*h+2*r+m+flags[0]==2*h2+2*r2+w2
    assert 10**(h2-1)<=a2<10**h2 and 0<=b2<10**h2 and 0<=m2<10**w2
    if r>=d:
        assert m2>0 and (m2>=10**(w2-1) or m2%10!=0)
    else: collisions+=1
    counts[flags]=counts.get(flags,0)+1;n+=1
assert len(counts)==8 and collisions
print('adaptive integer controls',n,'flags',sorted(counts.items()),'collision controls',collisions)

trans=0
for _ in range(1000):
    q=[]
    for _ in range(rng.randint(1,25)):
        if rng.randrange(2):q+=[9]
        else:q += [14,14]+[9]*rng.randint(0,12)+[4,4]
    L=''.join(str(min(x,9)) for x in q)
    V=''.join(str(x-min(x,9)) for x in reversed(q))
    x=int('45'+L+'9'+V+'00');y=step(x);z=step(y)
    assert all(str(v)!=str(v)[::-1] for v in (x,y,z))
    assert z==word(92,18,2,7,1,len(q));trans+=2
print('mixed grammar transitions',trans)

args=(92,18,2,7,1,1000); rows=[]
for t in range(22):
    A,B,h,M,m,r=args
    assert A!=R(B,h)
    rows.append((t,A,B,h,M,m,1000-r))
    if t==21:break
    args,flags,d=adaptive(*args)
    if t==20: assert flags==(0,1,1) and d==2
assert rows[-1]==(21,2229754455170,1706534678222,13,112472554175300,15,13)
for row in rows:print(row)
checks=0
for r in range(1,201):
    args=(92,18,2,7,1,r);x=word(*args)
    for t in range(21):
        if args[-1]==0:break
        args,flags,d=adaptive(*args);x=step(x);checks+=1
        assert x==word(*args) and str(x)!=str(x)[::-1]
    if r>=13:
        assert args==(2229754455170,1706534678222,13,112472554175300,15,r-13)
    if r==12:
        assert args==(2229754455171,1706534678222,13,1247255417530,13,0)
print('calendar integer transitions',checks)
