from stock import one,foldstep
import random

def integer(w,c,rng):
    high=[];low=[]
    for i,x in enumerate(w):
        a=rng.randint(max(x-9,1 if i==0 else 0),min(9,x));high.append(str(a));low.append(str(x-a))
    n=int(''.join(high)+('' if c<0 else str(c))+''.join(low[::-1]));z=str(n+int(str(n)[::-1]));m=len(z)//2
    return [int(z[i])+int(z[-1-i]) for i in range(m)],int(z[m]) if len(z)%2 else -1,z!=z[::-1],len(z)-len(str(n))

rng=random.Random(196203);checks=0
for _ in range(20000):
    P=[rng.randrange(19) for j in range(rng.randrange(11))]; B=[rng.randrange(19) for j in range(rng.randrange(1,21))]; S=[rng.randrange(19) for j in range(rng.randrange(11))]; c=rng.randrange(-1,10)
    if (P or B)[0]==0:continue
    pp,bb,ss,d,s,g,dk=one(P,B,S,c)
    for r in (3,4,rng.randrange(5,31)):
        w=P+B*r+S
        assert integer(w,c,rng)==(pp+bb*(r+dk)+ss,d,s,g)
        checks+=1
print('direct original integer audits',checks)
