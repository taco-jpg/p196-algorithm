import random

def fold(w,c):
    raw=w+([2*c] if c>=0 else [])+w[::-1]
    a=[]; carry=0
    for x in raw:
        carry,d=divmod(x+carry,10);a.append(d)
    g=carry
    if g:a.append(g)
    m=len(a)//2
    return [a[i]+a[-1-i] for i in range(m)],a[m] if len(a)%2 else -1,a!=a[::-1],g

def canon(P,B,S):
    P=P[:];B=B[:];S=S[:];z=[];gain=0
    while P and P[-1]==B[-1]:
        x=P.pop();B=[x]+B[:-1];z.append(x)
    S=z[::-1]+S
    while S[:len(B)]==B:
        S=S[len(B):];gain+=1
    return P,B,S,gain

def macro(P,B,C,D,S,c):
    p,q,a,m=len(B),len(D),len(P),len(C)
    Y,d,safe,g=fold(P+B*3+C+D*3+S,c)
    P,B,C,D,S=Y[:a+p],Y[a+p:a+2*p],Y[a+2*p:a+3*p+m+q],Y[a+3*p+m+q:a+3*p+m+2*q],Y[a+3*p+m+2*q:]
    P,B,C,i=canon(P,B,C); C,D,S,j=canon(C,D,S)
    return P,B,C,D,S,d,safe,g,i-2,j-2

def integer_step(w,c,rng):
    hi=[];lo=[]
    for i,x in enumerate(w):
        a=rng.randint(max(1 if i==0 else 0,x-9),min(9,x));hi.append(str(a));lo.append(str(x-a))
    text=''.join(hi)+(str(c) if c>=0 else '')+''.join(lo[::-1]);n=int(text)
    v=str(n+int(text[::-1]));m=len(v)//2
    return [int(v[i])+int(v[-1-i]) for i in range(m)],int(v[m]) if len(v)%2 else -1,v!=v[::-1],len(v)-len(text)

if __name__=='__main__':
    rng=random.Random(196105);count=0; shifts=set(); neg=0
    for _ in range(5000):
        gen=lambda n:[rng.randrange(19) for _ in range(n)]
        P,B,C,D,S,c=gen(rng.randrange(7)),gen(rng.randrange(1,12)),gen(rng.randrange(7)),gen(rng.randrange(1,12)),gen(rng.randrange(7)),rng.randrange(-1,10)
        if (P or B)[0]==0:continue
        pp,bb,cc,dd,ss,d,safe,g,i,j=macro(P,B,C,D,S,c);shifts.add((c>=0,g,d>=0));neg+=i<0 or j<0
        for r,s in [(3,3),(3,9),(9,3),(7,15),(rng.randrange(3,20),rng.randrange(3,20))]:
            w=P+B*r+C+D*s+S
            pred=(pp+bb*(r+i)+cc+dd*(s+j)+ss,d,safe,g)
            assert integer_step(w,c,rng)==pred
            count+=1
    print('integer_audits=',count,'width_classes=',sorted(shifts),'negative_gain_examples=',neg)
