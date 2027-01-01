import random

def foldstep(w,c):
    # exact reciprocal raw coefficients, actual width and center
    raw=w+([] if c<0 else [2*c])+w[::-1]
    carry=0; out=[]
    for x in raw:
        carry,d=divmod(x+carry,10);out.append(d)
    g=carry
    if g:out.append(g)
    m=len(out)//2
    return [out[i]+out[-1-i] for i in range(m)],out[m] if len(out)%2 else -1,out!=out[::-1],g

def symbolic(P,B,S,c):
    p=len(B); a=len(P)
    Y,d,safe,g=foldstep(P+B*3+S,c)
    PP=Y[:a+p]; BB=Y[a+p:a+2*p]; SS=Y[a+2*p:]
    # exact identity for >=3 copies (proof in report)
    assert len(BB)==p
    return PP,BB,SS,d,safe,g

def canon(P,B,S):
    # leftmost periodic phase; then absorb complete copies on right
    P=list(P);B=list(B);S=list(S)
    z=[]
    while P and P[-1]==B[-1]:
        x=P.pop();B=[x]+B[:-1];z.append(x)
    S=z[::-1]+S
    gain=0;p=len(B)
    while S[:p]==B:
        S=S[p:];gain+=1
    return P,B,S,gain

def one(P,B,S,c):
    P,B,S,d,safe,g=symbolic(P,B,S,c)
    P,B,S,k=canon(P,B,S)
    return P,B,S,d,safe,g,k-2

if __name__=='__main__':
    rng=random.Random(27196)
    for _ in range(30000):
        P=[rng.randrange(19) for j in range(rng.randrange(8))]; B=[rng.randrange(19) for j in range(rng.randrange(1,12))]; S=[rng.randrange(19) for j in range(rng.randrange(8))];c=rng.randrange(-1,10)
        if (P or B)[0]==0:continue
        pp,bb,ss,d,s,g,dk=one(P,B,S,c)
        for r in [3,4,8]:
            assert foldstep(P+B*r+S,c)==(pp+bb*(r+dk)+ss,d,s,g),(P,B,S,c,r,pp,bb,ss,dk)
    print('passed')
