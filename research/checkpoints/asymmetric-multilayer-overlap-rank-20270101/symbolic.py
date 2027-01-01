"""Exact symbolic lane continuation, not a renewal proof.
A state represents sum a*10^(i*m+offset) for m above an explicit guard."""
from collections import defaultdict
from verify import rev, rank_family, ivalue

def normalize(terms):
    L=defaultdict(list)
    for i,o,a in terms:
        if a: L[i].append((o,a))
    out=[]
    for i,T in sorted(L.items()):
        o=min(t[0] for t in T)
        a=sum(a*10**(s-o) for s,a in T)
        if a:
            while a%10==0: a//=10; o+=1
            out.append((i,o,a))
    return tuple(out)

def bound(P):
    M=1; b=0
    for k,(i,o,a) in enumerate(P):
        if i==0: assert o>=0
        else: M=max(M,(-o+i-1)//i)
        v=a-b
        if k+1<len(P):
            j,s,_=P[k+1]; r=max(1,len(str(v if v>=0 else -v-1)))
            M=max(M,(r+o-s)//(j-i)+1)
        b=int(v<0)
    return M

def reflect(P):
    assert P[-1][2]>0
    b=0; rows=[]
    for k,(i,o,a) in enumerate(P):
        v=a-b
        if k+1<len(P):
            r=max(1,len(str(v if v>=0 else -v-1))); out=int(v<0)
        else:
            assert v>=0
            r=len(str(v)) if v else 0; out=0
        C=rev(v%10**r,r)+out-b*10**r
        rows.append((i,o,r,C)); b=out
    M,O,_=P[-1]; W=O+rows[-1][2]
    return normalize((M-i,W-o-r,C) for i,o,r,C in rows),(M,W)

def evaluate(P,m): return sum(a*10**(i*m+o) for i,o,a in P)

def seed():
    B=[[(1,0,1)],[(1,0,1),(0,0,1)],[(1,0,1)],[(1,0,1),(0,0,1)],[(1,0,1),(0,0,2)],[(1,0,1),(1,-1,1),(0,0,12)]]
    T=[]
    for p,A in zip([0,3,9,12,17,22],B):
        for i,o,a in A: T.extend([(p+i+3,o,a),(p+i,o,-a)])
    return normalize(T)

def signature(P):
    I,O=next((i,o) for i,o,a in P if i>0)
    return (O%I,tuple((i,I*o-i*O,a) for i,o,a in P)),(I,O)

if __name__=='__main__':
    P=seed(); seen={}; maxB=3
    for t in range(1000):
        maxB=max(maxB,bound(P)); R,W=reflect(P)
        D=normalize(list(P)+[(i,o,-a) for i,o,a in R])
        if not D:
            print('symbolic palindrome',t,'minimum m',maxB); break
        maxB=max(maxB,bound(D))
        s,(I,O)=signature(P)
        if s in seen:
            old,oldO=seen[s]; d=(O-oldO)//I
            print('exact affine repeat',old,t,'m increment',d,'minimum m',maxB); break
        seen[s]=(t,O)
        if t in [0,1,2,3,10,50,100,500,999]:
            print('t',t,'lanes',len(P),'true width',W,'guard',maxB,'max coeff digits',max(len(str(abs(a))) for i,o,a in P))
        if t<30:
            m=max(40,maxB); n=evaluate(P,m); rr=evaluate(R,m)
            assert rr==int(str(n)[::-1])
            assert len(str(n))==W[0]*m+W[1]
            if t==0: assert n==ivalue(rank_family(m)[0])
        P=normalize(list(P)+list(R))
    else: print('No affine m-shift renewal in this exact symbolic trajectory through 999, not an all-time exclusion.')
