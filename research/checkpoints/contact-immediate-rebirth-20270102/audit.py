from itertools import product
import sys
sys.set_int_max_str_digits(0)

def step(n):return n+int(str(n)[::-1])
def stock(w):
    a=(len(w)-1)//2;b=len(w)//2;r=0
    while a>=0 and b<len(w) and w[a]==w[b]=='9':
        r+=1 if a==b else 2;a-=1;b+=1
    return r

def raw(w):return [int(w[i])+int(w[-1-i]) for i in range(len(w)//2)]
def rev(n,m):return int(str(n).zfill(m)[::-1])
def carry(q,c=0):
    for x in q:c=(x+c)//10
    return c

def classify(w):
    q=raw(w);r=0
    if len(w)%2:return 0
    for x in reversed(q):
        if x!=9:break
        r+=1
    if not r or carry(q[:-r]):return 0
    g=carry(q+q[::-1]);return 2*r-g

def audit():
    total=0;cases={};positive=0;returns=0
    for m in (1,2):
        p=10**m
        for A,C in product(range(p//10,p),range(p)):
            if A%10==9 and C//(p//10)==9:continue
            H=A+rev(C,m)+1;V=2*p-C-rev(A,m);g=int(H>=p);b=int(V>p);d=1 if g else 2 if b else 0
            for s in range(1,d+1):
                n=(A+1)*10**(m+s)-(p-C);w=str(step(n));assert stock(w)==0
                w2=str(step(int(w)));actual=stock(w2)
                if not g:assert actual==0
                else:
                    assert actual==classify(w)
                    q0=A%10+C//(p//10)
                    if actual:assert q0==(0 if b else 9)
                total+=1;key=(g,b,s);cases[key]=cases.get(key,0)+1;positive+=bool(actual)
    E={(0,1,8),(1,1,9),(0,0,9)};O={(0,0,0),(1,0,1),(1,1,0)}
    def edges(S):
        return {(a,q,(li,(q+h)//10,(q+li)%10)) for a in S for l,h,z in [a] for q,li in product(range(19),range(2)) if (q+li)//10==l and z+(q+h)%10==9}
    for S,T,Q in [(E,O,{0,9}),(O,E,{9,18})]:
        es=edges(S);assert {t for a,q,t in es}==T and {q for a,q,t in es}==Q
    A,C,m,D,G=904,508,3,0,0;hits=[];contacts=0
    for t in range(1,3001):
        p=10**m;H=A+rev(C,m)+1;V=2*p-C-rev(A,m);g=int(H>=p);b=int(V>p);T=(2*p if b else p)-V;d=1 if g else 2 if b else 0
        for s in range(D+1,D+d+1):
            if s<36 or (s-36)%24:continue
            n=(A+1)*10**(m+s-D)-(p-C);w=str(step(n));actual=stock(str(step(int(w))))
            assert actual==(classify(w) if g else 0);contacts+=1
            if actual:hits.append((s,t,actual))
            w2=str(step(int(w)))
            if len(w2)>=42 and w2.startswith('904') and w2.endswith('508') and set(w2[3:-3])=={'9'}:
                assert g and raw(w)==[8,10,4]+[9]*((len(w)-6)//2)
                assert (t+1)%6==0 and len(w2)-6==s+G+g
                returns+=1
        D+=d;G+=g
        if g:A,C,m=H,(8 if b else 9)*p+T,m+1
        elif b:A,C,m=10*H+9,8*p+T,m+1
        else:A,C=H,T
    print('exhaustive contact controls:',total,cases,'positive:',positive)
    print('packet phases: exact closure',len(edges(E)),len(edges(O)))
    print('fixed-cap contacts:',contacts,'births:',hits,'exact returns:',returns)
if __name__=='__main__':audit()
