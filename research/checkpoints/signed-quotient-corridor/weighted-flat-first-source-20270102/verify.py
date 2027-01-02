from itertools import product
from collections import Counter

def w(q): return 10-abs(q-9)
def ed(s,g):
    l,h,L,H,p=s
    for q in range(19):
        a,y=divmod(q+l,10)
        for b in range(2):
            if (q+b)//10!=h: continue
            z=(q+b)%10; r=y+z
            if not g:
                if r<=9: yield (a,b,0,0,0),q
                continue
            A,Y=divmod(r+L,10)
            if Y!=p: continue
            for B in range(2):
                if (r+B)//10==H: yield (a,b,A,B,(r+B)%10),q

def end(s,odd,g):
    l,h,L,H,p=s
    if not odd: return int(l==h and (not g or L==H))
    total=0
    for d in range(10):
        q=2*d
        if (q+l)//10!=h: continue
        r=2*((q+l)%10)
        total+= (r<=9) if not g else ((r+L)//10==H and (r+L)%10==p)
    return total

def count(M,g,div=False):
    s=(0,0,0,int(g),int(g)); D={(s,0):1}
    for i in range(M//2):
        E=Counter()
        for (s,r),v in D.items():
            for t,q in ed(s,g):
                for a in range(max(0,q-9),min(9,q)+1):
                    if i==0 and q-a==0: continue
                    R=(r+(-1)**i*(q if M%2 else 2*a-q))%11 if div else 0
                    E[t,R]+=v
        D=E
    if not div: return sum(v*end(s,M%2,g) for (s,r),v in D.items())-int(M==1 and not g)
    total=0
    for (s,r),v in D.items():
        if M%2==0:
            total+=v*(r==0)*end(s,False,g); continue
        l,h,L,H,p=s
        for d in range(int(M==1),10):
            q=2*d
            if (r+(-1)**(M//2)*d)%11 or (q+l)//10!=h: continue
            rr=2*((q+l)%10)
            total+=v*((rr<=9) if not g else ((rr+L)//10==H and (rr+L)%10==p))
    return total

def cert(g):
    start=(0,0,0,int(g),int(g)); states={start}; frontier=[start]
    while frontier:
        s=frontier.pop()
        for t,q in ed(s,g):
            if t not in states: states.add(t); frontier.append(t)
    S=sorted(states); B={s:Counter() for s in S}
    for s in S:
        for t,q in ed(s,g): B[s][t]+=w(q)
    v={s:1 for s in S}
    for _ in range(7 if g else 5):
        v={s:1+sum(n*v[t] for t,n in B[s].items()) for s in S}
    rate=11 if g else 54
    assert len(S)==(14 if g else 4)
    assert all(sum(n*v[t] for t,n in B[s].items())<=rate*v[s] for s in S)
    for odd in (False,True):
        a=1775619 if g else (94784560 if odd else 284353681)
        c=10 if g else (4 if odd else 1)
        assert all(a*end(s,odd,g)<=v[s] for s in S)
        assert v[start]<=c*a
    print('certificate',g,len(S),rate,[v[s] for s in S])
if __name__=='__main__':
    for g in (False,True): cert(g)
    C=Counter()
    for n in range(1,1000000):
        N=str(n);y=n+int(N[::-1]);Y=str(y)
        if len(Y)!=len(N):continue
        z=y+int(Y[::-1]);Z=str(z)
        if Z!=Z[::-1]:continue
        g=len(Z)>len(Y)
        C[len(N),g,False]+=1
        if n%11==0:C[len(N),g,True]+=1
    for M in range(1,7):
        for g,d in product([False,True],repeat=2):
            v=count(M,g,d);assert v==C[M,g,d],(M,g,d,v,C[M,g,d])
        print(M,*[count(M,g,d) for g,d in product([False,True],repeat=2)])
    for M in (8,10,20,40):print(M,*[count(M,g,d) for g,d in product([False,True],repeat=2)])
