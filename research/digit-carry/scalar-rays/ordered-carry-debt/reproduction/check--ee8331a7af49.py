"""Exact integer diagnostic, not a Lean proof or an all-time certificate."""
def rev(x,m):
    r=0
    for _ in range(m):
        x,d=divmod(x,10);r=10*r+d
    return r
def digits(x,m): return [(x//10**i)%10 for i in range(m)]
def reduced(x,m,c):
    ds=digits(x,m); qs=[ds[i]+ds[m-1-i] for i in range(m)]
    cs=[c]
    for q in qs: cs.append((q+cs[-1])//10)
    d=[q-9*cs[m-i] for i,q in enumerate(qs)]
    assert all(0<=v<=9 for v in d)
    return sum(v*10**i for i,v in enumerate(d)),cs[-1]
def numeral(a,b,A,m): return (a+1)*10**(m+1)-10*A+b-10
def step(a,b,A,m):
    B=10**m;s=a+b;t,e=divmod(s,10);Q=A+rev(A,m)
    Z=(s+2)*B-Q+t-2
    if Z>=10*B:
        nxt=(1,e,20*B-1-Z,m+1);clock='G'
        c=1-t; r,k=reduced(A,m,c); H=nxt[2]; j=18-s+c
        assert H+rev(H,m+1)==j*B+11*r+j
    else:
        h,u=divmod(Z,B);nxt=(h,e,B-1-u,m);clock='F'
        D,k=reduced(A,m,1);U=nxt[2]
        assert U==Q+1-k*B and h==s+1-k
        assert 10*(U+rev(U,m))==9*Q+11*D+(1-10*k)*B+10-k
    n=numeral(a,b,A,m);n2=numeral(*nxt)
    assert n2==n+rev(n,m+2)
    assert 10**(nxt[3]+1)<=n2<10**(nxt[3]+2)
    return nxt,clock
TABLE=[(1,9,1,9,1),(1,0,2,90,10),(2,1,2,91,20),
(4,3,2,93,40),(8,7,2,97,80),(1,5,3,405,159),
(6,6,3,356,664),(1,2,4,6822,1317),(3,3,4,3953,3604),
(7,6,4,8016,7198),(1,3,5,66933,13306),(4,4,5,27264,47273),
(9,8,5,64538,93546)]
if __name__=='__main__':
    count=0
    for m in range(1,4):
        for A in range(10**m):
            for a in range(1,10):
                for b in range(10): step(a,b,A,m);count+=1
    print('Exact transition diagnostics:',count)
    for m in (5,6,10,20,200):
        B=10**m;st=(8,1,0,m);clocks=''
        for a,b,w,P,C in TABLE:
            st,c=step(*st);clocks+=c
            assert st==(a,b,P*B+C,m+w)
            assert a!=b or P!=rev(C,w)
            n=numeral(*st);assert n!=rev(n,st[3]+2)
        print('m=',m,'clock=',clocks)
