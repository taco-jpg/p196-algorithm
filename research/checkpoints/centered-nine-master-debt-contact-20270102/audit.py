"""Exact integer and master-cap controls; not a Lean certificate."""
import random, sys
sys.set_int_max_str_digits(0)

def rev(n): return int(str(n)[::-1])
def padrev(n,m): return int(str(n).zfill(m)[::-1])
def word(m,A,C,s):
    assert m>=1 and s>=1 and 10**(m-1)<=A<10**m and 0<=C<10**m
    assert not (A%10==9 and C//10**(m-1)==9)
    return int(str(A)+'9'*s+str(C).zfill(m))

def caps(n):
    d=str(n); L=len(d); m=L//2
    if L%2 and d[m]!='9': return None
    while m and d[m-1]==d[L-m]=='9':m-=1
    s=L-2*m
    if not s or not m:return None
    return (m,int(d[:m]),int(d[-m:]),s)

def master(m,A,C):
    p=10**m
    H=A+padrev(C,m)+1
    V=2*p-C-padrev(A,m)
    assert 2<=V<=2*p
    g=int(H>=p); b=int(V>p)
    tail=(2*p if b else p)-V
    if g:
        new=(m+1,H,(8 if b else 9)*p+tail)
    elif b:
        new=(m+1,10*H+9,8*p+tail)
    else:
        new=(m,H,tail)
    loss=2*max(g,b)-g
    M,X,Y=new
    assert 10**(M-1)<=X<10**M and 0<=Y<10**M
    assert not (X%10==9 and Y//10**(M-1)==9)
    assert 10**M-Y==V>p-C
    return new,loss,g,b,H,tail

def check(m,A,C,s):
    n=word(m,A,C,s); nxt=n+rev(n)
    new,loss,g,b,H,tail=master(m,A,C)
    M,X,Y=new
    assert len(str(nxt))==2*m+s+g
    if s>loss:
        assert nxt==word(M,X,Y,s-loss)
        assert caps(nxt)==(*new,s-loss)
    elif s==loss:
        assert nxt==X*10**M+Y
        assert caps(nxt) is None
    else:
        assert (s,loss,g,b)==(1,2,0,1)
        assert nxt==(10*H+8)*10**m+tail
        assert caps(nxt) is None
    assert (n==rev(n))==(A==padrev(C,m))
    return new,loss,nxt

def main():
    rng=random.Random(196)
    counts={};N=0
    for m in range(1,10):
        p=10**m
        for _ in range(1200):
            A=rng.randrange(p//10,p); C=rng.randrange(p)
            if A%10==9 and C//(p//10)==9:continue
            for s in (1,2,3,4,17):
                _,loss,g,b,*_=master(m,A,C)
                check(m,A,C,s);N+=1
                key=(g,b,'survive' if s>loss else 'exact' if s==loss else 'overshoot')
                counts[key]=counts.get(key,0)+1
    ranks=[18+12*k for k in range(32)]
    initial={2*r:905*10**(2*r+3)-492 for r in ranks}
    active=dict(initial); m,A,C=3,904,508; t=0; consumed=0; contacts=[];checks=0
    while active:
        new,loss,g,b,*_=master(m,A,C)
        for s,n in list(active.items()):
            assert n==word(m,A,C,s-consumed)
            assert n!=rev(n) # finite control only, not inferred for all time
            _,_,nxt=check(m,A,C,s-consumed);checks+=1
            if consumed+loss>=s:
                assert t+1<=5*s
                contacts.append((s,t+1,consumed+loss-s,len(str(nxt))))
                del active[s]
            else:active[s]=nxt
        m,A,C=new; consumed+=loss;t+=1
    print('random integer controls',N,sorted(counts.items()))
    print('shared-stream checks',checks,'contacts',len(contacts),'last master clock',t)
    print('contact tuples (initial stock,time,overshoot,width)',contacts)
if __name__=='__main__':main()
