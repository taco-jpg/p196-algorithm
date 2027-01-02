from itertools import product
from collections import Counter

def folded(n):
    a = [int(c) for c in str(n)[::-1]]
    return tuple(x+y for x,y in zip(a,a[::-1]))

def cap_ok(q,r):
    L=len(q); s=L-r
    return 1<=s<=r and all(x==18 for x in q[s:r]) and all(q[i]+q[s-1-i]==18 for i in range(s))

def high_ranks(q):
    return [r for r in range(len(q)//2+1,len(q)) if cap_ok(q,r)]

def value(a):
    return sum(x*10**i for i,x in enumerate(a))

def caps(s):
    for a in product(range(19),repeat=s//2):
        cap=a+((9,) if s%2 else ())+tuple(18-x for x in a[::-1])
        if cap[0]:yield cap

def T(n):return n+int(str(n)[::-1])

def check_caps(max_rank=8):
    counts=Counter()
    for r in range(1,max_rank+1):
        for s in range(1,r+1):
            for cap in caps(s):
                q=cap+(18,)*(r-s)+cap[::-1]
                if s==r and all(x==9 for x in cap):continue
                L=len(q)
                nxt=folded(value(q))
                G=len(nxt)==L+1
                key=('precontact_' if s<r else 'contact_')+('G' if G else 'F')
                counts[key]+=1
                if s<r or not G:
                    assert cap_ok(nxt,r),(r,s,q,nxt)
                else:
                    assert not high_ranks(nxt),(r,s,q,nxt)
                if s<r:assert high_ranks(q)==[r],(r,s,q)
    return dict(counts)

def check_debts(max_L=7):
    counts=Counter()
    for L in range(3,max_L+1):
        anti={value(a+((0,) if L%2 else ())+tuple(-x for x in a[::-1])) for a in product(range(-9,10),repeat=L//2)}
        for a in product((-1,0,1),repeat=L-2):
            b=a[::-1]
            def at(t,i):return t[i] if 0<=i<len(t) else 0
            e=tuple(at(b,i-2)-at(a,i)+10*(at(a,i-1)-at(b,i-1)) for i in range(L))
            assert e==tuple(-x for x in e[::-1])
            D=99*value(a)
            assert D==value(e)
            valid=max(map(abs,e))<=9
            assert valid==(D in anti),(L,a,e)
            counts['cases']+=1
            counts['valid']+=valid
            counts['nonreciprocal_valid']+=valid and a!=b
    return dict(counts)

def check_two_clock(max_r=101):
    for r in range(3,max_r+1):
        Q=10**r
        v=(Q-1)*(5*10**(r-1)+1)
        y=T(v); z=T(y)
        assert folded(v)==(14,)+(9,)*(r-2)+(4,4)+(9,)*(r-2)+(14,)
        assert folded(z)==(10,)+(9,)*(r-2)+(8,18,8)+(9,)*(r-2)+(10,)
        w=z if r==3 else z+5*(10**(r+2)-10**(r-2))
        assert w%(10**(r+1)-1)==0 and T(w)==T(z)
        assert z%(10**(r+1)-1)==5*(10**(r-2)-10)
        assert all(str(x)!=str(x)[::-1] for x in (v,y,z,T(z)))
        assert folded(T(z))==(1,0)+(9,)*(r-3)+(18,17,17,18)+(9,)*(r-3)+(0,1)
    return max_r-2

def check_GF(max_r=8):
    c=Counter()
    for r in range(1,max_r+1):
        for cap in caps(r):
            n=value(cap+cap[::-1])
            if len(str(n))!=2*r+1:continue
            z=T(n);q=folded(z)
            if len(q)!=2*r+1:continue
            c['GF']+=1
            rs=high_ranks(q)
            if rs:
                c['gains']+=1
                assert rs==[r+1]
                assert q==(10,)+(9,)*(r-2)+(8,18,8)+(9,)*(r-2)+(10,), (r,cap,q)
    return dict(c)

if __name__=='__main__':
    print('CAPS',check_caps())
    print('DEBTS',check_debts())
    print('TWO_CLOCK',check_two_clock())
    print('GF',check_GF())
