"""Exact P53 synchronized diagonal stock loops; no infinite-survival claim.
P53NeutralSplitRelay blob 8dcf9fb5be2cb8424b939463e9b9b7a8af4762d5.
Python 3 standard library only.
"""
A=(1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2)
B=tuple(18-x for x in A[::-1])
C=(17,13,8,6,5,8,15,11,4,7,14,16,15,9,3,11,9,3,7,4,5,5,4,13,13,6,12,3,12,11,7,6,10,14,14,9,2,10,16,8,3,5,6,6,7,6,1,14,13,14,11,7,1)
C24=(17,13,8,6,5,8,15,11,4,7,14,16,15,9,3,11,9,3,7,4,5,5,4,13,13,6,12,3,12,11,7,6,10,14,14,9,2,10,16,8,3,5,6,6,10,6,18,17,16,9,4,4,3,1,0,0,8,7,13,11,9,1)
assert (len(A),len(B),len(C),sum(C),len(C24),sum(C24))==(52,52,53,459,62,522)

def initial(n):
    return A+(9,)*(n+8)+B+(18,)*(n+4)+C+(0,)*(n+5)+A+(9,)*(n+5)+B+(18,)*(n+7),18

def step(q,c):
    raw=q+(() if c is None else (c,))+q[::-1]
    d=[]; carry=0; cs=[0]
    for v in raw:
        carry,a=divmod(v+carry,10); d.append(a); cs.append(carry)
    g=carry
    if g:d.append(g)
    m=len(d)//2
    return tuple(d[i]+d[-1-i] for i in range(m)),(2*d[m] if len(d)%2 else None),g,d,cs

def maxrun(w,start,x):
    j=start
    while j<len(w) and w[j]==x:j+=1
    return j-start

def find_shape(q,n,k):
    N=n+8+6*k; M=n+5+6*k; K=n+7-3*k
    prefix=A+(9,)*N+B; suffix=A+(9,)*M+B+(18,)*K
    assert q[:len(prefix)]==prefix and q[-len(suffix):]==suffix
    middle=q[len(prefix):len(q)-len(suffix)]
    H=maxrun(middle,0,18); Z=maxrun(middle[::-1],0,0)
    assert H>=2 and Z>=2
    return H,Z,middle[H:len(middle)-Z]

def realize(q,c):
    lo=[max(x-9,0) for x in q]; hi=[min(x,9) for x in q]
    s=''.join(map(str,hi+([] if c is None else [c//2])+lo[::-1]))
    assert s[0]!='0' and s!=s[::-1]
    return int(s)

def check(k,n):
    q,c=initial(n); number=realize(q,c)
    lengths=(n+8,n+4,n+5,n+5,n+7)
    gaps=(len(A),len(B),len(C),len(A),len(B))
    cuts=[]; j=0
    for gap,r in zip(gaps,lengths):
        j+=gap; cuts.append(j+r//2); j+=r
    types=(9,18,0,9,18)
    assert len(str(number))==581+10*n and number%9==0
    for t in range(24*k):
        old=q; oldc=c
        q,c,g,d,cs=step(q,c)
        width=2*len(old)+(oldc is not None)
        for i,x in zip(cuts,types):
            assert old[i]==q[i]==x
            assert cs[i]==cs[i+1] and cs[width-i]==cs[width-i-1]
            if g:assert d[width-i]==d[width-i-1]
        assert g==int(t%4==3) and d!=d[::-1]
        number+=int(str(number)[::-1])
        assert str(number)==''.join(map(str,d[::-1]))
        if (t+1)%24==0:
            j=(t+1)//24; H,Z,wall=find_shape(q,n,j)
            L=n+4-6*j-H; R=n+5-6*j-Z
            assert 0<=L<=18*j and 0<=R<=18*j
            assert len(wall)==53+6*j+L+R
            assert sum(wall)%9==0 and c==18
            if j==1:assert wall==C24 and (H,Z)==(n-2,n-4)
    return H,Z,len(wall),L,R,len(str(number))

if __name__=='__main__':
    import sys
    if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
    for k in (1,2,4,8):
        n=48*k+10
        a=check(k,n); b=check(k,n+9)
        assert b[:2]==(a[0]+9,a[1]+9) and b[2:5]==a[2:5] and b[5]==a[5]+90
        print(f'k={k} n={n} H={a[0]} Z={a[1]} Cwidth={a[2]} L={a[3]} R={a[4]} decimal_width={a[5]}')
    print('PASS: exact full-state stock loops + original integer arithmetic, all clocks; no claim of all-time survival')
