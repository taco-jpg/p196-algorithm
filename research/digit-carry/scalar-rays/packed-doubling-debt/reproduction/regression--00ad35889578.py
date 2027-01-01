"""Diagnostic only; the all-width argument is in the accompanying proof note."""
from collections import Counter

def step(n):
    return n + int(str(n)[::-1])

def state(n):
    digits = [int(x) for x in str(n)[::-1]]
    L = len(digits)
    m, e = divmod(L, 2)
    q = [digits[i] + digits[L-1-i] for i in range(L)]
    r = []
    carry = 0
    for x in q:
        carry = (x + carry) // 10
        r.append(carry)
    B = sum(q[i]*10**i for i in range(m)) + (digits[m]*10**m if e else 0)
    R = sum(r[i]*10**i for i in range(L))
    return L, B, R, q, r, digits

def palindrome(n):
    return str(n) == str(n)[::-1]

def verify(n):
    L,B,R,q,r,d=state(n)
    m,e=divmod(L,2); Q=10**m; g=r[-1]
    y=step(n); L1,B1,*_=state(y)
    assert L1==L+g
    A=R%Q
    assert palindrome(y)==(R==0 or B==11*A)
    if m:
        H=sum(r[L-1-i]*10**i for i in range(m)); a=r[m-1]
        z=r[m] if e else 0; c=d[m] if e else 0
        if not g:
            predicted=2*B-99*(H//10)- (99*z if e else 9*a)*10**(m-1)
        else:
            predicted=11*B-99*H-9*e*(c+z)*Q
        assert B1==predicted
        debt=sum((q[i]-11*r[L-1-i])*10**i for i in range(m))
        if g:
            assert B1-2*B==9*(debt-e*z*Q)
            assert (B1==2*B)==(z==0 and all(q[i] in (0,11) for i in range(m)))
    else:
        assert B1==2*B-9*g
    if palindrome(y):
        assert B1==2*B
    if B1==2*B:
        k=next((j for j,x in enumerate((y,step(y),step(step(y))),1) if palindrome(x)), None)
        assert k is not None, n
        if not g or not e or d[m]==0:
            assert k==1
        elif d[m]+r[m-1]<=4:
            assert k==2
        else:
            assert k==3
        return k
    return 0

if __name__=='__main__':
    counts=Counter(verify(n) for n in range(1,100001))
    print('Exact arithmetic regression on positive integers 1..100000:',dict(sorted(counts.items())))
    print('The finite regression is not an all-time proof.')
    for n in (196, 605, 219, 249, 10755470, 9749270977546801719568):
        L,B,R,*_=state(n); L1,B1,*_=state(step(n))
        print(n, (L,B,R), 'delta=',B1-2*B, 'next=',step(n))
