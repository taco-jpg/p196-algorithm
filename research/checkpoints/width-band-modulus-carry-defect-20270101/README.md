# Exact width-band modulus carry defect and loss of the near-doubling factor (2027-01-01)

Status: unrestricted paper argument plus executed Python integer controls. Not Lean-kernel checked; no all-time witness. Original definitions unchanged. Reviewed main affine-run-existence-20261231 README (blob 66ad84aefb47ecf4e51fba825def85b58aa57e96), uniform-nine-near-doubling-20270101 README (blob f50aff4a606846698c0fef92ceaff727d9377f52), Foundations/LychrelDigitSums.lean, and current commit results including 3f31d8b40b5e87a8f267b4558bf023e9dd862b57 and 073a0ccffaffbf4a2a906a98c667889219f9e381. No novelty claim against other agents. Pivot from trying to preserve the new near-doubling modulus to an exact defect transfer law, not another bounded scout.

## Theorem (complete width 2r+1, r >= 3)

Put B=10^r and Q=B-1. For any true width 2r+1 positive integer n divisible by Q, write n=a B^2+b B+c with 1<=a<=9 and 0<=b,c<B. Exactly one of the following disjoint regimes holds:
* I: b+c=Q-a.
* II: b+c=2Q-a.

Let R denote padded r-digit reversal. The actual reversal, even when c has trailing zeros, is 10 B R(c)+10 R(b)+a. In II, step(n) remains divisible by Q. In I, add a to b in its r-digit representation. Let k be the number of consecutive carry columns starting at units, i.e. k=0 when b mod 10+a<=9, otherwise k>=1 and digits at indices 1,...,k-1 are all 9 while digit k is <=8. There is no overflow because b+a<=Q, so k<r. Then:

    step(n) = 11(1-10^(r-k)) (mod Q).

In particular the rank-r factor persists exactly when k=0 (or in II). If k>0, set d=10^gcd(r,k)-1. The exact surviving common divisor is

    gcd(step(n),Q) = d * gcd(Q/d,11).

For k coprime to r the entire large factor collapses to gcd(step(n),Q)=9 for odd r and 99 for even r. This is a bound on the inherited factor, not on every other possible modulus of the successor.

Proof: n mod Q equals a+b+c. Its positive sum is strictly less than 3Q for r>=3, forcing the two regimes. In II write b=Q-u,c=Q-v, with u+v=a and u,v nonnegative single digits. Reversing their padded representations gives R(b)+R(c)=2Q-a*10^(r-1). Therefore a+10(R(b)+R(c))=0 mod Q. In I use c=Q-(b+a) and digitwise nine complement to obtain R(c)=Q-R(b+a). If k=0, the reversal difference D=R(b+a)-R(b)=a*10^(r-1). Otherwise the units digit changes by a-10, each intervening nine changes by -9 and the final recipient digit increases by 1. Thus

    D=(a-10)*10^(r-1)-9*sum_{i=1}^{k-1}10^(r-1-i)+10^(r-1-k)
     =(a-11)*10^(r-1)+11*10^(r-1-k).

The reversal residue a-10D gives the formula (also correct at k=0). Original step adds n, already zero modulo Q. For 1<=k<r, d=gcd(10^r-1,10^(r-k)-1)=10^gcd(r,k)-1 by the Euclidean algorithm on exponents; factoring d leaves coprime quotients, giving the stated gcd. Since gcd(r,k) is a proper divisor of r, d<=10^floor(r/2)-1 and 11*d<Q for r>=3. Hence no positive carry length preserves Q. For gcd(r,k)=1, d=9 and 11 divides Q/9 exactly when r is even. All calculations use actual canonical width and padded reversal only within fixed blocks; the reversal integer itself drops zeros normally.

## Application: exact failure of factor persistence at first growth

For any m>=3, let P=10^m, B=10P, Q=B-1. The previous near-doubling family lands at N_0=11P Q. The next five original clocks are:

    N_0 = 11P Q
    N_1 = (11P+99)Q
    N_2 = (22P+88)Q
    N_3 = (44P+66)Q
    N_4 = (88P+22)Q
    N_5 = (176P-57)Q + 9P+9.

All N_0,...,N_4 have width 2m+3; N_5 has width 2m+4. They are nonpalindromes. The first four clocks preserve Q; the first growth clock loses Q, retaining exactly gcd(N_5,Q)=99 when m odd and 9 when m even. In the prior even-r near-doubling construction m=2r-3 is odd, so the inherited large factor always collapses to 99.

Proof table: using the true width 2(m+1)+1, write N_t=a B^2+b B+c. The following table includes the exact padded block reversals (decimal coefficients denote terminating rational numbers multiplied by P, hence integers).

| t | a | b | c | R(b) | R(c) |
|---|---:|---|---|---|---|
|0|1|P-2|9P|9P-10|9|
|1|1|P+97|9P-99|7.9P+1|1.1P-2|
|2|2|2P+85|8P-88|5.8P+2|2.2P-3|
|3|4|4P+61|6P-66|1.6P+4|4.4P-5|
|4|8|8P+13|2P-22|3.1P+8|8.8P-9|

The reversals follow by expanding the decimal blocks with zero or nine fills; plugging into 10 B R(c)+10 R(b)+a gives the displayed successors by addition. For t=0 the last digit is zero; for t=1,2,3,4 the first two digits are 11,22,44,88, whereas reversed terminal pairs are 10,21,43,87. N_5 has leading digit 1 and units 6. Thus the whole segment is safe, not merely a folded local calculation. At N_4, a=8 and b ends in 13. Adding 8 produces precisely k=1 carry, giving the gcd collapse from the general theorem. This rules out transporting the near-doubling factor uninterrupted through its first growth; it does not rule out subsequent fresh modulus birth or the underlying orbit being Lychrel.

## Next obligation

A successful rank-based recurrence now must handle genuine rank destruction: it must create a fresh large modulus after the carry defect or use a distinct arithmetic resource invariant across width growth. The coalescent selector alone cannot do this. A possible constructive direction is a multi-block extension of the exact reversal-defect identity, with cyclic complement and compensating carry chains whose total defect vanishes, including when a new block boundary is crossed. No all-time closure is established here. The local Lean and lake executables were absent; no Serotine session requested.

## Executed Python audit

Output:
```
Exhaustive width-7/9 divisible inputs: 99018
Targeted carry-length and second-regime controls: 5904
199 uniform-nine jump continuations; 995 exact transitions
```

The proof is unrestricted; these checks are independent integer arithmetic controls, not a Lean result.

```python
from math import gcd
from random import Random

def rev(n): return int(str(n)[::-1])
def step(n): return n+rev(n)
def check(r,a,b,c,j):
    B=10**r; Q=B-1; n=a*B*B+b*B+c
    assert n%Q==0 and len(str(n))==2*r+1
    k=0
    if j==1:
        assert b+c==Q-a
        z=b%10+a
        if z>=10:
            k=1; v=b//10
            while v%10==9: k+=1; v//=10
            assert 1<=k<r
    else: assert b+c==2*Q-a
    residue=11*(1-10**(r-k))%Q if k else 0
    y=step(n)
    assert y%Q==residue
    d=10**gcd(r,k)-1 if k else Q
    assert gcd(y,Q)==d*gcd(Q//d,11)
    assert (y%Q==0)==(k==0)
    return 1

count=0
for r in (3,4):
    B=10**r; Q=B-1
    for a in range(1,10):
        for b in range(B-a): count+=check(r,a,b,Q-a-b,1)
        for u in range(a+1): count+=check(r,a,Q-u,Q-(a-u),2)
print('Exhaustive width-7/9 divisible inputs:',count)
rng=Random(196)
count=0
for r in range(5,101):
    B=10**r; Q=B-1
    for k in range(1,r):
        a=rng.randint(1,9)
        b=rng.randrange(10**(r-k-1))*10**(k+1)+rng.randrange(9)*10**k+(10**k-10)+rng.randint(10-a,9)
        count+=check(r,a,b,Q-a-b,1)
    for _ in range(10):
        a=rng.randint(1,9); u=rng.randrange(a+1)
        count+=check(r,a,Q-u,Q-(a-u),2)
print('Targeted carry-length and second-regime controls:',count)
for m in range(3,202):
    P=10**m;Q=10*P-1
    quot=[11*P,11*P+99,22*P+88,44*P+66,88*P+22]
    n=quot[0]*Q
    for q in quot:
        assert n==q*Q and n!=rev(n) and len(str(n))==2*m+3
        n=step(n)
    assert n==(176*P-57)*Q+9*P+9 and len(str(n))==2*m+4
    assert gcd(n,Q)==(99 if m%2 else 9) and n!=rev(n)
print('199 uniform-nine jump continuations; 995 exact transitions')
```
