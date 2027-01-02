# Exact large-rank obstruction at the dual-scale endpoint

Companion to proof_and_checker.py, commit f392f6fe6caf79159a21bbe3f029b8719759105b.
Status: parametric paper proof, locally checked with literal Python arithmetic;
not a Lean certificate or Lychrel existence proof.

Take the special tape from Theorem 2: even d>=4, 1<=s<d/2,
t=d-1-s, m>=d+t+1, L=10^d, Q=10^m, J=10^s+10^t.
Write delta=t-s (positive odd), a=m-t-2>=d-1.
Its actual second physical iterate is Z. Because
J-1=10^t+(10^s-1),
R_d(J-1)=L-10^(d-s)+10^s. Therefore

    Z=11[(L-9)Q^2+(9*10^t-10^s)Q-9*10^(d-1)].

Exact true decimal normalization:
the three padded base-Q blocks are
(11L-99) | (99*10^t-11*10^s-1) | (Q-99*10^(d-1)).
The first is 10 9^(d-2) 01, the third is
9^(m-d-1) 01 0^(d-1). The middle block is
0^(m-t-2) H 9^s, with H=978 if delta=1 and
H=98 9^(delta-2) 88 otherwise. Joining the adjacent 9 stocks yields

    Z = 10 9^(d-2) 01 0^a H 9^a 01 0^(d-1).

This is literal normalization, not a formal signed digit word. The true
width W=2m+d+2 is even. Folding from outside toward its true center
gives the following complete half-fold q of W/2 pairs:

    q = 1,0,9^(d-3),10,0,10,9^(a-1),8,V,
    V = [16] if delta=1,
        [17,17,18^((delta-3)/2)] if delta>=3.

The last pair(s) come from folding H after removing its final digit 8,
paired with the last 0 from the preceding zero stock.

## Theorem: no same-folded plus/minus alias of Z at any rank r>=W/2

Ranks r>=W are trivially too large for a positive W-digit multiple,
except possibly 10^W-1, which has all pair sums 18 and is excluded.
For W/2<=r<W put P=10^r and k=W-r. Then k<=W/2.

Plus: a W-digit multiple (P+1)K has K<P, precisely k digits;
its literal digits are K | 0^(r-k) | K. Its half-fold must have
palindromic prefix of length k and all remaining entries zero.
Our q ends in 16, 17 or 18, excluding r>W/2. For r=W/2 it
begins 1 and ends >=16, so is not palindromic either.

Minus: a W-digit multiple (P-1)K, excluding the all-9 number
P^2-1 when W=2r, has K<=P and A=K-1 of precisely k digits.
Its digits are A | 9^(r-k) | complement(A), where complement
is digitwise 9-minus. Hence q_i+q_(k-1-i)=18 for 0<=i<k,
and the suffix after k must be all 18.
At r=W/2, the last two entries would have to be 17 and 18
(in reverse order of the initial 1,0). The explicit suffix V
does not have that pair in the required order. At r>W/2,
the first k entries must end in 17 (from q_0=1); hence k
must be immediately before the terminal run of 18. When such a
run exists, the two entries immediately preceding it are 17,17,
contradicting the required penultimate 18 from q_1=0. Otherwise
the nonempty all-18 suffix cannot exist. k=1 also fails because
q_0+q_0=2 rather than 18. This excludes every such rank and
every digit split, not just literal factor divisibility.

This establishes an exact blocked upward role at the endpoint for
this special family. It does not exclude smaller overlapping ranks,
nonuniform tapes outside the dual-scale subfamily, or delayed returns
through different source families.

## Reproduction

Run the following from this checkpoint directory. Local result:
480 exact folded large-rank obstructions verified.

```python
from proof_and_checker import parameters, special, fold
cases=0
for d in range(4,34,2):
    for s in range(1,d//2):
        t=d-1-s; delta=t-s
        for m in (d+t+1,d+t+2,3*d,4*d+1):
            a=m-t-2
            _,_,y,z=parameters(d,m,special(d,s))
            L=10**d; Q=10**m
            H='978' if delta==1 else '98'+'9'*(delta-2)+'88'
            assert z==11*((L-9)*Q*Q+(9*10**t-10**s)*Q-9*10**(d-1))
            assert str(z)=='10'+'9'*(d-2)+'01'+'0'*a+H+'9'*a+'01'+'0'*(d-1)
            q=fold(z); half=q[:len(q)//2]
            expect=(1,0)+(9,)*(d-3)+(10,0,10)+(9,)*(a-1)+(8,)+((16,) if delta==1 else (17,17)+(18,)*((delta-3)//2))
            assert half==expect
            for k in range(1,len(half)+1):
                assert not (all(x==0 for x in half[k:]) and half[:k]==half[:k][::-1])
                assert not (all(x==18 for x in half[k:]) and all(x+y==18 for x,y in zip(half[:k],half[:k][::-1])))
            cases+=1
print(cases,'exact folded large-rank obstructions verified')
```
