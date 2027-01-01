# Signed centered mantissa: exact no-go certificates (2027-01-01)

Status: analytic proofs and independently replayed finite witnesses, not Lean-accepted. No existence proof. The local environment has no Lean/Lake; do not import this as a verified theorem.

## Arbitrary split

Let B=10^ell, M=10^r, r=digits(x)<=ell, n=(x+1)B-1-v, v=aM+b, 0<=v<B, 0<=b<M. Write rho_j for reversal padded to j digits. Since rho_ell(v)=(B/M)rho_r(b)+rho_(ell-r)(a), actual reverse-add gives
U=x+M-rho_r(b), V=v+M(1+rho_(ell-r)(a))-rho_r(x),
R(n)=(U+1)B-1-V.
Normalize q=floor(V/B) in {0,1}, X=U-q, W=V-qB. Then X+W=2-2q mod9. If X=10Y+d, the exact moved split at 10B has W'=W+(9-d)B, hence Y+W'=2-2q-2d mod9. Signed gauge (x,v)->(x+k,v+kB) preserves n and changes the sum residue by 2k; unnormalized residues are not safety invariants.

## Finite centered-profile obstruction

At true width N>=2, r=floor(N/2), M=10^r. Write n=x*M+y (even) or n=x*10M+c*M+y (odd), b=M-1-y, a=-1 for even or 9-c for odd. Profile P=(a,x%9,b%9,sgn(b-rho_r(x)),sgn(rho_r(b)-x)). The signs vanish together, in which case the residues agree, by padded reversal involution. Hence the possible profile domain has 11*(4*81+9)=3663 members.

This records next normalized borrow and next growth: for even q=1 iff first sign>=0; for odd e=-1 iff first sign<0 and otherwise 0, q=floor((2a+1+e)/10). Growth iff x-rho_r(b)>=q, hence determined by second sign and q. Under width-preserving reflection the residue pair becomes (-b,-x) mod9 and both signs are preserved, so a deterministic orientation relabeling adds no information.

Every profile admits a terminating 4- or 5-digit seed, with maximum first-hit time in the constructed witness table 25. Therefore no nonempty globally forward-closed palindrome-free class defined solely by this profile exists: each profile in such a class includes its terminating representative; closure forces the palindrome into the class. This does not exclude classes with additional information or closure restricted to a previously certified reachable subset.

Reproducible exact Python3 certificate (generator uses original integer reversal; independent replay uses digit-column addition):
```python
import itertools
from collections import Counter
def rev(n): return int(str(n)[::-1])
def sig(z): return (z>0)-(z<0)
R=[int(str(i).zfill(2)[::-1]) for i in range(100)]
W={}
for a in range(-1,10):
    M=100 if a<0 else 1000
    for x in range(10,100):
        for b in range(100):
            p=(a,x%9,b%9,sig(b-R[x]),sig(R[b]-x))
            n=(x+1)*M-1-b-max(0,a)*100
            u=n
            for k in range(min(41,1+W.get(p,(0,40,0))[1])):
                z=rev(u)
                if u==z:
                    if p not in W or k<W[p][1]: W[p]=(n,k,u)
                    break
                u+=z
E=set(itertools.product(range(-1,10),range(9),range(9),(-1,1),(-1,1)))
E|={(a,i,i,0,0) for a in range(-1,10) for i in range(9)}
assert set(W)==E
def padrev(n,r):
    z=0
    for _ in range(r):
        z=10*z+n%10
        n//=10
    assert n==0
    return z
def profile(n):
    N=len(str(n)); r=N//2; M=10**r
    x=n//(M*(10 if N%2 else 1)); b=M-1-n%M
    a=9-(n//M)%10 if N%2 else -1
    return a,x%9,b%9,sig(b-padrev(x,r)),sig(padrev(b,r)-x)
def add_reverse(s):
    d=[int(c) for c in s]; out=[]; carry=0
    for u,v in zip(reversed(d),d):
        carry,z=divmod(u+v+carry,10)
        out.append(str(z))
    if carry: out.append(str(carry))
    return ''.join(reversed(out))
cols=0
for p,(n,k,end) in W.items():
    assert 1000<=n<=99999 and profile(n)==p
    u=str(n)
    for _ in range(k):
        assert u!=u[::-1]
        cols+=len(u)
        u=add_reverse(u)
    assert u==u[::-1] and int(u)==end
assert len(W)==3663 and cols==40025 and max(k for n,k,end in W.values())==25
print(len(W),cols,Counter(k for n,k,end in W.values()))
```
Local independent replay: PASS 3663 profiles, 40025 actual carry columns, longest witness n=18717 -> first palindrome 1676404554046761 at step25.

## Nonmodular debt-band obstruction

Let D=b-rho_r(x) and h=first+last source digit. The leading digits of b and rho_r(x) differ by 9-h, so |D| >= (|9-h|-1)*10^(r-1)+1 when |9-h|>=1. Thus |D|<=M/2 implies h in [4,14].
Actual head transition with incoming high carry c in {0,1}: h'=2h+c if h+c<10, else h'=1+h%10. Restricted edges inside [4,14]: 4->{8,9},5->{10,11},6->{12,13},7->{14},9->{10},13->{4},14->{5}. Pruning sinks empties the band in 5 rounds (11,7,5,3,1,0 states). Every six consecutive actual states of width>=2 contain |D|>M/2. In particular no bounded absolute debt invariant can survive unbounded width.

## Independent pivot: nine-clock head-only candidate

Permanent leading/trailing inequality forces c=1 on F, and h%10!=1 on G. The head graph has exactly two cycles (8,17) and (1,3,7,15,6,13,4,9,10); leave the first strict-GF lane to its owner. For width>=4 let p=sum of second digits from the two ends and k=carry into penultimate high column. Then c=(p+k)//10, low'=(p+h//10)%10, high'=(p+k)%10 on F and (h+c)%10 on G. These determine exact p'=low'+high'. Even relaxing k freely, the nine-clock cycle cannot repeat. Starting with all p=0..18 at h=1, successive sets at h=3,7,15,6,13,4,9,10,1 are respectively [0..17], [0..15], [0..11], [5..14], [0..9], [3..12], {0,1,2,3,4,5,9}, {9}, {0,1}. The next h=1->3 needs c=1 impossible for p<=1.

```python
H=[1,3,7,15,6,13,4,9,10]
def hn(h,c): return 2*h+c if h+c<10 else 1+h%10
P=set(range(19))
for i,h in enumerate(H):
    Q=set()
    for p in P:
        for k in (0,1):
            c=(p+k)//10
            if hn(h,c)!=H[(i+1)%9]: continue
            Q.add((p+h//10)%10+((p+k)%10 if h+c<10 else (h+c)%10))
    P=Q
assert P=={0,1}
assert all(hn(1,(p+k)//10)!=3 for p in P for k in (0,1))
```

Not a general obstruction to all-time palindrome avoidance: only head-only certification through this nine-clock calendar. No claim of novelty relative to all prior repo work. A positive construction must allow richer state than the coarse mantissa profile and must allow large signed-debt excursions.
