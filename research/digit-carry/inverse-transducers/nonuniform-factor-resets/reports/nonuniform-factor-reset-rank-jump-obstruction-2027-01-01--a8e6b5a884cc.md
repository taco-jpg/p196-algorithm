# Nonuniform factor-reset ladder: signed cyclic gap and inverse-period obstruction
2027-01-01. Analytical proof; not Lean checked. Independent lane, no branch or PR. No existence claim.

## Setup and exact reset
Let Q=10^m, H=KQ+V, 0<=K<=V<Q, digitwise V-K borrow-free, H>0, N=(Q-1)(H+1). The K=0 case is valid as well with the true width of V. For K>0, N=K|V-K|comp_m(V) and direct reversal gives rev(N)=(Q-1)(10^d-rev(H)), d=digits(H). Thus F(N)=(Q-1)U, U=T(H)+1=10^d+H-rev(H)+1. In particular d<=2m, H<U<2*10^d, U=2 mod 9. Canonical validity at the next state is separate; a valid canonical palindrome would require H+rev(H)=10^d-1 and H+1=1 mod 9 (all mirrored digit sums 9).
For j>m, let g=gcd(m,j), a=m/g, b=j/g, B=10^g, R_c=1+B+...+B^(c-1). Then gcd(R_a,R_b)=1, and a reset is equivalent to U=t R_b, with exact new quotient H_new+1=t R_a. Necessarily bt=2 mod 9, so 3 does not divide b, t is a unit mod 9, and v3(j)<=v3(m).

## Signed cyclic gap bound
If U=sum_{i=1}^r a_i 10^{w_i}, |a_i|<10^p, reduce anchor exponents modulo j. Let Delta be the largest cyclic gap between distinct residues. Rotate all anchors (multiplication by a power of 10 modulo 10^j-1) so exponents lie in [0,j-Delta]. The resulting signed integer Z is congruent to U modulo 9, hence nonzero, and R_b divides U iff it divides Z. Since |Z|<=r(10^p-1)10^(j-Delta), the inequality r(10^p-1)<=10^(Delta-g) excludes the reset (R_b>10^(j-g)). In particular r=2 requires p>=ceil(j/2)-g>=j/4 for a nondoubling reset (b>=4). This handles arbitrary signs, overlap, wrap and borrow, not just aligned positive caps.
For bounded r,p along unbounded j, eventually b<=r, since Delta>=ceil(j/r), and b>r implies Delta-g grows at least j/(r(r+1)). Thus at most 3 anchors cannot support an infinite nondoubling ladder. A stronger rank restriction below excludes at most 7 bounded anchors as well.

## Universal reduced rank jump bound b-a<=2
Use true decimal width d of H and S=U-2=H+(10^d-1-rev(H)). Raw columns w_i=h_i+9-h_(d-1-i) satisfy w_i+w_(d-1-i)=18. Normalize with ordinary binary carries c_i, c_0=0. For an interval I of length kg and its reflected interval J inside positions [0,d-1], suppose both lie in a g-periodic digit core of S with block residue r mod 9. Summing raw columns over I and J gives 18kg, even if I,J overlap. Modulo 9 the normalization telescopes to 2kr+eta=0 mod 9, |eta|<=2, since each interval contributes the carry-out minus carry-in. For unit r mod 9 some k in {1,2,3} violates this: r=2,7 needs k=1; r=1,8 needs k=2; r=4,5 needs k=3. Therefore a mirrored overlap of length 3g is impossible; length 2g suffices for r=1,2,7,8.

Suppose b-a>=3. U=t R_b<2 B^(2a) gives b-1<=2a, hence b>=5. b=5 forces a=2 and t=4 mod9, giving U>=4B^4>2B^4; b=6 is already excluded mod9. Thus b>=7. Write t=(B-1)k+r, 1<=r<=B-2, r=t mod9 a unit.

Case k=0, t>=2: U-2=(t-2)+sum_{i=1}^{b-1}t B^i. If ell=digits(t)<=g and e=digits(U)-d in {0,1}, the periodic core [ell,d-1] has symmetric intersection length d-2ell=(b-1)g-ell-e >=(b-2)g-1>=3g. If t=1, then b=2 mod9, b>=11, and S=(B-1)+sum_{i=2}^{b-1}B^i; symmetric intersection of [2g,d-1] has length d-4g=(b-5)g+1-e>=3g. Both impossible.

Case k>0: U=k(B^b-1)+rR_b<2B^(2a) gives b<=2a and k<3B^s, s=2a-b. Let ell=digits(k), q=ceil(ell/g)<=s+1; also ell>=(q-1)g+1. Choose h=q+1, so k+2<=B^q+1<=r R_h and h<=b. The exact normalized expression is
S=k B^b + r sum_{i=h}^{b-1} B^i + (r R_h-k-2),
with last bracket in [0,B^h). This gives a genuine periodic core [hg,bg-1] without any untracked borrow. Width U=bg+ell, so d=bg+ell-e (e in {0,1}). Since hg>=ell-e, the core's intersection with its true reflection is [hg,d-hg-1] of length L=d-2hg >= (b-q-3)g.
If q<=s, L>=(2(b-a)-3)g>=3g. If q=s+1, L>=(2(b-a)-4)g>=2g, sufficient for r=1 or 2. Otherwise r>=4 (unit mod9), so k+2<=4B^s<=rR_q. Choose h=q instead, yielding L>=(b-q-1)g>=(2(b-a)-2)g>=4g. Contradiction in all cases.

Consequently j-m<=2 gcd(m,j) for every genuine upward reset within this conjugacy, without a bound on anchor count or t. At constant v3 the only reduced-rank differences are a=1 mod3,b=a+1 or a=5 mod6,b=a+2. The rank lattice still admits the formal cycle 4->5->7->8 (net doubling via distinct nonconsecutive jumps), with no direct doubling edge. This is an arithmetic possibility, not an orbit.
Bounded <=7-anchor nondoubling ladder is impossible: eventually b in {4,5,7}; permitted a with b-a<=2 are (a,b)=(3,4),(3,5),(4,5),(5,7),(6,7). Edges involving a divisible by 3 strictly lower v3(m), so occur finitely. Thereafter 4->5 strictly lowers v2(m) and cannot replenish it, hence finitely, and 5->7 strictly lowers v5(m). No infinite ladder. This is a scoped obstruction, not a general nonexistence result.

## Targeted exact integer replay
Random(196), 1600 canonical digitwise H samples for each m=1..11: 17587 actual original-reversal equalities checked; 195 arithmetic upward factor contacts among j=m+1..2m+1, four nondoubling, all reduced gap <=2 (observed <=1 for nondoubling).
For the first g=1 rank cycle 4->5->7->8, every arithmetically possible immediate post-4->5 quotient has H=t*1111-1, t=4 mod9, 1<=t<2*10^8/11111. This is a divisor-derived candidate set, not a generic coefficient grid. Of these, 525 are safe and canonical for m=5. Run actual F via the exact checked conjugacy until first palindrome or failure of canonicality, checking every next state for a 5->7 factor reset with valid new representation. All 525 stop within 9 actual clocks: 507 invalid source, 18 palindrome, zero contacts. This excludes the initial g=1 cycle in this specific architecture only; g>1, variable other rank sequences and repair after noncanonical states remain open.

Replay (Python):
```python
from math import gcd
from random import Random
def rev(n):return int(str(n)[::-1])
def T(h):return 10**len(str(h))+h-rev(h)
def valid(m,h):
    if h<=0:return False
    q=10**m;k,v=divmod(h,q)
    return k<q and all(int(a)>=int(b) for a,b in zip(str(v).zfill(m),str(k).zfill(m)))
def safe(m,h):
    n=(10**m-1)*(h+1);return n!=rev(n)
def step(m,h):
    assert valid(m,h)
    n=(10**m-1)*(h+1);u=T(h)+1
    assert n+rev(n)==(10**m-1)*u
    return u-1
def reset(m,j,h):
    g=gcd(m,j);A=(10**j-1)//(10**g-1);B=(10**m-1)//(10**g-1);u=h+1
    if u%A:return None
    h2=B*(u//A)-1
    assert (10**m-1)*u==(10**j-1)*(h2+1)
    return h2
rng=Random(196);nv=nc=nn=0
for m in range(1,12):
    q=10**m
    for _ in range(1600):
        k=rng.randrange(q)
        v=int(''.join(str(rng.randrange(int(x),10)) for x in str(k).zfill(m)))
        h=k*q+v
        if h<=0:continue
        u=step(m,h)+1;nv+=1
        for j in range(m+1,2*m+2):
            g=gcd(m,j);A=(10**j-1)//(10**g-1)
            if u%A:continue
            nc+=1;assert (j//g)%3 and (j-m)//g<=2
            nn+=j!=2*m
print(nv,nc,nn)
from collections import Counter
c=Counter();mx=0
for t in range(4,(2*10**8-1)//11111+1,9):
    h=t*1111-1
    if not valid(5,h) or not safe(5,h):continue
    for i in range(1,121):
        if not valid(5,h) or not safe(5,h):c['invalid source']+=1;break
        h=step(5,h);mx=max(mx,i)
        if not safe(5,h):c['palindrome']+=1;break
        h2=reset(5,7,h)
        if h2 is not None and valid(7,h2):c['contact']+=1;break
    else:c['cap']+=1
print(c,mx)
```

Next: derive a genuinely closed nonuniform family through other adjacent/two-gap reduced ranks, or a borrow-repair transition allowing the failed canonical corridor to recover. No Lean installation in this session, so neither the paper theorem nor replay is marked kernel-checked. No finite seed with all-time safety established.
