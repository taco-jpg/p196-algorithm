# Exact rank-jump obstruction at the first two-block contact (2027-01-01)

Status: unrestricted paper proof, independently executed integer controls. NOT Lean kernel verified; no decimal Lychrel existence witness. Original reverse10, step, orbit, IsLychrel and DecimalLychrelExistence unchanged. Reviewed current main affine-run-existence-20261231 README (blob 66ad84aefb47ecf4e51fba825def85b58aa57e96), cyclic-residue-mass-renewal-20270101 and width-band-modulus-carry-defect-20270101 checkpoints, original Foundations/LychrelDigitSums.lean and current results 887f0ac9355233e563ddde0f81a00c15364d7313, 99ed99beb4ca177a6300e73da5b877dc1b025467, 0d237a9eba7e0b8f5964f753d7000260e340a21a. The latter studies independent complement caps with a payload; this separate result excludes a direct rank-renewal mechanism for the single-complement two-block phase. No novelty priority against other agents is asserted.

## Theorem

Fix s>=3, B=10^s, Q=B-1, and 1<=D<B. Put n=(D+1)Q and y=step(n).

1. Q divides y. If any larger rank t>s satisfies 10^t-1 | y, then t=2s and y=B^2-1 is a palindrome. Thus no safe upward rank jump is possible on any protected two-block clock, including the actual exit clock.
2. If y exits that phase with y/Q>B and is not a palindrome, define delta=D-reverse10(D)>0. Then D has true width s and y=(B+1+delta)Q. Write k=v_10(delta), the number of trailing zero digits, and let R be padded s-digit reversal. The next original step z is exactly

       z=(11B+delta-10R(delta))Q + 11(B-10^(s-k)).

   Q persists iff k=0. For k>0, gcd(z,Q)=(10^gcd(s,k)-1)*gcd(Q/(10^gcd(s,k)-1),11).
3. In the case k=0, if any larger rank t>s divides z in the sense 10^t-1 | z, necessarily s=3, t=4, delta=495. Conversely this case really gives z=5*(10^3-1)*(10^4-1)/9, which is nonpalindromic. In particular for every rank s>=4, safe upward renewal with uninterrupted inherited modulus is impossible both on the exit clock and on the first clock after contact. A clock that loses Q is NOT covered by assertion 3, nor are later postcontact clocks, multi-block payloads, or gauge substitutions.

## Proof of the first obstruction (all widths and true center)

Let h be the canonical width of D. The actual decimal representation of n is the concatenation of D and the s-digit block Q-D, since n=D B+(Q-D). This is exact, including trailing zeros. Reversing both blocks with their true lengths gives

    reverse10(n)=(10^h-reverse10(D))Q,
    A=y/Q=D+1+10^h-reverse10(D).

All carries and the actual center are accounted for by the whole integer identity. Since reverse10(D)>=1 and D<B, we have A<2B.

If 10^t-1 divides y for t>s, put d=gcd(s,t). The elementary Euclidean identity gcd(10^s-1,10^t-1)=10^d-1 implies

    G=(10^t-1)/(10^d-1) divides A.

G is a geometric sum with leading term 10^(t-d). Because d divides t-s, t-d>=s; equality holds iff t=s+d. If t-d>=s+1, G>2B, impossible. Otherwise G=B+10^(s-d)+...+1, and B<G<2B, so A=G. Since h<s would imply A<2*10^(s-1)<B, necessarily h=s. Comparing A yields

    D-reverse10(D)=10^d+10^(2d)+...+10^(s-d).

For d<s this positive integer is divisible by 10^d and at least 10^(s-d). But two s-digit padded words D and reverse10(D) with equal last d digits necessarily also have equal first d digits: reflection interchanges the two equalities. Hence their difference in absolute value is strictly less than 10^(s-d). Contradiction. For d=s the sum is empty and A=B+1, so y=B^2-1, a genuine palindrome. This proves assertion 1 without assuming any particular initial digits or clock calendar. Also whenever A>B, h=s and delta=A-B-1>=0. The zero case is the palindrome just identified.

## Exact next-contact clock and inherited factor

For positive delta, the actual width of y is 2s+1 and its literal decimal blocks are

    1 | delta-1 | B-1-delta

with both lower blocks padded to s digits. Therefore the ordinary reversal is 10B*(B-1-R(delta))+10R(delta-1)+1. Adding this to y gives the asserted identity: subtracting one from delta changes the first k trailing zero digits to nines and the next nonzero digit by -1, so

    10R(delta-1)-10R(delta) = 10B-11*10^(s-k).

This is valid at k=0 as well (right side -B). Since 0<=k<s, the residue is 11(1-10^(s-k)) modulo Q. For k>0, gcd(Q,10^(s-k)-1)=10^gcd(s,k)-1, and factoring it out gives the stated exact gcd. For s>=3, eleven times this proper-rank factor is less than Q because gcd(s,k)<=floor(s/2). Thus Q persists exactly for k=0. In particular y cannot be a palindrome when k>0, because 2y is divisible by Q. When k=0, delta is divisible by 9, and A=y/Q=B+1+delta is 2 modulo 9, while z/Q=11B+delta-10R(delta) is also 2 modulo 9. So z cannot equal 2y in that case either. This confirms that all positive-delta exit rows y are safe.

## Unrestricted classification when Q persists for one further clock

Assume k=0. Let H=z/Q=11B+delta-10R(delta). Since delta has nonzero units digit j0, 10R(delta)>=B>delta, hence H<11B. If 10^t-1 divides z for t>s, the same G divides H. If t-d>=s+2, this is impossible. If t-d=s+1, then t-s=d+1 is divisible by d, forcing d=1 and t=s+2; in that case G=(10^(s+2)-1)/9>11B, also impossible. Thus t=s+d, d divides s. Write m=s/d and G=sum_(i=0)^m 10^(di).

H=jG for an integer 1<=j<=10. Reducing mod 10 gives j mod 10=delta mod 10=j0, so 1<=j<=9 and j=j0. Because the lower part j*(G-B) is strictly between 0 and B,

    floor((11B-jG)/B)=10-j.

But 11B-jG=10R(delta)-delta; its leading block above B is either j-1 or j, since the leading digit of R(delta) is j. Therefore j-1<=10-j<=j forces j=5.

We now use exact signed decimal carries to exclude all but one rank. Pad delta to width s+1, with digit x_s=0 and x_0=5, and put a_i=x_i-x_(s-i). Then H=11B+sum a_i*10^i. We must output exactly the digits of 5G, namely 5 at multiples of d and 0 elsewhere, with 5 at both ends. For interior positions i=0,...,s-1 the signed carries satisfy

    a_i+c_i=b_i+10c_(i+1), c_0=0, c_i in {-1,0},

where b_i is the required output digit. These carry bounds follow inductively from |a_i|<=9. The units column gives c_1=0; the true top column is 11+a_s+c_s=5, hence c_s=-1.

If d>=2, both positions 1 and s-1 demand zero digits. The first equation forces a_1=0 and c_2=0; its mirror would require -a_1+c_(s-1)=-10, impossible. Thus d=1 and t=s+1. Modulo 9, H=2, so 5(s+1)=2 mod 9, giving s=3 mod 9.

For d=1 all the interior digits b_i are 5. At a pair of distinct mirrored interior positions let l=c_i, h=c_(s+1-i) be the incoming low and outgoing high carry, and l'=c_(i+1), h'=c_(s-i) the new ports. Adding the two physical carry equations using antisymmetry gives

    h'=10+10(l'+h)-l.

The only allowed solution in {-1,0} is l=0, h'=0, l'+h=-1. From (l,h)=(0,-1) the first pair forces (l',h')=(0,0). The next pair forces (-1,0), from which no third pair is possible. For every s>=7 there are at least three distinct interior pairs, an impossibility. Combined with s>=3 and s=3 mod 9 this forces s=3.

At s=3, write delta=100x+10v+5. The sole interior pair gives v-x=5, hence 0<=x<=4 and delta=110x+55. Since delta=D-reverse10(D) is divisible by 9, 2x+1=0 mod 9, giving x=4 and delta=495. Direct substitution yields H=5555. This proves the complete classification, not a scan. All calculations use actual width and both physical ends; the odd/even center is not left as an independent adjustable digit.

## Genuine exceptional finite relay

Exactly fifty width-three D have D-reverse10(D)=495: the hundreds digit exceeds the units digit by five, and the tens digit is arbitrary. Every one yields the same actual exit and second contact. For example:

    500499 -> 1494504 -> 5549445 -> 10998900.

All four rows are nonpalindromes; rank 3 persists for two clocks, rank 4 appears at the second clock, and the third is 1100*(10^4-1). This is a genuine physical rank increase, but not an all-time renewal. Assertions 1 and 3 prohibit reproducing the same immediate retained-factor jump for rank 4 or above. The result deliberately does not exclude rank birth after loss of the old modulus.

## Decisive next obligation

A rank-renewal proof using a single complement stock must cross more than one postcontact clock at ranks >=4 or lose the old rank before constructing a new one. The exact nonzero defect 11(B-10^(s-k)) provides a physical input to that problem. Alternatively retain an actual multi-block payload (not a gauge replacement of the actual state) and prove regeneration at a boundary where the single-complement restriction no longer applies. No complete closure or finite Lychrel seed has been established.

Local Lean 4.19.0 and lake executables unavailable. No Lean proof claimed. Serotine not used, to avoid occupying an agent slot.

## Executed independent Python audit

Output:
```
Exhaustive controls: 110997 contacts, palindromic exits, inherited-factor losses, retained-factor upward jumps: [55485, 1080, 4455, 50]
Larger-width and matched-end controls: 16519 contacts, palindromic exits, inherited-factor losses, retained-factor upward jumps: [8228, 10, 1441, 0]
Exceptional physical rank 3 -> 4 relay: [500499, 1494504, 5549445, 10998900]
```
The control totals are input counts, followed by the four indicated subcounts. Tests are independent checks of the unrestricted proof, not the proof itself.

```python
from random import Random
from math import gcd

def rev(n): return int(str(n)[::-1])
def ranks(n,s): return [t for t in range(s+1,len(str(n))+1) if n%(10**t-1)==0]
def check(s,D):
    B=10**s; Q=B-1; n=(D+1)*Q; h=len(str(D)); R=rev(D)
    y=n+rev(n); A=D+1+10**h-R
    assert y==A*Q
    rr=ranks(y,s)
    if rr: assert rr==[2*s] and y==B*B-1
    if A<=B: return 0,0,0,0
    assert h==s and A==B+1+D-R
    delta=D-R
    if delta==0:
        assert y==rev(y); return 1,1,0,0
    assert delta>0 and y!=rev(y)
    z=y+rev(y); k=len(str(delta))-len(str(delta).rstrip('0'))
    Rdelta=int(str(delta).zfill(s)[::-1])
    expected=(11*B+delta-10*Rdelta)*Q
    if k: expected+=11*(B-10**(s-k))
    assert z==expected
    assert (z%Q==0)==(k==0)
    d=10**gcd(s,k)-1 if k else Q
    assert gcd(z,Q)==d*gcd(Q//d,11)
    rr=ranks(z,s)
    if k==0:
        assert rr==([4] if s==3 and delta==495 else [])
        if rr: assert z==5555*Q and z!=rev(z)
    return 1,0,int(k>0),int(k==0 and bool(rr))

def audit():
    rng=Random(196); total=0; counts=[0]*4
    for s in range(3,6):
        for D in range(1,10**s):
            row=check(s,D); total+=1
            counts=[a+b for a,b in zip(counts,row)]
    print('Exhaustive controls:',total,'contacts, palindromic exits, inherited-factor losses, retained-factor upward jumps:',counts)
    total=0; counts=[0]*4
    for s in range(6,81):
        for _ in range(200):
            D=rng.randrange(1,10**s)
            row=check(s,D);total+=1;counts=[a+b for a,b in zip(counts,row)]
        for k in range(1,s//2):
            pre=str(rng.randrange(10**(k-1),10**k)); middle=str(rng.randrange(10**(s-2*k))).zfill(s-2*k)
            D=int(pre+middle+pre[::-1]);row=check(s,D);total+=1;counts=[a+b for a,b in zip(counts,row)]
    print('Larger-width and matched-end controls:',total,'contacts, palindromic exits, inherited-factor losses, retained-factor upward jumps:',counts)
    n=501*999; out=[n]
    for _ in range(3): n+=rev(n);out.append(n)
    assert out==[500499,1494504,5549445,10998900] and all(n!=rev(n) for n in out)
    print('Exceptional physical rank 3 -> 4 relay:',out)
if __name__=='__main__':audit()
```
