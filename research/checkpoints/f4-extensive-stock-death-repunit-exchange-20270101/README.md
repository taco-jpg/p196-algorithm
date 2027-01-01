# Extensive-stock death at f4 contact; repunit-scale exchange

2026-12-31 Pacific / 2027-01-01 UTC. Independent analytic checkpoint. No Lychrel existence claim. No Lean kernel check. The three supplied commits 82cc4f03c2a0db1a62f4735094ecb58b49d37ed8, aeaa463cc32abe0633a574ce1145ba8392c05b3f, a4aaf10a6d556d2e758629a470b310f8ae7c2528 were unavailable via GitHub (422). Retrieved actual wall arrays and thick-return context from 31f43aec2834d10c804d3f51a7fed6729f747304; newer binary stock debt b04342cfc4d047a4efc7c17b7f7b88e089477c75. Main README says unresolved. Serotine join rejected AGENT_LIMIT. No other agents stopped.

## 1. Exact one-parameter pumping through physical contact

Represent a positive integer by a symmetric LSD-first raw word q, coefficients 0..18, q_0>0. Normalize using c_0=0, d_i=(q_i+c_i) mod 10, c_(i+1)=floor((q_i+c_i)/10), append 1 iff final carry=1. The next raw word is d+reverse(d) coefficientwise. Thus V(q')=V(q)+rev10(V(q)), including trailing zeros and the actual true center.

Let an ordinary half-word run of symbol s occupy [i,k), with k-i>=4 and  i+2<=j<=k-2. Insert e>=0 copies of s at cut j and at its reflected cut L-j. This preserves every carry outside the inserted cells: for s<=8 the carry map is constant 0, for s=9 identity, for s>=10 constant 1. In particular the low and high emitted digits inside the run are stable. The same true growth flag g is produced for all e.

On F the ordinary pair sum is u_i+v_i; on G it is u_i+v_(i-1) for i>0. The two insertions into d and reverse(d) are aligned on F and offset by one on G. Both cut neighborhoods contain stable digits on each side; sliding one insertion across a single identical digit leaves that word unchanged. Thus both can be aligned and the successor is exactly the original successor with e copies of the new stable sum inserted at j and its new reflected cut. In particular the true center and its parity are unchanged between pumped and unpumped computations; actual width differs by exactly 2e. The same reasoning on equality instead of sum preserves the palindrome test. This is a genuine original-integer pumping identity, not a local approximate ray.

Use literal P,W from the cited thick-wall commit:

    P=[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12,9,9]
    W=[6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8]

Source h=P 9^a W 18^b, q=h reverse(h), a>=4, b=0,1,2. Exact finite certificate at a=4, with pumping through every clock, gives:

| b | first conversion tau | G through tau | half-width at tau | 18-run start (0-based) | 18-run length | raw parity |
|---|---:|---:|---:|---:|---:|---:|
|0|123|31|a+119|52|a+29|1|
|1|123|31|a+120|52|a+29|1|
|2|135|34|a+123|52|a+32|0|

There are 381 exact base transitions. The tracked ordinary run is 9 until conversion, never has fewer than 4 cells on the a=4 trace, and all states before conversion are nonpalindromic. At conversion the new stock is 18, not 9. The table applies to every a>=4 by the pump identity; center is the actual finite center. Executed further direct checks at a=4,8,16,32,64,128, and per-base-transition insertion tests e=1,7,31. The mathematical induction, not these extra checks, gives uniformity.

## 2. Quantitative obstruction: no bounded-clock renewal of inherited 9 stock

For a physical ordinary half-run of 18 with length m, the interior emitted digit on both sides is 9 after the first cell in the respective direction. On F, indices [i+1,k-1) remain 18 (lose at most two cells). On G, indices [i+1,k) remain 18 (lose at most one), since the high digit is indexed one earlier. The protected interval stays in the true ordinary half because width never decreases. The same argument works for a 0-run with interior emitted digit 0.

Therefore after F nongrowth and G growth clocks there is a protected 18 interval of length at least max(0,m-2F-G). At any t=F+G, total ordinary half-width is H+floor((G+e)/2), where e is the starting raw parity. Thus the total number N9 of ordinary 9 coefficients obeys

    N9 <= H-m + 2t-G+floor((G+e)/2)
       = H-m + 2t-ceil((G-e)/2).

This also holds when the protected interval has completely disappeared, by the trivial bound N9<=current half-width. At the three f4 contacts H-m is respectively 90,91,91. A subsequent state with a 9-run of length >=a+2 must have t>=max(0,ceil((a-89)/2)). This excludes every uniform bounded-clock contact/renewal macro restoring the original extensive stock, not merely specific tested caps. It also excludes fixed-clock mode exchange back into an extensive 9 parameter when all other stocks are bounded. It does not exclude a variable-time O(a) renewal or replacement by a different stock family.

For several independent stock parameters, a homogeneous stable core transports each parameter to one output run (possibly merging with another). An extensive parameter converted to 0 or 18 cannot be recreated as an extensive 9 parameter in any bounded number of clocks, by the same protected-interval argument. A rank decrease caused by a true contact is different from an apparent scalar cancellation.

## 3. Physical Laurent cancellation test

Let two same-width symmetric raw polynomials Q,R have coefficients 0..18. If Q(10)=R(10), put D=Q-R. For fixed full length L, D(x)=x^(L-1)D(1/x). Therefore D(10)=D(1/10)=0. If D is nonzero it is divisible over the integers by primitive 10x^2-101x+10 (Gauss lemma). Write D=(10x^2-101x+10)E. Choose an index of a largest absolute coefficient of the integer polynomial E. The corresponding middle coefficient of D has absolute value at least (101-10-10)||E||_infinity >=81, contrary to ||D||_infinity<=18. Hence D=0. This is injectivity at fixed actual raw width; different widths can alias and are NOT covered.

For a single long symmetric stock s^m on both sides of a full symmetric central block C of length c, outer block P of length p, the exact raw polynomial satisfies

    (1-x) Q(x)
      = (1-x)P(x) + s*x^p
        + x^(p+m)*[(1-x)C(x) - s*(1-x^c)]
        + x^(p+2m+c)*[(1-x)reverse(P)(x)-s].

The middle coefficient vanishes at x=10 iff C is literally all s, by fixed-width injectivity. Thus this type of true central mode cancellation cannot be faked by carries or signed coefficient aliases. The final coefficient cannot vanish at x=10 for a positive outer block. The constant outer coefficient can vanish only for s=9 and P=[10,9,...,9] (assuming positive first coefficient and p>0): equation 9P(10)=s*10^p forces s=0,9,18; s=0 incompatible with positive P, s=18 exceeds its maximal value, and s=9 means P normalizes to p zeros with carry 1, forcing first 10 and remaining 9. This distinguishes genuine central cut collapse from the special trailing-zero algebraic cancellation. At varying widths or correlated cut exponents, one must still establish physical realization; this argument is not a general exclusion of binomial factorizations.

## 4. Independent arithmetic pivot: exact repunit-factor exchange at contact

Set R_M=10^M-1. For integer 1<=A<=10^M, let X=A-1, a=ordinary digit length of X, with a=0 if X=0. Let rev_a mean reversal with padding to a digits, interpreted numerically. The original integer n=A R_M has decimal word X followed by the M-digit complement of X (padded to M digits), with the empty prefix if A=1. Direct reversal gives

    rev(n) = (10^a - rev_a(X)) R_M,
    n' = A' R_M,
    A' = A + 10^a - rev_a(A-1).

This handles all true leading/trailing zeros. The positive increment forces eventual crossing A'>10^M, and at the first crossing 10^M<A'<2*10^M. Up to this point the repunit factor remains fixed. A possible exact change to R_(M+k), k>=1, is fully characterized:

    R_(M+k) divides A' R_M
    iff k divides M and A' = 1+10^k+...+10^M.

Proof: gcd(R_M,R_(M+k))=R_g where g=gcd(M,k). The necessary quotient R_(M+k)/R_g has highest decimal power 10^(M+k-g); if g<k it exceeds 2*10^M. Otherwise g=k and the quotient is Q=1+10^k+...+10^M>10^M, so the only permitted positive multiple is Q itself. The new coefficient is exactly R_M/R_k, a sparse repunit.

This is a parametric algebraic renewal condition with true widths and no bounded-stock enumeration. k=M yields the palindrome R_(2M), so is inadmissible for a Lychrel construction. Each coefficient update gives A' == 2 (mod 9), since rev(X)==X (mod 9). Thus writing r=M/k, any nonpalindromic exchange requires r==1 (mod 9), r>=10. In particular k<=M/10. After exchange M becomes M+k; the same k cannot be used at the next exchange, since (M+k)/k==2 (mod 9). A genuine chain must change scales.

For a sparse-repunit start after any exchange, the first update is 11*10^((r-1)k), r=M/k from the preceding exchange. All later coefficients divisible 11: for any update A' == (1+(-1)^a) A (mod 11), by fixed-width reversal. Hence a subsequent exchange needs Q divisible 11. For k even this forces r==10 (mod 11), in addition to r==1 (mod 9), i.e. r==10 (mod 99). For k odd it forces r odd, hence old M odd and new M even. Once M even, all subsequent exchanges in such a chain must have even k. These are necessary conditions, not a proof that a variable-k chain exists.

Exact failure of unit-scale renewal: if the previous exchange used k=1, the new M has initial A=R_(M-1)/9. For M>=4 write Z=10^(M-2). The coefficient trajectory up to first crossing is exactly

    (10 Z-1)/9,
    11 Z,
    11 Z+99,
    22 Z+88,
    44 Z+66,
    88 Z+22,
    176 Z-66.

All intermediate coefficients are <=100 Z=10^M. Formula follows by reversing the explicit words ending 98,87,65,21 with zero padding between the two-digit end blocks. The first crossing is > (10/9)10^M, but every permissible exchange quotient is <= (10/9)10^M. Consequently no larger repunit factor can be acquired at this contact, for any M>=4, even by changing k. Unit-scale renewal cannot generate an infinite chain.

Remaining targets: construct an actual variable-k chain with all intermediate palindrome tests excluded, or show every reachable sparse-repunit contact misses the allowed quotient (including k>=2). In f4 architecture, pursue variable-time stock replacement or a nondepleting 18/0 family rather than fixed-clock restoration of the killed 9 mode. No actual all-time seed and no Lean theorem asserted.

Reproducer: contact_certificate.py in this checkpoint directory, if present. All proofs above are paper arguments with explicit finite base checks.
