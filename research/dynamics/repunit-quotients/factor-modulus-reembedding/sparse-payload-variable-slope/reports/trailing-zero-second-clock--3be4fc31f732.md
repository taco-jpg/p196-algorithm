# All trailing-zero strict cap exits: uniform second-clock rank obstruction
2027-01-01. Continuation of half-rank-exit.md and nested-two-clock-cap-reset.md. Paper derivation, exact executed Python regression, NOT Lean checked. No Lychrel witness, no closed family.

## Domain and theorem
Let f=h+2t, h>=2, t>=1, P=10^h, J=10^t, Q=P J^2. For ANY 0<d<P with d mod10 nonzero, put b=Jd, E=Q^2+bQ-b-1, Y=step(E), Z=step(Y), with original canonical decimal reversal (leading zeros of reversed words discarded). In particular this includes every genuine strict cap exit with t=v10(b)>=1: matching first t mirrored cap pairs gives f>=2t+2 and b<10^(f-t). We do not require d actually arise from a cap difference, so the exclusion is stronger than the genuine-exit domain.

**Claim:** for every e>f, 10^e-1 does not divide Z. In combination with the earlier first-clock theorem and unit-terminal second-clock classification, this closes the entire remaining trailing-zero loophole at the first two post-exit clocks. No variable slope survives at those clocks. It does not exclude longer returns or higher-density family renewal.

## Exact ordinary words and digit mass
Set r=rev_h(d) (padded h-digit positional reversal), k=10r-d. Because d0>0, P<=10r<10P, so 0<k<10P and k0=10-d0 in 1..9. From the exact exit response (or direct reversal of the blocks 1, b-1, comp_f(b)),
    Y = 11Q^2 - Q J k + J k - 11Q/J.
Since Jk<Q and 11Q/J<=1.1Q, we have 10Q^2<Y<11Q^2: more precisely for t=1, Q-Jk>=J and Q>=10^4, so (Q-Jk)Q+Jk-11Q/J>0; for t>=2 the margin is even larger. Its actual width w=2f+2, leading digit1, second digit0, last t digits zero. In particular Y is nonpalindromic. Let q_i be its symmetric raw digit-pair sums, indexed from LSD. q_0=1. Since q_(w-1)=1 and the carry entering it is at most1, Z has width exactly w.

For t>=2 there is the exact high/low f-block decomposition
    Y = (11Q-Jk-1)Q + J[(J-11)P+k].
The high block is prefix 10 followed by the f-digit complement of Jk. The lower block is exactly f digits (with padding), and is divisible by J. Consequently q_1=0 and q_f=q_(f+1)=18, since the last t digits of the high block are 9 and the center lies in its last two positions. There is a genuine carry in step(Y), so Z is nonpalindromic as well (a flat palindromic output from a symmetric raw tape requires every carry zero by the unique outer-to-inner reconstruction).
Write k=uP+v, 0<=u<=9, 0<=v<P. The lower block divided by J is (J-11+u)P+v. For u=0, digitSum(J-11)=9(t-2)+8+9=9t-1. For u>=1, J-11+u is J-10 through J-2; its digitSum is 9(t-1)+(u-1)=9t-10+u. Adding the high block digitSum 1+9f-digitSum(k) gives in both cases
    digitSum(Y)=9(f+t-[k>=P]).
Here and below [condition] is 0 or 1.

For t=1, if k>=P, exact blocks are
    Y=(11Q-10k-1)Q+10(k-P).
Again the high block is 10 followed by comp_f(10k), so q_1=k0 and q_f=18-k0, and digitSum(Y)=9f since digitSum(k-P)=digitSum(k)-1. If k<P, the exact blocks instead are
    Y=(11Q-10k-2)Q+10(9P+k).
The high block is 10 followed by comp_f(10k+1); k<P forces d0=1 (otherwise 10r>=2P), hence k0=9. Thus q_1=9, q_f=8 and digitSum(Y)=9(f+1). These are the same mass formula above. No hidden leading zeros, imaginary center, or substitution of an alias is involved.

## All-rank folded cyclic carry lemma
Suppose 10^e-1 divides Z with e>f, so f+1<=e<=w (larger divisors exceed Z). Fold q into F_j=sum_(i mod e=j) q_i. Each F_j is in [0,36] because w<=2e. There are cyclic carries c_j in [0,4] with
    F_j=10c_j-c_(j-1).
Indeed the numeric value of each cyclic rotation of F is a nonnegative multiple of 10^e-1 and at most 4(10^e-1); dividing each rotation by the modulus gives the carries with the indicated indexing, by telescoping. Conversely the displayed relation yields divisibility.
Raw reflection gives q(10^-1)=10^(-(w-1))q(10) modulo 10^e-1; hence both F(10) and F(10^-1) vanish. Substituting F(z)=(10-z)C(z) in the cyclic ring gives (10^e-1)|99 C(10^-1). The padded base-ten word C(10^-1) has ordinary digits 0..4, up to a cyclic permutation. Since gcd(99,10^e-1) is 9 for odd e and 99 for even e, it consists of repeated one- or two-digit blocks (divide the modulus by the gcd and use the geometric series). Hence c is constant for odd e, and at most alternating for even e. In particular
    9 sum c_j = sum F_j = 2 digitSum(Y);
    e divides 4 digitSum(Y)/9.
If e>f+1 there are at least two adjacent deficient columns w-e<=j<e, each with one raw entry, so F_j<=18 for both parities. For an alternating carry pair A>=B, 10A-B>=9A, so A<=2; B=0 forces A=0 by nonnegativity. A=2,B=1 would give 19 in a deficient column. The zero pair is impossible since q0=1. Therefore F is uniformly 9 or uniformly 18.

## Exclusion when t>=2
If e=f+1, F_0=q_0+q_(f+1)=19. The only c_0,c_(e-1) in [0,4] with 10c_0-c_(e-1)=19 are 2,1. Hence e is even, the cyclic carries alternate 2,1 and digitSum(Y)=27e/4, contradicting digitSum(Y)>=9(f+1)=9e.
If e>f+1, its deficient region contains both true center entries q_f=q_(f+1)=18. Uniform F=9 is impossible. Uniform F=18 forces e=digitSum(Y)/9=f+t-[k>=P]. It also gives q_(w-1-e)=q_e=17, since F_0=q0+q_e=18 (here e<w automatically by the mass formula).
* If k<P, e=f+t and j=w-1-e=f+1-t. The low block digit at j is the tens digit of J-11, namely8; the high reflected digit at f+t is 9-k0. Thus q_j=17-k0<17, contradiction.
* If k>=P, e=f+t-1, so e>f+1 implies t>=3. At j=f+2-t the low digit is the hundreds digit of J-11+u, namely9, since 1<=u<=9. Its reflected high digit is at local index t-1, also9. Thus q_j=18, contradiction.
This excludes every nonlinear slope and the near-threshold rank e=f+1 simultaneously.

## Exclusion when t=1
If e=f+1 and k>=P, e|4f by the cyclic carry lemma; hence e|4, contrary to f>=4. If k<P, F0=q0+q_(f+1)=9. The bounded carries must have c0=c_(e-1)=1, forcing all carries1 by period at most2. This contradicts sum c=2(f+1)=2e.
For e>f+1, uniform F=18 would force e=digitSum(Y)/9<=f+1. Uniform F=9 instead forces e=2digitSum(Y)/9. If k<P this equals w and requires q0=9, contrary to q0=1. If k>=P this equals 2f=w-2; F0=q0+q_(w-2)=1+q1=9 forces q1=k0=8. But then q_f=18-k0=10, contradicting the deficient center value9. This completes the proof.

## Evidence and next constructive target
Executed trailing-zero-cap.py on 42,634 cases, including all nonzero-terminal d of lengths up to h=4 (padded), t=1..4 and additional large random cases h<=45,t<=35. All exact width, mass, q-boundary and rank checks passed. This corroborates, not replaces, the paper theorem. A separate exploratory 7,050 genuine-difference/stock pairs through 20 physical clocks produced no later high-rank cap return; not claimed as universal evidence. The proof leaves t=1 safety of Z unclassified; t>=2 is safe through Z. Neither new theorem has been compiled with Lean; lean executable absent. Original Lychrel196.step, Palindrome, orbit, IsLychrel, DecimalLychrelExistence unchanged.

Combined with the previous two-clock theorem, any strict cap exit with f>=4 that rejoins a larger-rank two-block cap within two subsequent clocks must have t=0, b0=5 and the unique coalescent canonical reset. (The t=0 classification assumes a nonpalindromic cap arrival.) Thus varying trailing zero stock length cannot repair the unique reset's next b0=3 obstruction. To obtain a true finite Lychrel seed, the next useful target is a third-or-later physical clock, or a higher-density construction where the first doubled rank is replenished without a cap reset. No all-time closed class established.
