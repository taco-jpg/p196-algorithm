# Physical stock cost of compensated rank (2027-01-02)

Universal paper lower bound and polynomial-width construction, exact executed physical diagnostics. Not a temporal renewal. Pivot from the exponential initial-stock construction in compensated_rank.md to a necessary resource inequality for *any* arrangement of the five signed-loop species C,A,B,D,H.

## Necessary cyclic compensation count

Let P be an arbitrary finite concatenation of those loops containing C, W=2 len(P) the actual common target width, M_t the original orbit, Q=10^m-1, m>=3. Suppose Q divides all M_0,...,M_6. The physical identities of compensated_rank.md and nonuniform_rank_barrier.md give m|W and

    Q | 99(1+100 Z),

where Z=sum 10^p over all oriented D occurrences (both halves), the positive charge correction. Put R=Q/gcd(Q,99), so R divides 1+100 Z. Each D in P at position p contributes at positions p and W-4-p in Z. After multiplying by 100 the two exponent residues are e=p+2 and -e modulo m. Let v_i count these residues plus one at i=0. Thus v_i=v_(-i), v_0 odd, and if m even then v_(m/2) even. If k is the number of D in the half P, sum v=1+2k, and R divides sum v_i 10^i.

Apply cyclic decimal carrying: whenever v_i>=10 subtract 10 there and add 1 at i+1 modulo m. Each action preserves the residue mod Q (hence mod R), decreases total weight by 9, and cannot make a positive vector zero. It terminates at digits d_i in [0,9] encoding an integer in [1,Q]. If m odd then R=(10^m-1)/9, so the digits are a repeated nonzero digit and sum d>=m. If m even then R=(10^m-1)/99, so digits are a repeated nonzero padded two-digit block and sum d>=m/2. Therefore

    m odd: k >= (m-1)/2.
    m = 2 mod 4: k >= (m-2)/4.

For 4|m the digit sum is even. Write b_i for the total number of cyclic carries from position i; v_i=d_i+10 b_i-b_(i-1). As both v and the period-two d are reflection invariant,

    10(b_i-b_(-i)) = b_(i-1)-b_(-i-1).

The total K=sum b is odd, because sum v is odd, sum d even, and sum v-sum d=9K. If all b_i<=9, the displayed equation forces b_i=b_(-i), and then b_(i-1)=b_(i+1). Period two would make K=(m/2)(b_0+b_1) even. Contradiction. Thus some b_i>=10 and odd K>=11. This proves

    4|m: k >= m/4+49.

These are arbitrary-stock necessary bounds, independent of the arrangement and of any periodicity. Since each D has four columns per half, W>=8k, in particular bounded compensating stock cannot sustain unbounded rank in this six-clock geometry. This is a physical resource obstruction, not a prohibition of autonomous insertion of new D tiles.

## Efficient exact compensation

The first two bounds are sharp. Choose cyclic coefficients v:
* m odd: all ones. This is R, and the nonzero e residues pair under negation.
* m=2 mod 4: ones at even indices, zero elsewhere. This is R; the nonzero even e residues pair, and m/2 is odd.
* 4|m: start with v_i=10 for odd i, zero for even i, then set v_0=101 and subtract 10 at i=1,m-1. The original vector represents 100R, and the correction 101-10(10+10^(m-1)) is zero modulo Q. All coefficients nonnegative, reflection invariant, v_0 odd, v_(m/2) even. This gives k=5m/2+40 (not claimed optimal except m=4).

Realize each pair e,-e by one D at p=e-2 mod m, with multiplicity v_e for nonself pairs; use (v_0-1)/2 at e=0 and v_(m/2)/2 at the other self-pair. Every D replaces an AA slot and is paired with a BB-for-H substitution at s=p-1 mod m. By compensated_rank.md, the low-side changes 110*10^p and -1100*10^s cancel at t=0, then their multiples at t=1,2,3, and 671*10^p and -6710*10^s cancel at X. On the high side the exponents W-p-4 and W-s-6 also differ by one, giving the identical cancellation. This is actual mirrored placement, not a formal unsigned residue assumption.

Use a baseline block C B AA B H followed by A/B padding to length L; the AA starts at offset 10, H at offset 17. For m odd or m=2 mod 4 take L=32 and g=gcd(L,m)=1 or 2, respectively. Repeat the block (10^g-1)m/g times. For 4|m use L=1+m ceil(25/m), gcd(L,m)=1, and 54m copies. All padding lengths >=2; each block length is exact. The exponent residues of each AA slot plus 2 and each H slot plus 3 run over the necessary residues, with at least 9 slots per phase (99 in the g=2 case; 54 in the 4|m case). The required multiplicities are <=1,1,50 respectively. Select distinct AA and H slots independently within each required residue, so s=p-1 modulo m, no overlap. The repeated baseline is rank neutral: for each position j in its block, one run of m/g repeats sums to 10^(j mod g) times Q/(10^g-1) modulo Q, and repetition by a multiple of 10^g-1 annihilates this residue. The same is true in the reversed half and for all four flat rows and X, by the physical tile-local table. W is a multiple of m. Replacements preserve these five residues. M4=X+10^W-1 and M5=11X retain rank; the charge identity and chosen v then force Q|M6.

Widths of the actual common target:

    m odd: W=576m.
    m=2 mod 4: W=3168m.
    4|m: W=108m(1+m ceil(25/m)) <=108m(m+26).

This reduces the prior exponential stock requirement to linear (first two rank classes) or quadratic (third). The D counts meet the lower bound in the first two classes and at m=4. Every loop joins at the same signed state and short center zero; all actual carries and safety from compensated_rank.md apply, with C at the exterior. The literal calendar FFFGFG adds two physical digits (2G-T=-2); both unequal-width predecessor paths are genuine and safe. Executed exact replay for every m=3..32, including m=3 W=1728,k=1; m=4 W=12528,k=50; m=32 W=114048,k=120. The universal proof is algebraic, not extrapolation from these diagnostics.

## Scope and remaining obligation

This is a resource theorem about the signed compensation mechanism, not a complete Lychrel witness. Replacing arbitrary preallocated stock is not an actual temporal insertion, and the six-clock output still ends in 7. A genuine return would have to generate the necessary D multiplicities at physical widths compatible with the above lower bounds, or leave the five-loop geometry. No Lean runtime available; local Lean source only checks conditional arithmetic, not decimal realization or all-time renewal. Serotine returned AGENT_LIMIT. Current root README reports no accepted decimal existence proof.
