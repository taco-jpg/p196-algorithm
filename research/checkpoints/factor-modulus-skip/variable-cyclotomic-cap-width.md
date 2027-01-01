# Variable-width cyclotomic cap and first-overflow rank reframe

Arithmetic checkpoint using ordinary reverse-and-add; not a Lean proof or all-time Lychrel proof. Let Q=10^p, phi(Q)=Q^2-Q+1, 1<=d<=p, L=10^(d-1), and L<=B<10L. Define
    N(p,d,B)=B phi(Q)+11L(Q-1).
Write E=B-L, padded d digits. The actual decimal word is
    B | 0^(p-d) comp_d(E) | 9^(p-d) E.
The last two displayed blocks are each p digits. Its width is exactly 2p+d. If D=Q-11L+B, padded reversal satisfies R_p(D)+1=10^(p-d)R_d(B). Padded 3p reversal is (R_p(D)+1)phi(Q); removing the artificial p-d source leading zeros means dividing the reversal by 10^(p-d). Hence the true ordinary reversal is exactly R_d(B)phi(Q), and
    F(N(p,d,B))=(B+R_d(B))phi(Q)+11L(Q-1).
Every admitted source is nonpalindromic: gcd(phi(Q),Q-1)=1 and phi(Q)>11L, so N is not divisible by phi whereas its reversal is. During every non-growing cap step S=B+R_d(B)<10L, this is the same class with B replaced by S. No claim that the class renews after growth.

## First cap overflow: exact actual integers

If S>=10L, width grows by one. Put S=10L+T. In the narrow branch 0<=T<L, the literal next word is
    S | L-1-T | Q-L+T
with last two p-digit padded blocks; true width 2p+d+1. Let K=R_(d-1)(T), with the empty block R_0(0)=0 for d=1. Reversing the three blocks (the first has d+1 actual digits) gives exactly
    R(N_next)=100(K+1)phi(Q)-99.
Indeed R_p(Q-L+T)=(K+1)Q/L-1, R_p(L-1-T)=(L-1-K)Q/L, and R_(d+1)(S)=100K+1. Thus F(N_next)=[S+100(K+1)]phi(Q)+11L(Q-1)-99.
Only T units 0 or9 can occur: the leading two digits of S are 10; the outer mirrored sum of B is then 10 or9 according as its inner carry into the most significant original column is 0 or1.

If S=11L, then N_next=11L Q^2 and F(N_next)=11LQ^2+11 is an actual palindrome. If S>11L, put U=S-11L, 0<U<9L. The exact blocks are
    S-1 | Q-U | U
and the true ordinary reversal is
    10 R_d(U)phi(Q)+[100L+10 Delta](Q-1)+11,
    Delta=R_d(U)-R_d(U-1).
This follows by applying the same padded-block reversal (middle reversal is Q-1-R_p(U-1), first block has d+1 actual digits); R_(d+1)(S-1)=10R_d(U-1)+11. Hence the exact following number is
    [S+10R_d(U)]phi(Q)+[111L+10Delta](Q-1)+11. Here Delta=L if U units nonzero, otherwise Delta=11*10^(d-1-z)-10L for z trailing zeros.
These formulas describe contact, not an infinite return.

## Direct one-step literal rank migration impossible

Suppose F(N(p,d,B)) is N(p+r,d',C) with r>=1, 1<=d'<=p+r, C d'-digit. Put K=10^r, R=KQ, g=actual growth flag; width requires d'=d+g-2r, M=10^(d'-1)=10^g L/K^2. Let S=B+R_d(B), delta=S-K^2 C, and Den=(K^2-K)Q-(K^2-1)>0. From equality of the exact integers:
    delta phi(Q)=C Den+11M[(K-K^2/10^g)Q+(K^2/10^g-1)].
For g=0 this is (C-11M)Den. Since M<=C<10M, Den<K^2(Q-1), and phi(Q)>Q(Q-1), one gets 0<|delta|<10L/Q<=1, impossible.
For g=1, F(input)<2 R^2 M by actual input width. N(p+r,d',2M)>2R^2M (monotonic formula, difference 9M(R-1)>0), hence C<2M. The displayed equation gives delta=0 mod9 and |delta|<(31LQ+11L)/phi(Q)<4 using L<=Q/10, Q>=10. Thus delta=0. Rearranging:
    C=11M(K-10)/(10(K-1))-99MK/(10Den).
K=10 gives negative C. For K>=100, M<=Q/K^2 gives 0<99MK/(10Den)<1/[10(K-1)], so this is not an integer (first term has denominator dividing 10(K-1)). No upward literal one-clock migration between these disjoint classes. No conclusion about delayed or same-next aliases.

## Exact first narrow-overflow one-clock folded coalescence obstruction

Use ordinary folded raw sums q_i (sum of two mirrored digits) and doubled true center when odd. Equal next folded words imply the same next-next actual integer, but not necessarily equal next integer. The local flat map F emits q'_i=(q_i+l_i) mod10+(q_i+h_(i+1)) mod10 for the true low/high incoming carry bits. In particular q'_i=9 implies q_i in {4,9,14}; these are also closed under complement q->18-q. Values in that set cannot emit 16 or17 in F. For growth G, emitted q'_i is previous high digit plus current low digit (position zero uses previous pending growth digit1).

Suppose narrow overflow S=10L+T, T padded m=d-1 digits t_0,...,t_(m-1) from most significant, and p-d>=1. The actual n1 has top S=1 0 T, middle p-padded comp_m T, low p-padded 9^(p-d+1) T. Its first d+1 raw positions are
    q0=1+t_(m-1), q1=t_(m-2),
    q_i=t_(i-2)+t_(m-1-i) (2<=i<=m-1),
    q_m=9+t_(m-2), q_(m+1)=9+t_(m-1),
where d>=3 for these expressions. After any remaining q9 stock there are q_p=9-t_(m-1), q_(p+1)=9-t_(m-2). Subsequent centered raw cells have
    q_(p+2+j)=18-q_(m-1-j)
for indices belonging to actual ordinary folded cells; if index is the true odd center, the same statement uses doubled center. This follows directly by pairing the two complementary middle digits after the first two were used by the unequal-width outer blocks.

Try any same-next *folded* alias of n1 into N(p+r,d',C) with r>=1 and d'=d+1-2r>=1 (equal actual source width); require same true next clock (otherwise folded widths differ). The target folded word is: palindromic cap s_i (formed from E=C-M) with +1 on first q, followed by q9 stock of length p+r-d', then complementary half s with actual center.

* T units0 (true n1 F): source head q0=1, output 2 or3. Hence target F head q0'=1, target s0'=0. Target cap last q=0 gives outward low carry0, target first central q=18 gives inward high carry1; the q9 stock is all Opp and emits q9 on F. At the target first central position p+r its F output is16 or17, since low incoming carry0 (if d'=1 use the doubled true center: output16). At this exact position the source raw is complement of source cap counterpart index i=m for r=1, or i=m-r+1 for r>=2. Each i is in the target q9 stock, starting at d'=m+2-2r. Thus source q_i must emit9 in F; q_i belongs to {4,9,14}. Its complementary raw at p+r cannot emit16/17. In the true-center case it is even, 4 or14, and emits doubled digit8 or10, not16. Contradiction. This covers all r under the stated gap, narrow and d>=3 conditions.

* T units9 (true n1 G): assume p-d>=3, so at least two actual q9 stock cells occur immediately after source final cap q_(m+1)=18. If eta is the inward high carry on those stock cells, the first stock G output is8+eta (previous high digit from raw18, low digit zero), and the following stock output is9 if eta=0, zero if eta=1. These are unequal. At both positions the larger-rank target has interior q9 stock (it starts at d'<=m, ends at p+r, and has fixed carry bits throughout that q9 run). Its G outputs there are equal. Contradiction. This covers all r under the stated gap, narrow and d>=3 conditions.

Scope: these are direct literal and immediate first-narrow-overflow folded alias obstructions, not a general rank-migration theorem. Wider overflow S>11L, later coalescence, different sign/factor roles, very small gaps in the G case, and a recurrent finite actual seed remain open. No all-time Lychrel proof is claimed.
