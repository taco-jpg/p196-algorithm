# Source-width signed first-event gap: exact obstruction and carry transport

Status: paper derivation and standalone **uncompiled** local Lean draft. No
decimal Lychrel witness, no existence theorem, no kernel-verification claim.
Original decimal reverse-and-add only. The supplied #966 issue and commit
685ed2064c6d18d8196a61355b9b8c125f4ab9be were not retrievable in this session;
the coordinate convention below is therefore specified independently.
No Work, Codex, paid service, or cap enumeration was used.

## 1. Exact original arithmetic

Let n=11K>0, L=digits(n), M=L-1. Pad K to exactly M digits k_i (little-endian),
since K<10^M. Extend k_i by zero outside 0<=i<M. Let c_i in {0,1} be the
ordinary carry into column i of multiplying K by 11. Thus c_0=c_L=0 and

    n_i=k_i+k_(i-1)+c_i-10*c_(i+1), 0<=i<=M.

Padded reversal of n has the same integer value as ordinary decimal reversal,
even when n ends in zero. Reversing this equality over the true L columns
and summing powers of 10 yields

    rev(n)=11*rev_M(K)-99*sum_(i=0)^(M-1) c_(M-i)*10^i.

In particular rev(n) is divisible by 11. Write K'=(n+rev(n))/11.
Its raw quotient columns are

    s_i=k_i+k_(M-1-i),
    a_i=s_i-9*c_(M-i),
    u_i=a_i+b_i-10*b_(i+1), 0<=i<M,

where b_0=0 and b_(i+1)=floor((a_i+b_i)/10), so u_i in [0,9].
Inductively b_i in {-1,0,1}, because -10<=a_i+b_i<=19.
Since 0<K'<2*10^M, the remaining leading digit is u_M=b_M in {0,1}.
For boundary bookkeeping set b_(-1)=b_(M+1)=0 and s_(-1)=s_M=0.
Let C_i be the standard multiplication carry into column i of 11K'.
Let e_i be the original reverse-add carry into column i, with e_0=0 and
e_L=g in {0,1}; the actual output width is L+g.

The raw reverse-add sum d_i=n_i+n_(M-i) satisfies

    d_i=s_i+s_(i-1)+c_i+c_(M-i)-10*(c_(i+1)+c_(M-i+1)).

Substitution of the normalized quotient digits into the product 11K' gives
the same normalized output as d_i+e_i-10*e_(i+1). Comparing the carries,
starting from e_0=0, gives the exact identity, including the outer boundary,

    e_i=b_i+b_(i-1)+C_i-c_i+c_(L-i), 0<=i<=L.

In particular e_L=b_M+C_L, and under no product growth both terms are zero.

Define the SOURCE-padded mirrored sums and reflected masks

    T_i=b_i+b_(M-i), 0<=i<=M,
    P_i=C_i+C_(L-i),
    H_i=e_i+e_(L-i), 1<=i<=M.

Adding the two exact carry equations gives

    H_i=T_i+T_(i-1)+P_i.

For a product growth g=1 the output high-cut C_(L-i) is at distance i+1,
not i, from the actual new high end. Thus P_i is source-reflected, not
silently target-reflected. For F (g=0) the two are identical. A convention
reflecting b at M+1 instead of M on growth is a different T and is not
covered by the source-width T bounds below.

## 2. Exact local classification of the mirrored signed carry

For 0<=i<M, subtract the normalized quotient digit at M-1-i from that at i:

    u_i-u_(M-1-i)
      = 9*(c_(i+1)-c_(M-i))
        +b_i-b_(M-i-1)-10*b_(i+1)+10*b_(M-i).

Use the original carry identities at i+1 and M-i to obtain

    u_i-u_(M-1-i)
      =11*T_i+10*(C_(i+1)-e_(i+1))+C_(M-i)-e_(M-i).   (A)

The digit difference is between -9 and 9. The two carry differences are
between -1 and 1, hence T_i is between -1 and 1. The endpoint T_M=b_M is
also in [0,1].

If T_i=-1, (A) forces C_(i+1)=1 and e_(i+1)=0: without the +10
term the right side is at most -10. For 1<=i<M the same argument at M-i,
where T_(M-i)=T_i, forces C_(L-i)=1 and e_(L-i)=0. Similarly T_i=1 forces
C_(i+1)=C_(L-i)=0 and e_(i+1)=e_(L-i)=1.

These conditions are in fact equivalent for interior i. For the negative
direction, suppose both indicated C=1,e=0 conditions hold. Equation (A)
implies T_i<=0. If T_i=0, its first instance forces u_i=9,
u_(M-1-i)=0 and C_(M-i)=0,e_(M-i)=1. Its reflected instance forces
u_(M-i)=9,u_(i-1)=0 and C_i=0,e_i=1. But the actual next multiplication
column i is then 9+0+0, which cannot produce C_(i+1)=1. Contradiction.
The positive case is dual: assuming both C=0,e=1 and T_i=0 forces
u_i=0,u_(i-1)=9,C_i=1, which must produce C_(i+1)=1. Therefore

    T_i=-1 iff C_(i+1)=C_(L-i)=1 and e_(i+1)=e_(L-i)=0,
    T_i=+1 iff C_(i+1)=C_(L-i)=0 and e_(i+1)=e_(L-i)=1.

The proof uses genuine normalized product digits and does not allow
independent fictitious carry assignments. The companion Lean draft
formalizes the local integer equalities and bounds, not the digit-list
bridge or the parameterized whole-word family.

## 3. First-event ordering: one direction impossible

Let j_C=min{i>=1 : P_i>0}, j_T=min{i>=1 : T_i<0}, with missing
events represented by infinity. At any finite negative event i, the
classification forces C_(L-i)=1, so P_i>0. Thus j_C<=j_T whenever
j_T is finite. Negative-first strict separation cannot occur in these
coordinates, at any width or growth calendar.

For F, a palindrome output has no original addition carries: if y_i are
output digits of unchanged width, palindrome symmetry and raw d_i symmetry
give e_i-e_(L-1-i)=10*(e_(i+1)-e_(L-i)). The left difference lies in
[-1,1], so both differences vanish. Comparing adjacent indices propagates
e_0=0 throughout. Conversely all e=0 gives a palindrome. Hence under
F-palindrome H_i=0 and T_0=b_M=0. Until the first positive P_i, all T_i=0;
at that first event T_i=-P_i<0. Thus j_T=j_C if any multiplication carry
exists. Strict j_C<j_T is a sufficient immediate F safety condition but
is not closed, as the following family proves.

## 4. A two-parameter exact counterexample to arbitrarily deep,
##    arbitrarily wide first-event separation

Let r>=4, W=2r+6, M=W-1. Form the following three nonoverlapping blocks:

    N  = 2651*10^(W-4)+260040*10^r+1540,
    N1 = 3102*10^(W-4)+300102*10^r+3102,
    N2 = 5115*10^(W-4)+501105*10^r+5115.

Every displayed integer has true width W. The two outer blocks have four
digits, the middle block six digits, with symmetric gaps of r-4 zeros.
All three are divisible by 11:

    K  = 241*10^(W-4)+23640*10^r+140,
    K1 = 282*10^(W-4)+27282*10^r+282,
    K2 = 465*10^(W-4)+45555*10^r+465.

Direct reversal of each block in its true padded block width, swapping the
outer blocks, gives N+rev(N)=N1 and N1+rev(N1)=N2; the block sums fit
their widths so there is no interblock carry and both clocks are F.
N and N1 are nonpalindromes; N2 is a palindrome.

The source quotient multiplication carries vanish outside the central
23640 block: 241*11=2651 and 140*11=1540 have no multiplication carries.
The mirrored raw sums of the outer quotient digits normalize to 282
on both sides without a signed carry. For the central block, its digits
in low-first order, multiplication carries, raw signed sums, normalization
carries and normalized quotient digits are exactly

    k=(0,4,6,3,2)
    c=(0,0,0,1,1,0,0)
    a=(2,-2,3,7,2)
    b=(0,0,-1,0,0,0)
    u=(2,8,2,7,2).

The zero guards (including the one unused quotient column immediately
outside each block) keep this arithmetic independent of r. Consequently
the only negative b is at r+2, the first negative mirrored T is at r+2,
and T is zero everywhere outside its central two negative cuts.
Multiplying the HIGH 282 block by 11 gives 3102, with a carry into the
leading product column; therefore j_C=1 and j_T=r+2. At the following
step the HIGH 465 block also has a carry into the leading product column
(465*11=5115), and N2 is an F palindrome; hence j_C=j_T=1 at that clock.

To send BOTH indices arbitrarily far from the exterior, independently
choose s>=2, let W_s=W+2s and Q=10^(W_s-2)+1. Define

    X  = 11*Q+10^s*N,
    X1 = 22*Q+10^s*N1,
    X2 = 44*Q+10^s*N2.

The true width is W_s, and the added exterior blocks 11,22,44 are symmetric,
carry-free and disjoint from the middle W-column word. Padded reversal
therefore gives X->X1->X2 with genuine F,F and no hidden carry. The quotient
padding is W_s-1, and both source and target multiplication masks and
signed b histories inside N shift by exactly s. Exterior quotient digit
normalization has no carry (1+1=2, then 2+2=4), as does multiplication
of those isolated digits by 11. Thus at the first clock

    j_C=s+1,
    j_T=s+r+2,
    j_T-j_C=r+1,

whereas at the second clock X2 is a genuine palindrome, its multiplication
mask is nonzero and j_C=j_T=s+1. X and X1 are nonpalindromes because their
central words are. All statements hold for every r>=4 and s>=2.
For example j_T=W_s/2-1, so the gap can approach half the true width
while j_C also tends to infinity.

This is an exact analytic family, not evidence extrapolated from a finite
search. It rules out one-step forward closure based solely on the positive
first-event separation, even with an arbitrarily large additive buffer or
a large fractional-width buffer below one half. It does not refute an
invariant with further full-word constraints or temporal debt.

## 5. Growth-palindrome simplification in actual product width

This fact concerns the original product width growth g=1 and the standard
multiplication carries of the actual 11K', not any alternative internal
notation F/G or shifted signed normalization.

Let y_i=d_i+e_i-10e_(i+1) for i<L, and y_L=1. If the output is palindrome,
then y_0=1, so d_0=1+10e_1. Since e_L=1 and d_(L-1)=d_0, d_0=1 is
impossible. Thus d_0=11 and e_1=e_L=1. Inductively suppose
d_(i-1)=11a and e_i=e_(L-i+1)=a for a in {0,1}. Comparing y_i=y_(L-i)
and using d_(L-i)=d_(i-1) gives

    d_i=10e_(i+1)+e_(L-i).

The two carries on the right both arise from the same raw pair d_i
(their respective incoming carries may differ). If d_i is 0 or 1,
both are zero; if it is 10 or 11, both are one. These are the only
four possibilities from the equality. Thus d_i is 0 or 11, with
e_(i+1)=e_(L-i)=d_i/11. This induction includes the true center.

Consequently K' = sum_(i=0)^(L-1) (d_i/11)*10^i has only binary digits
and every multiplication carry of 11K' vanishes. Conversely if d_0=11
and every d_i is 0 or 11, the raw polynomial is 11 times a symmetric
binary digit word and its normalized output is a palindrome of width L+1.
So any actual growing palindrome with a nonzero *standard next product*
multiplication carry is impossible, without a first-negative test.
This does not assert that another agent's unavailable provisional G
notation uses these exact coordinates.

## 6. Fixed-cut chronological telescoping; remaining gap

For any fixed j>=1 after the orbit width is at least j, set B=10^j,
A_t=n_t mod B, R_t=rev(n_t) mod B. The low digit of rev(n_t) is the
nonzero leading digit of n_t, so 1<=R_t<=B-1. The exact original carry is

    B*e_j(t)=A_t+R_t-A_(t+1).

Over N consecutive actual steps, B*sum e_j=sum R_t+A_start-A_end
>=N-(B-1). In particular every block of B steps has a carry at that fixed
cut. In the divisible-11 sector the signed carry transport above telescopes
at the same fixed low cut (with no width approximation):

    sum_t [b_j(t)+b_(j-1)(t)+c_(L_t-j)(t)]
      = sum_t e_j(t) - (c_j(end)-c_j(start)).

This gives a linear lower bound on cumulative signed carry-plus-high-source
carry, despite arbitrary product-width growth. It is not a co-Buchi rank:
carry bursts can compensate arbitrarily many noncarry clocks, and neither
identity bounds the number of palindrome visits. A valid existence
construction must supply a further bounded debt or renewable physical
resource, or a fundamentally different construction. No such all-time
inductive family is established here.

Verification status: the arithmetic in this note is symbolic, with all
explicit block products and carry vectors exposed for independent review.
The local Lean source is not compiled: this environment lacks Lean/lake/elan
and network DNS cannot obtain the toolchain. No checked status is asserted.
