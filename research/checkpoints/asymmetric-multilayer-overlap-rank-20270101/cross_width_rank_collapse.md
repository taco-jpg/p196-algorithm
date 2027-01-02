# Exact rank collapse after cross-width coalescence (2027-01-02)

Status: all-parameter block proof, executed exact Python checks, uncompiled local Lean draft. This is an obstruction to uninterrupted rank renewal, not an all-time exclusion of these seeds.

Let P=C B^b A^a be the folded long half block from cross_width_rank.md, with C=(1,2,1,9,18,9,0), B=(1,2,1), A=(1,1), b=0 or 1, a>=0, l=7+3b+2a>=9. Allow ANY m>=3 coprime to l, and ANY positive n divisible by 9m (arbitrary stock enlargement). Set x=10^l, H=x^n, S=(H-1)/(x-1), Q=10^m-1. Let M0 be the common target with folded word P^n reverse(P)^n. Define M_(t+1)=M_t+reverse_decimal(M_t). Every block below is written units first. Since each block position in S visits each exponent residue modulo m a multiple of nine times, Q divides S, and H=1 modulo Q.

## Exact physical block calculation

For t=0,1,2,3 the actual M_t equals (U_t+H V_t)S, where the two blocks are respectively u_t T_t^b d_t^(2a) and d_t^(2a) T_t^b v_t, with rows
```
 t  u_t      v_t      T_t  d_t
 0  1219801  0980221  121  1
 1  2439602  1960442  242  2
 2  4879204  3920884  484  4
 3  8660597  7949579  869  8
```
For the initial folded word normalize the two core blocks with incoming/outgoing zero; the padding digits never carry. For subsequent rows through t=3, add each block to the reflected opposite block, with zero incoming/outgoing carries at the block boundaries. Check each row by the integer equality U_(t+1)=U_t+R_l(V_t), V_(t+1)=V_t+R_l(U_t), both less than x; this block equality is the carry certificate and does not depend on the optional padding length. At t=3 every folded coefficient is >=9, the first is 17, so the carry into every subsequent digit is 1. Normalizing with incoming 1 throughout gives U4 = value(8420095 838^b 7^(2a)), V4=R_l(U4), where R_l denotes padded l-digit reversal. The actual initial carry zero changes the units by -1; the final carry contributes H^2. Therefore
    M4=(U4+H V4)S+H^2-1.
No artificial leading zero or shifted center is used. M4 has actual width 2ln+1.

Reversing its actual digits gives 1+10*(R_l(V4)+H R_l(U4))*S-H^2: the initial block U4-1 differs in its units only and becomes the final reflected block. Thus
    M5=11(U4+H V4)S.
Write alpha=floor(11 U4/x), beta=floor(11 V4/x). The most significant two digits of U4 are 77 if a>=1, 83 if a=0 (then b=1), and of V4 are 84. Hence alpha=8 or 9 respectively, beta=9. Define U5=11U4-alpha*(x-1), V5=11V4-9*(x-1). These are genuine l-digit blocks (11U4 mod x is far below x-alpha, and likewise for V4, as follows from the same leading-digit bounds). Then
    M5=(U5+H V5)S+9H^2-alpha+(alpha-9)H.
This is an actual digit decomposition: first low block U5-alpha, then n-1 copies of U5, first high block V5+alpha-9, then n-1 copies of V5, terminal digit 9. U5 units/tens are (6,3) or (7,3); U5-alpha has units/tens (8,2). V5 units are 6 or 7 respectively, so the high first correction does not borrow further. The exact padded reflection changes are
    R_l(U5-alpha)-R_l(U5)=(99-10alpha)*10^(l-2)
    R_l(V5+alpha-9)-R_l(V5)=(alpha-9)*10^(l-1).
Reflection about the actual width 2ln+1 sends these corrections to (99-10alpha)H^2/10 and (alpha-9)H. Its initial 9 comes from the true terminal. Put K=U5+10R_l(V5)+H(V5+10R_l(U5)). Adding the real reflection yields
    10 M6=10 K S+(189-10alpha)H^2+90-10alpha+20(alpha-9)H.
This identity is independent of stock size and includes both moving-center and exterior corrections. The original next step has outer sum 17, hence actual width 2ln+2 and leading 1.

Safety: outer low/high digits for t=0..6 are (1,1),(2,2),(4,4),(8,9),(7,1),(8,9),(7,1). For the first three rows the third exterior digits differ (1/2,3/4,7/8). Thus all seven states are nonpalindromic. The six actual transitions are FFFGFG, T=6,G=2, with every prefix satisfying 2G-T<=0. Both original source paths add one earlier F or G, respecting 2G-T<=3.

## Exact obstruction

The first six states M0 through M5 all retain rank m. But subtraction of 99 gives the exact factorization
    10M6-99=10KS+(189-10alpha)(H^2-1)+20(alpha-9)(H-1).
Since Q divides S and H-1, 10M6=99 modulo Q. Since gcd(10,Q)=1,
    gcd(M6,10^m-1)=gcd(99,10^m-1)
                   =9 if m odd, 99 if m even.
In particular EVERY divisor rank e>=3 of m disappears simultaneously; no choice of additional copies or alternate digit split in the same coalescent source can prevent this. This disproves a monotone retained-rank renewal through these six actual clocks for the entire constructed family, not merely a sample of ranks or stock lengths. It does not disprove later rank recovery, different coalescence loops or all-time palindrome avoidance. A future renewal must explicitly cancel this boundary defect or allow rank loss and regain; rank divisibility alone does not close.

The accompanying Python checker independently replays the original operation and all seven exact expressions for 53 coprime pairs (3<=m<=15,9<=l<=15), using n=9m. The proof is universal in n; finite replays are only diagnostics. Lean 4.19 unavailable, source-only local divisibility draft supplied, no kernel receipt. Root README still OPEN; private workspace registration returned AGENT_LIMIT.
