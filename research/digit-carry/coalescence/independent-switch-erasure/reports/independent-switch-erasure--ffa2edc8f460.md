# Independent switch erasure with actual GFGF and FFFGF continuation

Status: analytic proof and exact block arithmetic; **not a Lean-accepted result and not a decimal existence proof**. Lean 4.19.0 was unavailable in the execution environment. Source baseline: main commit 812299a032c37fe1b9f121b1d9452b83ebc42b78, growth-quotient-group-rigidity (the two supplied hashes are blob IDs). This is a noninjective ordered product, not a group-cocycle or additive LP.

## 1. Physical rank-one transfer

For a list of raw coefficients w, normalize with incoming carry p in {0,1}, using d=(w+p)%10 and next carry floor((w+p)/10). On an even symmetric raw word the corresponding reflected half digit sums are the forward emitted list plus the reverse of the list emitted from the other end. Consider

U=(5,4,9,5,0), V=(5,9,4,5,0)
W_U=(5,9,13,14,5), W_V=(5,14,13,9,5).

The W lists are the adjacent-sum coefficients in multiplying a diagonal decimal quotient by 11, including the adjacent outside zero and the block's final zero.

For arbitrary incoming ports p (left) and r (right), both W choices emit the identical paired sum list
Q(p,r)=(11+p,9,7,9,11+r),
and both outgoing ports are zero. Explicit forward/backward emitted lists:
- W_U: (5+p,9,3,5,6), reverse-aligned (6,0,4,4,5+r).
- W_V: (5+p,4,4,0,6), reverse-aligned (6,5,3,9,5+r).

Use ordered cut-state (forward carry, backward carry) in the order 00,01,10,11. The actual transfer matrix E has E[(p,0),(0,r)]=1 for all p,r and zero elsewhere. E=u v^T, u=(1,0,1,0)^T, v=(1,1,0,0)^T, so v^T u=1 and E^2=E (also over nonnegative integers). Internal cuts of successive blocks must be 00. With U weighted by 1 and V by z, the exact polynomial counting physical choices through m blocks is ((1+z)E)^m=(1+z)^m E. This is an actual rank-one noninjective carry transfer, not equality of abstract group products. The common internal output is Q=Q(0,0)=(11,9,7,9,11). At the exterior two cuts Q(p,r) retains only the incoming bits, not the switches.

## 2. Genuine roots and an exponential-width-variable fiber

Fix m>=1 and independently choose B_i in {U,V}. Put H=50 B_1 ... B_m 4 and K=int(H 0 reverse(H)), with true width L=10m+7. Construct a canonical root of width L as follows. For every mirrored position of K, let the symmetric raw coefficient be its digit, except replace the outer 5 by 14 and every 9 by 18; the true central coefficient is 0. Realize each raw pair q by high digit min(9,q) and low digit q-min(9,q). Thus the root begins 9 and ends 5, with exact central digit 0. It is positive and nonpalindromic, and all 2^m roots are distinct.

For any symmetric raw coefficients q_0,...,q_(L-1) in units-first order, with actual carries c_0=0,c_L=1 and d_i=q_i+c_i-10c_(i+1), set a_i=q_i-9c_(i+1). Direct summation using q symmetry gives
n_1+rev(n_1)=11 sum_{i=0}^{L-1} a_i 10^(L-1-i)
where n_1=sum q_i 10^i. Indeed rev(n_1)=1+sum d_i 10^(L-i); the carry terms in n_1+rev(n_1) telescope to -99 sum c_(i+1)10^(L-1-i), and the leading 1 cancels the endpoint -c_L. This uses true overflow, with actual width L+1; trailing zeros cause no issue for ordinary numeric reversal.

For the constructed root, all coefficients are <=8 or >=10. The reduced a_i are exactly the original palindrome K digits, independently of incoming carry. The first step grows (outer q=14), its result begins 1 and ends 4, and its second result is n_2=11K with width L+1 (K begins 50). Thus the first two physical clocks are GF.

The multiplication n_2=11K normalizes the symmetric adjacent-sum raw list of length L+1. Its exact folded pair-sum list, in outer-to-center order, is
P=(10,10) Q^m (8,8).
The two exterior sums are 10 from adjacent coefficient 5 with both incoming carries zero. Each block is the preceding port identity; the two actual terminal adjacent coefficients are 4, with carry zero, giving (8,8). The true center is even, with no fictitious column. In particular n_2 cannot be a palindrome (odd paired sum 11). As P is independent of all switches, all n_3 are numerically identical. The outer raw coefficient 10 forces G, n_3 begins 1 and ends 0, and the exact G quotient identity gives

K'=int(11 (20792)^m 8888 (20792)^m 11),
n_4=11 K'.

To see the K' formula, scan P from the units end: 10 gives reduced 1; a Q block gives reduced (2,0,7,9,2) because 11 sets carry, 9 passes, 7 clears, 9 passes, 11 sets. The central 8's clear carry. The palindrome Q on the other side gives the same ordered reduced block, not the reversal of its reduction. The genuine full reduced word has four 8's at the middle. K' has L+1 digits and begins 11, so n_4 has L+2 digits and the fourth clock is F. n_4 begins 1232 and ends 1321: the former follows by multiplying the leading K' interval [0.112079,0.112080)*10^(L+1) by 11, the latter by 11*9211 mod 10000=1321. Thus n_4 is nonpalindromic. This is an exact GFGF family, including every intermediate state.

Example m=1:
root U=90549504000090005, root V=90594504000009005.
Their time-2 values are 556044544446539555 and 556539544446044555.
The common time-3 value is 1111980188891980210; time-4 is 1232872177702871321.

## 3. Actual mixed-clock continuation, not a fixed calendar assumption

Let j=m-1>=0. At times 4 through 9 the common actual integer is the decimal concatenation A U^j B V^j C, using the following literal strings. U/V here are five-digit numerical stocks, not the initial switch labels.

t | A | U | B | V | C
--|--|--|--|--|--
4 | 12328 | 71428 | 721777028 | 71428 | 71321
5 | 24646 | 53846 | 542554156 | 53846 | 53642
6 | 49282 | 18682 | 194009402 | 18682 | 18284
7 | 97563 | 47363 | 398909893 | 47363 | 46578
8 | 18512 | 78373 | 7797819786 | 83737 | 83157
9 | 93651 | 52112 | 4677007764 | 21125 | 04738

Row 4 follows by ordinary adjacent-digit multiplication of K' (or block multiplication by 11 with true carries). For each step, reverse the full input, then add from the right: C+rev(A), V+rev(U) repeated j times, B+rev(B), U+rev(V) repeated j times, A+rev(C). The right-to-left outgoing block carry sequences are respectively (1,1,1,1,0), (1,1,1,1,0), (0,0,0,0,0), (0,0,0,0,1), (1,1,1,1,0); on each repeated stock the same carry is returned, so all j>=0, including j=0, follow. On step 7->8 before reblocking, the exact output is 185127 (83737)^j 797819786 (83737)^j 83157; use 7(83737)^j=(78373)^j7 to obtain row 8 and its correct new central length. Thus the following true calendar is FFFGF. All rows are nonpalindromic by A!=rev(C). Row 9 is a genuine later growth checkpoint, with palindromic quotient int(85137 (74647)^j 6979 0 9796 (74647)^j 73158). This quotient identity follows from multiplication by 11: the repeated-stock block arithmetic gives row 9, including its 04738 low cap. The two growth-return offsets are exactly h=2 then h=5. No arbitrary clock or width is selected.

## 4. Local safety across either next clock, not a global regeneration

At an interior Q=(11,9,7,9,11) block of an actual folded raw word, arbitrary incoming p,r give forward emitted (1+p,0,8,9,1), reverse-aligned emitted (1,9,8,0,1+r). A true flat step therefore has interior raw (9,16,9). A true growth step aligns the previous reflected index instead, giving (1,17,17,1) at the four internal positions. These identities require the block to lie in the genuine half, without crossing the actual center, and hold independently of outside carry choices. The original no-overflow-palindrome-has-no-carries lemma and overflow-palindrome-digit-sums lemma (only raw 0 or 11 allowed for growth palindrome) show that the Q witness protects the source and both next physical states, whether the next clocks are F or G. This is an explicit local idempotent erasure-to-safety transfer, not a perpetual witness.

**Remaining gap:** neither image marker has been shown to regenerate Q or any indefinitely protected weighted resource. The h=5 return does not regenerate the initial switch class. Diagnostic physical trajectory of m=100 showed declining period-five stock, with no same-cap/tile/center compressed recurrence in the inspected 399 clocks; this is not a proof of impossibility. A fixed finite root, e.g. m=1, remains only a candidate. Arbitrarily large m and exponentially many roots do not prove existence; the common tail is a single actual orbit per m. No finite-prefix claim is used as an all-time conclusion. No theorem of Lychrel existence is asserted.
