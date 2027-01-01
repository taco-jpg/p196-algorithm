# Arbitrary-payload adjacent-width coalescence, signed carry potential, and refractory clocks

2027-01-01. Independent of the native #964 single-cap recursion. **Paper proof / unverified Lean draft only; P196 existence remains open.** Current main's `lean/P196/Foundations/LychrelDigitSums.lean` defines `Lychrel196.step` with ordinary reversal and already contains `same_width_step_eq_iff_pair_sums` (lines 3833ff at blob 8a865176625283648a8a20dd2411ed77670eb0a2). Toolchain read from `lean/lean-toolchain`: 4.19.0. Issue #964 was not accessible through the connector (404); the supplied checkpoint is the intake for that specific lane. No existing same-width result is claimed as new.

## 1. Exact adjacent-width characterization

Let f(n)=n+rev(n) for positive n, with true decimal widths. If f(n)=f(m), widths differ by at most one: f(n) is at least 10^(L-1)+1 and strictly below 2*10^L at width L. For adjacent widths L,L+1, write q_i (0<=i<L) and p_i (0<=i<=L) for reflected digit pair sums, indexed from the units side. Both are symmetric, bounded 0..18, and their true odd centers are even. Extend q_L=0. Write c_i,d_i for the respective actual addition carries entering column i; extend c_(L+1)=0. The common output has length L+1 with leading digit 1, so c_0=d_0=0, c_L=1, d_(L+1)=0. At top column p_L+d_L=1, hence p_L=p_0=1 and d_L=0. The common units digit is 1, and q_0 is 1 or 11; q_0=1 cannot cause growth, since q_(L-1)=1 and the carry into it is at most 1. Thus q_0=q_(L-1)=11, and the longer representative starts with 1 and ends with 0.

Define e_i=c_i-d_i. Then e_i in {-1,0,1}, e_0=e_(L+1)=0, e_1=e_L=1, and
    p_i-q_i=e_i-10e_(i+1).
Set S_0=0 and S_j=sum_{i=1}^j (e_i-e_(L+1-i)) for 0<=j<=L. Symmetry of q and p gives
    p_(i+1)-p_i=e_(L-1-i)-e_i+10(e_(i+1)-e_(L-i)).
Summing yields the exact identities
    p_j=9 S_j+e_j+e_(L-j)                 (0<=j<=L),
    q_j=9 S_j+e_(L-j)+10e_(j+1)          (0<=j<L).
Since 0<=p_j<=18 and |e|<=1, necessarily S_j belongs to {0,1,2}. For the shorter word put a=e_(j+1), b=e_(L-j). Then 0<=S_j+a-b<=2 and 0<=9S_j+b+10a<=18. The complete elementary arithmetic possibilities are:
    S=0 : (a,b)=(0,0),(1,-1),(1,0),(1,1); q in {0,9,10,11}
    S=1 : (a,b)=(0,-1),(0,0),(0,1); q in {8,9,10}
    S=2 : (a,b)=(-1,-1),(-1,0),(-1,1),(0,0); q in {7,8,9,18}.
Thus q in {0,7,8,9,10,11,18} and p in {0,1,2,7,8,9,10,11,16,17,18}. This is unrestricted in width, packet count, payload variation and choice of representative.

Converse: choose ANY signed sequence e_0,...,e_(L+1) with the indicated bounds and four endpoints, and define S,p,q by these formulae. Require each p,q entry to be 0..18 and each true odd center to be even. These are sufficient. Indeed S_(L-j)=S_j by antisymmetry of its increments, so p is symmetric; using S_(j+1)-S_j=e_(j+1)-e_(L-j) proves q symmetric. Also p_0=p_L=1, q_0=q_(L-1)=11. Split each reflected sum into two digits 0..9; at the true center use half its even sum. The shorter outer pair can be (9,2), the longer (1,0), ensuring both actual widths. The identity p_i-q_i=e_i-10e_(i+1) holds by definition also at i=L (q_L=0). Its weighted sum at 10 telescopes to e_0-10^(L+1)e_(L+1)=0. Hence actual ordinary f values agree. No independently guessed carry tape is required for this converse: realizable digit words and exact numerical equality determine the physical carries. This is an exact parameterization, not an invariant under f.

## 2. Staggered-time refractory theorem

Let Y=f(n)=f(m) be any adjacent-width common output. It starts and ends with 1. Its second least significant digit equals p_1 because p_0=1, so there is no units carry in the longer addition. Its second most significant digit equals p_1+d_(L-1), because d_L=0. On the shorter addition the same digit equals 1+c_(L-1), hence is 1 or 2. Consequently p_1<=2 and the sum of Y's second reflected pair is at most 4. (Width three is included: the second pair is then the center counted twice.)

Write Y_j=f^j(Y). The head/tail of Y_0 are 1,1; the head/tail of Y_1 are 2,2, since the next inner column sum is <=4 and cannot produce a carry into the leading column. Y_2 has head 4 or 5, tail 4. Y_3 either has no growth, with head >=8 and tail >=8, or grows with head 1 and tail 9; the latter can occur only from head 5, tail 4 and a carry into the top. No Y_j for j=0,1,2,3 can be either representative of an adjacent-width equality: the shorter representative must have head+tail=11, and the longer must have head=1,tail=0. At Y_4 the only possible alias role is longer, from the Y_3=(1,...,9) growth case. In the other case Y_3 has outer sum 16..18, so Y_4 begins 1 and ends 6..8, also excluded. Thus any two adjacent-width alias source clocks on an actual orbit are at least five original clocks apart; equality forces the second source to be the longer representative. This does not imply that an alias actually exists at that fifth clock.

## 3. Arbitrarily many independently selected exact coalescent packets

Two explicit modules, in ascending digit-column order:
    q_A=(11,9,7,7,9,11), p_A=(1,0,18,16,18,0,1)
    q_B=(11,10,8,8,10,11), p_B=(1,1,9,18,9,1,1).
Direct evaluation yields Y_A=1197801 and Y_B=1208911. Both are nonpalindromes, as are their next actual ordinary values 2285712 and 2406932. All four raw vectors are admissible, and their common outputs follow by direct polynomial evaluation.

Choose any finite offsets 0=a_0<...<a_k=D with neighboring gaps >=7, reflection a_j+a_(k-j)=D, and independent choices t_j in {A,B} subject only to t_j=t_(k-j). Set Q(z)=sum z^a_j q_tj(z), P(z)=sum z^a_j p_tj(z). Their respective true widths are L=D+6 and L+1. Supports are disjoint within each polynomial, and the mirror relation makes Q and P symmetric. For an odd true width the central coefficient is zero unless a self-mirrored packet occupies it, in which case it is the even p-center (16 or 18). Both outer sums have the required values (11,1). Actual representatives exist by independent digit splitting; choose shorter outer digits 9 and 2, longer outer digits 1 and 0, so neither source is a palindrome.

P(10)=Q(10) is the exact same-next identity. The output is the literal concatenation (with zero gaps) of seven-digit Y_A/Y_B packets. Since the two outer copies agree as words but each is not internally palindromic, their comparison under true global reflection proves the entire output nonpalindromic. With width D+7, global reversal reverses each packet and exchanges mirror locations. The next output is therefore the disjoint sum of the seven-digit f(Y_A)/f(Y_B) packets, and is again globally nonpalindromic. Every stated width and center is actual, and independence is arbitrary in packet count and separation. This is a rank-changing family of exact safe same-next aliases, not a recurrent family.

## 4. Actual forward obstruction and remaining closure

For arbitrary separated mirror-paired packets of common width w and fixed offsets, the physical formula (when no overlaps occur) is N=sum 10^a_j v_j, f(N)=sum 10^a_j (v_j+R_w(v_j)), where R_w is padded reversal and the outer packet has true width w. The next common width is fixed by the global leading packet, not independently by each internal payload. If the outer packet grows by one, every inner packet is now reflected in a slot of width w+1, even when its own unpadded width did not grow. The ability to replace a packet by a same-next representative does not license replacing an actual state without proving the full-number equality at the appropriate clock. Fixed finite offsets cannot keep genuinely growing packets forever disjoint; permanent separated fixed-slot evolution bounds all packets and hence N, while f(N)>N for N>0.

Therefore a construction must supply a forward return on the signed sequence/packet family, with physical overlap and new offsets, and prove every intervening actual clock safe. Section 2 additionally excludes short immediate role switches. No such return, first-hit selector, or existence proof was obtained. The #964 hypothesis B+rev_p(B)=10^p-1 also forces p even (odd center would require twice a digit to equal 9), but the direct cap iteration remains native-owned.

## 5. Verification status

The proofs above are elementary integer/carry arguments, not Lean-accepted endpoints. Local runtime has no Lean/lake/elan; official toolchain download failed DNS, so no compiler or axiom-audit claim. A separate Std arithmetic-only draft is supplied for the local signed-potential bounds. It intentionally does not claim the original digit bridge or all-time recurrence. No task-slot changes, scheduled work, or paid execution requested.