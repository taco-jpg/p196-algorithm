# Signed-debt reembedding and exact multiplier-100 roles

Status (2027-01-01): all-width paper derivation with new literal-integer regression; **recursive closure not established**. The earlier weighted-selector Lean receipt is in ROOT_RECEIPT.md. No new Lean verification claimed. Distinct from fixed multiplier 11 or variable-age F^a(n)=11n.

## 1. Remove the entire mixed debt by digit splitting, in two different reflections

Use the notation of README.md, B=10000, D=(D_1,...,D_k) palindromic over {6,8}, M=[99 | (990D_i+99) | 99], U=F²(M), T=F³(M), P=rev(T)/9. Brackets are decimal concatenation, interior blocks exactly four digits. P=[10D_1 | w_i | 989], w_i=1979D_i+D_(i+1)-8910 for i<k, w_k=1979D_k-8901.

I={i<k:D_i=8,D_(i+1)=6}, J={k+1-i:i∈I}={j≥2:D_(j-1)=6,D_j=8}. Define E=1000 Σ_(i∈I) B^(k-i), L=1000 Σ_(j∈J) B^(k-j). The old discrepancy is F(P)-T=9900L.

Define Q=P+2E-2000L and X=P+2E-200L. Every operation is digit-valid: at i∈I replace last digits 28 by 30 in w_i=6928. At j∈J, D_j=8, reduce the thousands digit 6 to 4 for Q, or the hundreds digit 9 to 7 for X. These act on disjoint digits even if i=j. Caps and true width 4k+6 are unchanged.

P,Q,X all start 1 and end 9. Literal signed reversal gives
rev(Q)-rev(P)=-7900L-2E,
rev(X)-rev(P)=-7900L-20E.
Consequently
F(Q)=T,
F(X)=T+1800L-18E,
F(10X)=F(X)+9X=T+9P=F(T)=F²(Q).

Thus the 8→6 debt is exactly transferred across the two shifted reflections, for arbitrarily many nonuniform transitions. No borrow across blocks or virtual padded width is used. The old unique C9 representative P need not be physical, but Q is a genuine same-next representative. The second representative X need not have the same-next image as Q; its shift 10X is physical.

## 2. A stronger joint solution: an exact age-3, multiplier-100 identity

Define y(6)=6237, y(8)=8613 and Y=[19 | y(D_i) | 998], width 4k+5. Then, for ALL palindromic D over {6,8},
F(Y)=F²(M)=U, F³(Y)=F(100Y)=F(T).

Proof of first equality: F(M)=V=[199|h_i|98], h_i=891D_i. Since D is palindromic, literal base-B expansion gives
F(V)=108900 B^k + 100 Σ (h_i+10 rev4(h_i)) B^(k-i)+1089,
F(Y)=108900 B^k + 100 Σ (10 y(D_i)+rev4(y(D_i))) B^(k-i)+1089.
The two block expressions coincide: 69696 for d=6 and 89298 for d=8.

For second equality let Z=10Y, also width 4k+6. In the same grouping as X, Z=[19D_1 | z_i | 980], where z_i=10 t(D_i)+D_(i+1) for i<k, z_k=10 t(D_k)+9, t(6)=237,t(8)=613. The digitwise difference Z-X is
prefix (0,9,0),
blocks (0,-c_i,0,c_(i+1)),
suffix (0,0,-9),
where c_i=min(D_(i-1),D_i), taking D_0=D_1 and D_(k+1)=D_k. Check by the four neighbor types: for D_i=6 the interior hundreds difference is -6 and units +6; for D_i=8 the hundreds difference is -6 iff preceding D=6, otherwise -8, and units +6 iff following D=6, otherwise +8. The palindromic D implies c_i=c_(k+2-i). Thus the difference, after omitting its first zero digit, is antisymmetric. Appending a terminal zero gives a truly antisymmetric signed digit vector of width 4k+7. Hence F(10Z)=F(10X), i.e. F(100Y)=F(T).

The full exact time-skew chain: F³(N)=F(M), F²(M)=F(Y), F³(Y)=F(100Y). The original N prefix and M,V,Y,U,T,100Y are nonpalindromic (M's first block starts d≤8 while reversed last block starts 9; V starts1 ends8; Y starts1 ends8; U starts1 ends9; T starts1 ends0; 100Y starts1 ends0). Therefore if the first-hit times exist,
h(N)=h(M)+2=h(Y)+3=h(100Y)+5.
Equivalently F^6(N)=F(100Y). This is not a cycle.

## 3. Two genuinely asymmetric outer-cap families (all interior lengths, including zero)

Broaden M(D) to arbitrary D∈{2,4,6,8}^k, not necessarily palindromic. Its exact first row is V=[199|h_i|98], h_i=99(10D_i-D_(k+1-i)); the raw block sum is h_i+9999, and the low cap supplies carry 1. Put beta_i=h_i+10 rev4(h_(k+1-i)). Then U=F²(M)=108900 B^k+100 Σ beta_i B^(k-i)+1089.

Two new families admit an exact Y=[19|y_i|998] with F(Y)=U and F³(Y)=F(100Y). Let A be any finite palindromic list over the indicated alphabet, possibly empty.

A-family: D=(2,A,6), A over {6,8}, y=(2046, y(A), 6765), inner y(6)=6237, y(8)=8613.
B-family: D=(6,A,4), A over {2,4}, y=(6501, y(A), 4686), inner y(2)=2574, y(4)=4950.

First equality: at every pair of blocks, 10 y_i+rev4(y_(k+1-i))=beta_i. The beta values for the two outer pairs are respectively (26136,74052) and (71874,47916). Inner beta values at d=2,4,6,8 are 30492,50094,69696,89298. These identities give F(Y)=U by the above base-B formula, including caps.

To check all carries for the next row, write beta_i=c_i B+r_i. Then U=[1089+c_1 | r_i+c_(i+1) for i<k | r_k+10 | 89] with each block padded to four digits. All r_i+c_(i+1), r_k+10 < B. In base-100 chunks, write U=[10,89+c_1,p_1,q_1,...,p_k,q_k,89], where p_i,q_i are the high/low two digits of the normalized four-digit block. Add actual reverse by reversing chunk order and each two-digit chunk, with ordinary carry. Exact T=F(U) has format
[109 | H | P_1 | Q_1 | ... | P_k | Q_k | 90]
(all chunks except 109 are two digits).

For A-family:
- beta outer (26136,74052): U high second chunk 91; p_1=61,q_1=36+c_2; p_k=40,q_k=62.
- Inner d∈{6,8}: p_i=109-2d, q_i=d+c_(i+1)-10; c_(i+1)=next d or outer 7.
- T H=17, P_1=65, P_k=56, Q_k=81. If m=|A|=0, Q_1=77. Otherwise with a=A_1=A_m, Q_1=73 (a=6) or 95 (a=8); Q_(k-1)=27 or 49 respectively. Every inner P_i=76 (d=6) or 32 (d=8). Between inner blocks d,e the Q_i=11(d+e-10)+1.
Carry verification: inner p pairs give raw 176 or132, carry1; their q-pair sums are at most 66+1, carry0. Outer p pairs 65 and56 do not carry. The first q paired with last inner is raw 72/94 plus1; the reversed one is 27/49 without carry. Empty A gives raw 77. The high second cap is 91+26=117 and low second cap62+19=81, giving leading109.

For B-family:
- beta outer (71874,47916): U high second chunk 96; p_1=18,q_1=74+c_2; p_k=79,q_k=26.
- Inner d∈{2,4}: c_i=d+1, p_i=4 if d=2 else 0; q_i=90+d+c_(i+1) with next c=d_next+1 or outer4.
- T H=59, P_1=16, P_k=60, Q_k=95. If m=0, Q_1=66. Otherwise with a=A_1=A_m, Q_1=46 (a=2) or68 (a=4); Q_(k-1)=74 or96 respectively. Every inner P_i=45 (d=2) or01 (d=4). Between inner blocks d,e the Q_i=11(d+e)+10.
Carry verification: inner q pairs raw 154,176,198 carry1; inner p raw 44 or0 plus1 do not carry. Outer p raw115 plus1 and160 carry1. First and last-inner q raw146/168 and173/195 (+1 on the latter) carry1; empty A raw165+1. High second cap96+62+1=159, low second26+69=95, giving leading109.

Now demonstrate the exact same-next property of T and 100Y, not just a numerical coincidence. For y_i digits (a_i,b_i,c'_i,d_i), regroup 100Y into
[19a_1 | L_1 | J_1 | ... | L_k | J_k | 98 | 00],
where L_i=10b_i+c'_i, J_i=10d_i+a_(i+1) (use a_(k+1)=9). Let L_(k+1)=98. Compare the digitwise difference of this row with T. Write its two-digit signed differences (l_i^H,l_i^L) for L_i versus H or Q_(i-1), and (j_i^H,j_i^L) for J_i versus P_i. In odd width 4k+7, antisymmetry is exactly:
l_i^H+l_(k+2-i)^H=0, j_i^H+j_(k+1-i)^H=0, l_i^L+j_(k+1-i)^L=0 (i≤k), plus prefix/suffix matching. All j_i^H=0.

For A-family outer L_1 diff=(-1,-3), L_(k+1) diff=(1,7); J_k low diff=3; J_1 low diff=a_2-5. Prefix diff=(0,9,-7), final chunk diff=(-9,0). If A nonempty, L_2 diff=(-5,0) or(-3,-4), L_k diff=(5,-1) or(3,-3), respectively for a=6/8; these cancel mirrored high and J low differences (J_(k-1) low diff=0 or4; J_1 low diff=1 or3). Empty A: L_2 diff=(0,-1), J_1 low diff=1. For adjacent inner types e,d, E=e+d-10, L_i high diff=2d-10-E, low diff=9-d-(E+1). The mirrored adjacent pair exchanges d,e, so high differences cancel; mirrored J low diff=e-(18-2d), cancelling L low. This covers every position including true center.

For B-family outer L_1 diff=(0,-9), L_(k+1) diff=(0,3); J_k low diff=9; J_1 low diff=a_2-6. Prefix diff=(0,9,-3), final diff=(-9,0). If A nonempty, L_2 diff=(1,1) or(3,-3), L_k diff=(-1,4) or(-3,2), respectively for a=2/4; J_(k-1) low diff=-1 or3 and J_1 low diff=-4 or-2. Empty A: L_2 diff=(0,2), J_1 low diff=-2. For adjacent inner types e,d, S=e+d, L_i high diff=2d+1-(S+1), low diff=9-d-S. Mirrored high differences cancel and mirrored J low diff=e-(9-2d) cancels L low. Thus all digit differences antisymmetric, and F(100Y)=F(T).

In BOTH asymmetric families, M,V,Y,U,T and 100Y are safe by the same literal cap checks in section 2. Hence h(M)=h(Y)+1=h(100Y)+3 if finite. This adds nonpalindromic outer roles not in the original C9 block grammar. The shifted seeds 100Y themselves have no proved return.

## 4. Exact joint reflected path solver

For two prescribed actual input rows V,S with widths e,e+j, 0<j<e, ask for Y of width e such that F(Y)=F(V) and F(10^j Y)=F(S). Within a fixed width, a same-next class is exactly the raw symmetric pair-sum word: if two such words differ, their first nonzero difference at the outermost differing pair is divisible by10 (by units congruence after stripping equal pairs), so has magnitude at least10; its reflected high coefficient dominates the sum of all lower differences, each bounded by18. Thus equality of the integers forces identical raw q.

In LSD indexing write u_i=V_i+V_(e-1-i), v_i=S_i+S_(e+j-1-i). The two equations require y_(e-1-i)=v_i (0≤i<j), y_i+y_(e-1-i)=u_i, and y_i+y_(e-1-j-i)=v_(i+j) for 0≤i≤e-1-j. The latter reflections compose to stride j. The j roots and alternating edges reach every digit position: starting at high root e-1-i, reflect to i, then to e-1-j-i, then to i+j, repeating as long as in range. Therefore the solution is unique if it exists; contradictions, digit bounds, center and leading width must all be checked. joint_shift.py implements this exact restricted selector, not an approximation. It independently recovers the explicit Y above. On six mixed palindromic samples and four asymmetric samples, searching row pairs through 60 clocks with gap <30 found the (1,3) joint solution but no later one. This is sample evidence, not an all-width exclusion or proof.

## 5. All-width obstruction to immediate reentry into the old interior-debt role

For the symmetric D family with k≥4, the first and last 10 digits and width mod4 of T depend only on finitely many boundary letters. cap_return.py starts from ALL these caps, and propagates exact low chunks plus both possible carries into the high chunk, with true width growth when its high chunk overflows. It is an overapproximation of all actual trajectories of these arbitrary widths, not a finite seed scan. For t=1,...,32, no reachable cap can be the image of any exact C9 representative, not merely the old N/M family. At t=1 the shifted role is present; t=2,...,32 no cap of the four original/shifted role images occurs.

Proof of broad C9 cap filter: any C9 source has a growth step. (If no growth at width d, 9n<10^d forces head1, rev(F(n)) starts9 forces units n=8, while units of 9n force F(n) starts2; n+rev(n)≥9*10^(d-1), contradiction.) Thus for target v width d+1, the candidate P=rev(v)/9 must have width d. Its leading 9 digits are exactly floor(int(reverse(last10(v)))/9), which must have nine digits; its last9 digits are uniquely fixed by 9P=rev(v) mod10^9, using inverse9. From these caps one computes possible 9-digit output caps for F(P) with the unknown high incoming bit, including growth. If neither equals v's 9-digit caps at the correct width mod4, no C9 preimage exists. The same obstruction applies to ANY digit-valid width-d preimage equal to this quotient in its leading and trailing nine digits (even with arbitrary defects in the interior). Thus an early new debt role must alter outer caps or change width; interior debt correction alone cannot close this specific macro. The finite 32-clock bound does NOT exclude a longer macro or a boundary-debt role, and is not an all-time result.

Next constructive obligation: find a joint selector from 100Y to a new arithmetic role with positive net skew and genuine parameter renewal (allow boundary-debt changes). Do not traverse the above equalities backwards and count them as descent. Do not identify exact multiplier identities at unrelated finite seeds as recursive closure. The exact asymmetric families and coupled shift constraints are useful inputs for a variable-rank symbolic transfer. No decimal Lychrel witness has been proved.
