# Run27: all-calendar cross-stock transport and the first contact obligation

Status: analytic lemmas and exact original-integer regression, not a decimal Lychrel existence proof. No forward reset is claimed. The source is the existing Run27 accepted P U^k V word, not a new cap scan. The Lean companions are source-only drafts: Lean 4.19.0 and lean4checker were unavailable here. The explicit arbitrary-k initial word instantiation and the sharpened head-slack argument below are paper proofs, not verified Lean theorems.

## 1. Exact physical transport

For a positive integer of true width L, write q_i=d_i+d_{L-1-i} in LSD order. Let gamma_i be the outgoing carry of the original addition at i, with gamma_{-1}=0, and beta_i=gamma_{L-1-i}, with beta_L=0. Both are bits. The actual output digit is q_i+gamma_{i-1}-10 gamma_i. The output has width L (F) or L+1 (G), with a leading 1 appended exactly in G. Thus at interior i, with the *actual* new reflection center,

    F: q'_i = 2q_i + gamma_{i-1}+beta_{i+1}-10(gamma_i+beta_i)
    G: q'_i = q_i+q_{i-1}+gamma_{i-1}+beta_i-10(gamma_i+beta_{i-1}), 0<i<L.

These are the existing original-number physical equations, not a substitute recurrence. In particular, the G formula uses the shifted true center.

Suppose q=x on [a,b), 0<=a<b<=L. The outgoing gamma and beta are each constant on this stock: x<=8 forces 0, x>=10 forces 1, x=9 retains the respective incoming carry. Write these constant bits u,v. Substitution gives the following guaranteed surviving homogeneous cores:

    F: [a+1,b-1) has value 2x-9(u+v).
    G: [a+1,b)   has value 2x-9(u+v).

Empty intervals assert nothing. This describes a guaranteed core, not the maximal homogeneous run. Equal new cells outside the core may occur.

For x in C={2,4,8,10,14,16}, the update is A(x)=2x-18 floor(x/10), the six-cycle 4->8->16->14->10->2->4. If y=18-x, A(x)+A(y)=18. For x in Z={0,9,18}, the new value is again in Z; 0 and 18 are absorbing on the surviving core. Consequently complementary C-stocks certify safety on *every* physical calendar while both survive: one value exceeds 9, and neither value is 0 or 11. The exact original palindrome-predecessor characterization in FoldedDecimal.BadWord therefore rules out a palindromic successor. The Lean draft connects this to the canonical original orbit through representation_next, iterPairs_representation, and representedBy_next_not_palindrome, rather than treating symbolic safety as an assumption.

## 2. Instantiate the existing Run27 word for every k>=1

Use the published P,U,V labels verbatim. Let h=20+4k, s=2h+4, u=s+1, L=3s-2=130+24k. Let a be the first coordinates of P U^k V, followed by 7, followed by the reversed second coordinates. Let p=a ++ [4,14,4] ++ reverse(a). In the polynomial encoding q=(1+X^u)p.

The length of a is 2h+1, p is symmetric of length 4h+5, and the full q is symmetric of length L. On the first half, the overlap after a,[4,14,4,b_0] is a_i+b_{i+1}, where b_h=7. The overlap blocks are exactly

    P: [14,10,5,14,13,13,13]
    U: [14,4,14,13] repeated k times
    V: [14,5,7,14,12,14,14,14,13,13,14,13,17].

Thus every cell is in 0..18, q_0=10 and q_3=3. L is even, so no self-paired center digit condition is omitted. Every q is physically realizable: for each low-half cell choose d_i=min(9,q_i), d_{L-1-i}=q_i-d_i. This gives canonical leading 1, units 9. The initial integer cannot be palindromic since q_3 is odd. This realization is not a claim that the chosen representative has the signed factorization. The argument applies to every original-width realization of the same q (including the existing signed representatives), without replacing a state during its forward orbit.

The three stocks each have length 4k, with half-open endpoints

    A1=7,      B1=7+4k,       W1=(4,4,4,4)^k
    A2=34+4k,  B2=34+8k,      W2=(10,0,10,9)^k
    A3=52+8k,  B3=52+12k,     W3=(14,4,14,13)^k.

Here A3 is on the overlap and B3 is 13 columns before the old half-width cut. The cell immediately after W2 is 10, so the 9s of W2 are forced to have outgoing carry 1 in both directions, including at the seam. The outgoing carries in each stock therefore agree across reflection. On an interior G cell put r_i=q_i-9 gamma_i; its output is r_i+r_{i-1}. The effective blocks are respectively (4,4,4,4), (1,0,1,0), (5,4,5,4). The first clock is necessarily G because both outer sums are 10; the actual result has leading 1 and units 0 and is nonpalindromic. Its new stocks on [A_j+1,B_j) have values 8,1,9. Its outer q is 1, hence the second clock is F. At index h+1 the first-G raw value is 10: the old neighboring 7 and 3 both force zero carries, in both orientations. This certifies second-clock safety by the F criterion. After the second clock the first two stock values are 16,2, and the third is neutral (in Z).

Write t for actual clock count, f_t for the number of F clocks, g_t=t-f_t, and L_t=L+g_t. Induction using Section 1 shows that, whenever t>=1 and t+f_t<4k, all three surviving cores have endpoints [A_j+t,B_j-f_t). For t>=2 the first two have complementary C values, and the third is uniformly in Z. This proves safety of all successors while the cores survive. The width, reflection, carry, and actual original integer at each transition are those of the canonical addition, with no artificial padding or calendar choice.

The existing DecimalWidthGrowth lower potential p has values p(1)=4, p(2)=3, p(3..5)=2, p(6..10)=1, and p(11..18)=0. Its exact inequality is p(q'_0)+1 <= p(q_0)+4*growth. Since q_0=10, t<=4g_t+1. Also the first G gives f_t<=t-1 for t>=1. Thus for t<=2k we have t+f_t<4k; and independently 7t+1<16k suffices since t+f_t=2t-g_t <=(7t+1)/4. The actual orbit, including the seed, is consequently nonpalindromic through time

    H(k)=1+max(2k, floor((16k-2)/7)).

This is an all-k finite safe epoch, not a finite seed with all-time safety.

## 3. Necessary multiplicative return bound

Suppose an actual later q equals the Run27 target q_(k+d), d>0. Its true width forces g_t=24d. The same argument covers same-next aliases: the target next integer has leading 1 and units 0 and width L_target+1, so a width-preserving predecessor of width L_target+1 is impossible (its outer raw value is positive and below 10, hence its output units digit is positive). A shorter predecessor must have width L_target, and the existing same-width step equality theorem identifies the raw tape.

If t+f_t<4k, the surviving third stock contains the neutral cell at A3+t. Since t>=24d>=8d, this cell lies in the target third stock [A3+8d,B3+12d): indeed A3+t<B3-f_t<=B3. But every target W3 symbol is in {4,13,14}, none neutral. Contradiction. Therefore

    t+f_t >= 4k,    g_t=24d,    t<=96d+1,
    4k <= 2t-g_t <= 168d+2,
    k <= 42d.

A sharper paper bound uses the actual initial head prefix 10->1->2->4. Directly, the first G has q'_0=1,q'_1=1,q'_2=4, and the next F has q''_0=q''_1=2. The third clock is F and gives head 4. The fourth F gives head 8 or 9. If the next clock grows, the old head must be 9 and the new head 10: the lower-potential inequality has slack 3. Otherwise that F gives head 16..18; the subsequent G gives head 7..9 and the lower-potential inequality has slack 2. Thus a return (t>=24) includes at least two units of slack. Both initial and target heads are 10, so telescoping gives t+2<=4g_t=96d. In particular

    4k <= 168d-4,    k+1 <= 42d.

The target k' must satisfy k' >= k+ceil((k+1)/42). This strengthens the previously reported necessary 2k+1<=108d bound for this specific target. It is not a sufficient condition or an obstruction to arbitrary multiplicative growth. In particular, the original three cores cannot survive intact through a reset. The obligation is a new stock generated at or after physical contact.

## 4. Exact cross-packet current balance (constructive direction)

For any physical interior cell set

    J_F(i)=gamma_i-beta_{i+1},    m_F(i)=gamma_i+beta_i
    J_G(i)=q_i+gamma_i-beta_i,    m_G(i)=gamma_i+beta_{i-1}.

Both original transitions obey the exact signed balance

    q'_i-2q_i+9m(i)=J(i-1)-J(i).

Summation over any actual interior interval I=[a,b), with 0<a<=b<=L, gives

    S'_I = 2 S_I - 9 M_I + J(a-1)-J(b-1).

For moving packet boundaries, add the actual entering and subtract the actual exiting output mass. There is no freely chosen current: both gamma and beta must be computed from the original carry recursion. This is an exact cross-packet transport equation, not a cyclic-modulus approximation. Equal boundary currents imply S'_I congruent 2 S_I mod 9.

The cyclic W1,W2,W3 masses are 16,29,45. The third mass is zero mod 9; moreover every even closed paired-label period satisfying a_i+b_i=9+9e_i+lambda(-1)^i has overlap mass divisible by 9, since sum(a_i+b_{i+1})=sum(a_i+b_i). Thus simply changing amplitudes within the same paired-total grammar cannot protect the third stock by a nonzero cyclic mass mod 9.

There is a more precise pointwise criterion. With w_i=a_i+b_{i+1}, substitute the paired-total identity into the physical G equation, reducing modulo 9:

    w'_i = (a_{i-1}+a_i+gamma_{i-1}-beta_{i-1})
          -(a_i+a_{i+1}+gamma_i-beta_i)   (mod 9).

Nonconstant adjusted stock produces a nonneutral cell mod 9 at its discrete gradient. Constant a with symmetric carries, as in the original U, collapses. A possible new pump must use a nonconstant adjusted stock, a different calendar, or an actual interface current. The formula alone does not construct such a pump.

## 5. Rigidity of the displayed U path with fixed physical bits

For the original U-cycle J->J, write the three G states as (raw,left-bit,right-bit). The two possible displayed high raw choices at j=2 have the indicated bit pairs. The local state data are:

    j   hi          lo          overlap     A B e    normalization bits
    0   (4,0,0)     (18,1,1)    (4,0,0)      4 10 0   (0,1,0,1)
    1   (0,0,0)     (0,0,0)     (18,1,1)     4  9 1   (0,1,0,1)
    2   (4,0,0)     (9,1,0)     (14,1,1)     4 10 0   (0,1,0,0)
        or (13,1,1)
    3   (0,0,0)     (10,1,1)    (9,1,0)      4  0 0   (0,0,0,1)
    4   (4,0,0)     (18,1,1)    (4,0,0)      4 10 0   (0,1,0,1).

This is the existing accepted path, not a new cap search. The exact G transition from (p,a,b) to (r,c,d) reading v is r+a+p+d=v+10(b+c). Hold the three carry schedules, all four normalization bits, and the paired totals fixed. Perturb the high raw state by delta_j, the reversed low state by ell_j, and the overlap by omega_j. With fixed entrance state and previous label, the transition equations give

    Delta A_j=delta_(j-1)+delta_j, Delta B_j=-Delta A_j,
    ell_j=-delta_j,
    omega_j=delta_(j-1)-delta_j.

The overlap identity follows because it reads A_(j-1)+B_j. The raw-state bounds force the perturbation to vanish for arbitrarily many repeated displayed cycles, without assuming the intermediate J raw values remain fixed:
* j=1 mod 4: both high and low raw values start at 0, so delta_j=0.
* j=2 mod 4: low raw 9 with left bit 1 requires 9-delta_j>=9, so delta_j<=0.
* j=3 mod 4: high raw 0 gives delta_j>=0; overlap raw 9 with left bit 1 gives delta_(j-1)>=delta_j. Both vanish.
* j=0 mod 4 after the entrance: low raw 18 forces delta_j>=0. The previous normalization forward bit is 0 and the target bit is 1 on B_j=10-delta_j, so B_j>=10 and delta_j<=0.

Hence no nontrivial fixed-carry amplitude deformation of these U paths exists. This does not rule out different carry schedules or paired totals. It narrows the constructive obligation to genuine changes of the physical ports, not repeating a fixed-bit amplitude scan.

## 6. Evidence and outstanding obligation

The original-integer regression was executed for k=1,4,64, with 3,10,155 safe successors respectively through the guaranteed stock-core horizon; analytic guarantees are 3,9,147. The regression also checked 265,257 exact interior-cell flux equations on these same actual original-integer transitions (461, 2,265, and 262,531 respectively). The committed checker was read back and rerun successfully. These are structural regressions only. The Lean source drafts are Run27CrossStock.lean (physical interval transport, inductive survival, original numeric safety adapter, and weaker rank budget) and Run27StockFlux.lean (physical current identities and algebraic obligations). Neither was compiled. The explicit Run27 word and sharper head slack remain paper proofs. Serotine authenticated status was available but joining the agent workspace returned AGENT_LIMIT; no agent slot was taken.

The remaining task is an actual contact-to-reset construction respecting g=24d, 4k<=t+f, t+2<=96d, and generating all target stocks with the correct width, caps, center, and carries. In particular it must keep the original orbit safe after the complementary-core certificate expires. No same-next substitution, arbitrary current assignment, or family of increasingly long finite safe prefixes can establish the required all-time existence.
