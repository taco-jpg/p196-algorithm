# Saturated central high island: inverse genealogy, signed drainage, and two-front renewal bound

**Status: paper proof from original decimal arithmetic; exact executable controls, not Lean/kernel verified.** No proof of literal 196 nonpalindromicity or of original `no_finite_dfa_196`. No change to original arithmetic/checker. The newer FreeMiddleHighIsland, ActualDynamicStrip, SaturatedWireGapRigidity, SaturatedEndpointGrowth and MiddleReservePhaseBound commit IDs supplied in the handoff were not resolvable through GitHub (422); their hypotheses are used only as explicitly stated conditional inputs. The accessible original source is [FoldedCarryTransducer/Definitions.lean](../../../lean/P196/FoldedCarryTransducer/Definitions.lean) (Transition/nextState/emit/terminalExtra/terminalCenter). Unlike a centered-only renewal gate, the inverse below works at every physical position, including across the true center. No finite-width cutoff.

## 1. Exact arbitrary-position inverse gate

For a positive integer of width L, take units-first digits x_i and the *full* symmetric raw array p_i=x_i+x_(L-1-i), 0<=i<L. Actual carries k_0=0, k_(i+1)=floor((p_i+k_i)/10), normalized digits e_i=(p_i+k_i) mod 10. Let g=k_L in {0,1}; append e_L=1 iff g=1. Write F/G for g=0/1. The new full raw array is p'_i=e_i+e_(L+g-1-i). Restricting to ordinary half columns yields precisely the original emit with left port (l_i,h_i)=(k_i,k_(L-i)); the full array also handles the genuine odd center and terminalExtra.

**Inverse lemma.** If p' is identically 18 on an interval [a,b] of length r>=3, then the true source interval J=[a-g,b] exists and is either (A) identically 18 or (B) identically 9 with both carry wires 0 throughout J, including all ports. In case A on F all both-wire ports are 1; on G the low incoming port at a-1 and the reflected incoming port at b may be 0, while all other corresponding ports are 1. Thus do not claim matched-11 at both outer ports in case A on G.

Proof. A normalized digit 9 permits only (raw,incoming,outgoing)=(9,0,0),(8,1,0),(18,1,1). On an interval where BOTH normalized reflected digits are 9, a raw 8 switches low 1->0 and high (in the increasing folded coordinate) 0->1. If the next cell also has both digits 9, its low bit 0 requires raw 9 while its high bit 1 requires raw 18, impossible. The same obstruction holds if a preceding cell has both digits 9. Hence every length >=2 interval of both nines has uniform raw 9 with both wires 0 or raw 18 with both wires 1. For F apply this to [a,b]. For G neither output endpoint 0 nor L can have raw 18 (new leading digit 1). The reflected digit constraints give both nines on [a,b-1], length >=2. Extend to a-1 using the known high normalized digit e_(L-a)=9 and to b using e_b=9. In the raw-18 case an endpoint raw 8 would force the opposite carry to 0 against the known adjacent port 1; hence both extensions are 18. Their unobserved incoming ports need not be 1. In the raw-9 case the observed incoming bit 0 forces raw 9; the adjacent opposite port 0 forces the remaining incoming bit 0. This proves the full claim.

The proof is over full arrays, not assumed even rows. A type B interval crossing an odd source center is impossible (its center raw coefficient is even). For a type A continuation through g, a descendant pure-18 interval [a,b] inside a maximal source pure-18 run [A,B] obeys a>=A+g, b<=B. Thus width drains by at least g; for arbitrary tracked left/right fronts L_t,R_t, the two offsets a-L_t and R_t-b change by at least g-(L_(t+1)-L_t) and R_(t+1)-R_t respectively. A type B renewal is the only exception for intervals of length >=3. This is a signed timer, not a claim that the actual front speeds have been established.

**Literal genealogy.** Repeatedly apply the inverse lemma to a current pure-18 interval of length >=3, until first type B or time zero. On the actual 196 orbit p_0=[7,18,7], so type B must occur. Its exact ancestral interval length is r + the number of true G clocks back to and including the birth step. Arbitrarily long actual pure-18 intervals imply arbitrarily late, arbitrarily long actual matched-00 raw-9 renewals. This includes any moving-center contact; no virtual terminal is introduced.

## 2. Two-front renewal inequality (actual, only selected phases saturated)

Take ANY increasing sequence of true actual times t_j. At each selected time assume a tracked interval I_j=[L_j,R_j] of ordinary full-array positions (from the fixed units-side origin) containing at most M non-18 cells. Assume each immediate neighbor of I_j, if it exists in the full array, is non-18; the pure-nine flanks in the proposed free-phase saturated island imply this. This last requirement can instead be obtained by extending I_j to whole maximal 18 runs. It is a hypothesis, not an extraction from least kappa. Let P_j be the maximum length of a consecutive 18 run contained in I_j, or zero. Let H_j=t_(j+1)-t_j, D_j=max(|L_(j+1)-L_j|,|R_(j+1)-R_j|), and G_j=width(t_(j+1))-width(t_j), the actual number of G clocks. Define

    B_j = max(2, (2 H_j + 1) M + 2 D_j + 3 H_j).

Then for EVERY j:

    P_(j+1) <= max(B_j, P_j - G_j)
    |I_j| <= M + (M+1) P_j.

All intermediate phases may have extra mandatory lows, arbitrary carry-sign changes, kappa peaks, and non-saturated geometry. In particular no assumption that every clock is saturated.

Proof. Original arithmetic gives the elementary finite propagation fact: if [x-H,x+H] is true pure18 at time t, then x is pure18 at every time t..t+H. Indeed source q18 on [u,v] implies target q18 at least on [u+1,v-1] on F and [u+1,v] on G, because the required actual carry into each normalized 9 is forced by its preceding raw18. Induct; no analogous locality for q9 carry signs is assumed.

Take a run [a,b] of r=P_(j+1)>=3 and trace its unique inverse interval backward through the H_j clocks. Every ancestor has right end b and left end a minus the number of G clocks already crossed. If there is no renewal, at t_j the ancestor is an 18 interval of length r+G_j. If it intersects I_j, the non-18 immediate neighbors force it to lie wholly inside I_j, so r<=P_j-G_j. If disjoint, its length is at most D_j+H_j, since [a,b] lies inside I_(j+1) and its left end moved backward at most H_j.

If a renewal occurs at a source time s in [t_j,t_(j+1)), let J be the matched-00 nine ancestor there. Its length is at least r. The part of J outside I_j has at most 2D_j+H_j positions (left collar D_j+H_j, right collar D_j). Inside I_j, every x more than H_j away from the outside of I_j and more than H_j from every initial non18 cell has pure18 at s by finite propagation, contradiction to J being raw9. Hence |J intersect I_j| <= (2H_j+1)M+2H_j. Thus r<=B_j. Small runs r<=2 are already covered. Finally, M defects split I_j into at most M+1 runs. QED.

Iterating with nonuniform gaps gives the exact renewal envelope

    P_j <= max(P_0 - sum_{k<j}G_k,
               max_{i<j}(B_i - sum_{i<k<j}G_k)).

In particular, if the selected free-phase returns form ONE infinite chronological chain with H_j<=H, D_j<=D, then eventually

    |I_j| <= M + (M+1) max(2,(2H+1)M+2D+3H).

True G clocks are infinite: positive reverse-add strictly increases the integer. In fact no 18 consecutive F clocks are possible at any fixed width L: in every pair of steps at least one source has nonzero units digit (a zero units digit becomes the positive leading digit), so its reversal is >=10^(L-1). Each other step adds >=1; nine such pairs would exceed the width-L range. Thus drainage is a true temporal resource, not just an artificial stock count.

**Necessary new geometry obligation.** To apply to the claimed FreeMiddleHighIsland bound take M=1261K+198+K+colors(2K+1), if that handoff lemma is independently verified with the specified interval. Need one infinite chronological sequence with bounded H_j and bounded D_j for the *same* physical island, or an equivalent bound on the surviving renewal envelope. Cofinal finite rectangles with fixed-origin front increments are not by themselves this sequence: their initial widths may diverge. Nor do recurrent capacity saturation, kappa peak surplus, or minimal reserve alone prove bounded gaps or bounded displacement. Conversely if widths are unbounded on a chronological sequence, its replenishment envelope is unbounded, hence H_j or D_j must be unbounded (with M fixed). In any individual long renewal of size r one needs (2M+3)H_j+2D_j+M >= r. This localizes the remaining obstruction to actual long inter-return evolution or macroscopic front renewal, not an unbounded pure18 stock freely regenerating at uniformly local returns.

## 3. Individual internal defect packets

On a protected bi-infinite pure18 strip, write d_i=18-p_i, complement carries alpha_i=1-l_i, gamma_i=1-h_i, and complement normalized digits A_i=d_i+alpha_i-10alpha_(i+1), C_i=d_i+gamma_(i+1)-10gamma_i. These are 0..9. The exact original update is d'_i=A_i+C_(i-g). For a nonempty finitely supported defect packet with zero complement carries at infinity, write a=min supp(d), b=max supp(d). On F, a-1<=a'<=a and b<=b'<=b+1. On G, a'=a and b'=b+1 exactly. For example, at a, A_a=d_a mod10; if d_a=10, C_(a-1)=1 instead. The right edge is symmetric. Carries cannot travel through d=0 beyond the adjacent normalization cell. Hence every isolated nonzero packet persists, and its support span increases by at least every true G clock. There is no finite-span persistent or translating defect.

Stronger bounded-count obstruction: assume the entire packet remains isolated in an infinite 18 sea and |supp(d_t)|<=N at every clock. Let C=max(2,N,maximum initial internal zero-gap length), with the last quantity zero if none. Each internal zero gap in d' longer than C traces by the inverse gate to an interval of length r+g of d=0 or d=9 with matched complement-11. The second alternative is impossible since r>N. The first is an internal source gap: if all source support were on one side, the one-cell forward support bound would preclude one of the two output flanks. Thus max internal gap never exceeds C, and span<=N+(N-1)C. This contradicts infinitely many G, with quantitative budget G_total<=N+(N-1)C-initialSpan. A bounded-gap free-return bound on packet support supplies an all-clock bound N by the same finite propagation (provided the packet really remains isolated from both fronts and the moving center). This is conditional on protected defect extraction; it is not valid to treat a defect near a changing front as an independent packet.

## 4. Actual cut charges, including G delay and mod11

At a valid ordinary cut c>=1 let S=sum_{i<c} p_i, U=sum_{i<c}(-1)^i p_i, l=k_c, h=k_(L-c), B=e_(L-c), w=(-1)^(c-1). Here B is the original preceding reflected digit, not a freely chosen delay. Direct telescoping of the original two carry wires yields

    S' = 2S + h-l-g B                        (mod 9)
    U' = 2U + w(l+h)                         (mod 11), F
    U' = w(l-h+B)                            (mod 11), G.

Thus D=S-n (mod9) evolves as 2D+h-l on true stock cuts (B in {0,9}), since actual n doubles mod9. Moving a cut within a pure stock of raw9 or18 does not change D. For two such cuts E=D_R-D_L obeys E'=2E+(h_R-l_R)-(h_L-l_L); the free opposite signs 01->10 give -2, the opposite orientation gives +2, including any true G flips. At two matched18 cuts E'=2E. The alternating *deficit* charge V=sum_{i=cL}^{cR-1}(-1)^i(18-p_i) doubles on F and resets to 0 mod11 on G between protected pure18 cuts. This follows by subtracting the two U identities and the alternating 18 baseline. Shifting within pure18 leaves V unchanged. These are necessary actual charges, not sufficient reachability constraints. In particular an isolated packet with nonzero mod9 charge cannot vanish even without the stronger support argument. At odd literal width the full integer mod11 is sum of signed ordinary raw coefficients plus the true center digit with its sign; at even width use the actual signed digit differences (raw coefficients alone do not encode it). Literal 196 reaches 7436 at t=3, hence stays divisible by 11; its mod9 doubles from 7. No replacement of actual parity, center, residue, or carry ports by synthetic choices.

## Verification and remaining gap

The inverse proof, drainage envelope, and packet lemma are arithmetic paper proofs. A deterministic independent Python control used the literal integer reverse-and-add on 15,575 steps (9,014 F, 6,561 G), checked both cut charge equations at every ordinary cut, and checked 5,205 long-run inverse instances including 197 actual matched-00 renewals in the tested off-seed/control orbits. These counts are not exhaustive or a proof of the actual-orbit bridge. No Lean 4.19 executable was available locally, so no strict replay or kernel receipt is claimed. No original declarations edited, no new axioms. The outstanding step is to extract the bounded surviving renewal envelope from actual saturation/least-kappa geometry, or prove safe termination of unbounded-gap/front-renewal alternatives. Neither the literal Lychrel theorem nor the original all-N DFA impossibility follows yet.
