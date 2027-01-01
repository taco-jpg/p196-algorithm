# BBBD high birth: nonlinear exact arbitrary-time contact selection

2027-01-01 Pacific. Original decimal reverse-and-add only. Paper proof and executed direct integer audit, not Lean-kernel verified and not an existence proof. Parent: ../opp9-bbbd-double-return-20270101/README.md (blob 0c2c4eb9fcbb249072b03fa9a9b5672084dd45dd). Recovered original head-budget source and recovery.py on main. This is a nonlinear contact pivot, not a bounded cap scan.

## Physical birth

Ordinary folded q_i are exterior-to-center pair sums; c is the raw twice-middle-digit coefficient or None on even width. A_i=q_i+l_i-10l_(i+1), B_i=q_i+h_(i+1)-10h_i, l_0=0, h_0=g. Output is A_i+B_i on F and A_i+B_(i-1) on G (B_(-1)=1), with the original true terminal equations.

For M>=12 take the concrete even folded initial family P2 ++ 9^M ++ R:

    P2=(17,1,3,3,8,4,9,0,8,6,2,7,9,14,9)
    R=(4,9,11).

Realize each pair x by high=max(0,x-9) and low=x-high, concatenate high digits then reversed low digits. Leading8, trailing9, so positive and nonpalindromic. The parent's two BBBD returns give O22 ++ 9^(M+1) ++ R, even, with last O22 coefficient6 and first R coefficient4. The gap ports become00; actual next G emits15 at the first nine and18 at every subsequent nine. At clock19 the exact word is

    L0 ++ 18^M ++ R0 ; c0=4
    L0=(8,9,4,6,11,12,13,9,8,10,9,17,4,4,17,16,11,8,15)
    R0=(13,14,1).

The executed minimal M=12 source checks a full-port insertion loop at cut21 on each of the 19 clocks. During the first18 clocks this preserves the opposite ports and emitted9. During the final G matched00 emits18 and the pending digit9 is preserved. Inserting additional copies therefore proves the identity for every M>=12, with the actual head and center unchanged. This is an arbitrary-parameter identity.

## Exact arbitrary-clock two-boundary evolution

For an ordinary internal maximal stock L ++ 18^k ++ R (k>=2, L,R nonempty, last L and first R non18), put a=|L|, b=a+k. The carries at interior cuts are both1. Define actual erosion bits

    eL = [g=1 or l_a=0]
    eR = [g=0 and h_b=0].

On F the first18 has digits 8+l_a and9; the last has9 and8+h_b. Interior cells stay18. On G the first18 necessarily loses: its predecessor, non18 with incoming high carry1, can emit high9 only if its coefficient is8, but then l_a=0 and the first18 emits low8. All remaining stock cells stay18 because they read a preceding stock high9. Thus the surviving stock has length k-eL-eR, if positive.

No adjacent cell extends a surviving stock. When its left boundary is lost, the lost cell is non18 and separates any new stock. Otherwise F retained it with l_a=1; the preceding non18 would need high9, hence coefficient8, contradicting l_a=1. Similarly if F retains the right boundary, h_b=1; the following non18 would need low9 with low inlet1, hence coefficient8, contradicting h_b=1. On G the following non18 would again need coefficient8 to emit low9, but then h_b=0 and the last stock high digit is8, not9. This also excludes an adjacent new18 on G. The proof concerns the connected surviving block; unrelated new stocks remain possible.

For k-eL-eR>=1 the output is exactly L' ++ 18^(k-eL-eR) ++ R', with L',R',true c',g independent of k. Indeed interior18 is a full spatial loop (l,h,d)=(1,1,9 on G), preserving output18. Compute on L ++ 18^3 ++ R, trim exactly the surviving central stock, and use the resulting two flanks. Insertion/deletion of surplus interior loop cells preserves both boundary computations, including k=2 with positive survivor. No artificial clock or center is imposed. Length changes are exactly eL and eR+delta respectively, where delta=1 iff odd input width grows. Both flanks therefore have nondecreasing length. This is a constructive separated recurrence for arbitrarily long, evolving words.

## Arbitrary-time contact theorem

Starting from L0,R0,c0, recursively compute L_t,R_t,c_t using the three-sentinel rule. Set D_0=0 and D_(t+1)=D_t+eL_t+eR_t. The auxiliary recurrence uses finite words of unbounded permitted length; it is not asserted to be one fixed finite-seed orbit. It is well-defined indefinitely: each sentinel word has positive leading coefficient, legal ordinary coefficients and true center, and the erosion theorem gives a surviving maximal stock. Since the head and calendar are unaffected by the insertion, the actual head recurrence bounds any run of flats by four clocks (four doublings force the next G). With G_t the auxiliary growth count,

    floor(t/5) <= G_t <= D_t <= 2t-G_t.

Thus D_t is unbounded.

**For every t with D_t>D_(t-1) and M=D_t+1>=12, choose the concrete original seed P2 ++ 9^M ++ R. After the 19-clock birth its exact trajectory through time t is**

    q_s=L_s ++ 18^(M-D_s) ++ R_s ; c_s (0<=s<=t).

Proof: s<t has stock length >=2, and the next length is positive. Apply the two-boundary identity inductively, including the last step from length2 or3 to length1. At t it has exactly one inherited18, its first one-cell contact. The contact input L_t ++ (18) ++ R_t, c_t is generated by a deterministic nonlinear formula, with no independent choice of F/G. Infinitely many distinct arbitrarily late contact times are available, each with a concrete finite initial decimal integer. Contact is at original clock19+t.

Safety through contact and one extra true step: an ordinary raw coefficient18 rules out a palindrome on the next F or G. For F palindrome implies A_i=B_i for every ordinary column, hence l_i=h_(i+1), l_(i+1)=h_i (carry differences at most1), so from l_0=h_0=0 all ordinary coefficients <=9. For G palindrome requires A_0=1, hence q_0=11, and A_i=B_(i-1). Inductively q_(i-1)=11h_(i-1), l_i=h_(i-1) implies B_(i-1)=h_(i-1)+h_i, hence q_i=10l_(i+1)+h_i. The high carry equation forces h_i=l_(i+1) (the other terms sum to at most2), giving q_i=11h_i. All ordinary coefficients would be0 or11. Both cases contradict18. The initial birth is safe by the parent's opposite gap and the final matched00 input containing ordinary18; the concrete initial integer is nonpalindromic. This proves arbitrary-time safety of these selected finite trajectories, not one infinite safe orbit.

**Independent charge law.** Let Q_L=sum L mod9; Q_R=sum R plus actual middle digit mod9. At a cut inside the inherited18 block l=h=1 and the pending high digit on G is9. Summing both emitted digit streams to this cut telescopes carries: F gives 2Q_L mod9; G gives 2Q_L-9 mod9, because the shift adds 1-B_last and h_0=1 cancels the extra1. Moving the cut into the surviving18 block does not change mod9 (each18 is neutral). Thus Q_L doubles. Total physical digit sum doubles mod9, so Q_R doubles too. At birth Q_L=2 and Q_R=3. For every separated recurrence time and each selected contact,

    Q_L=2^(t+1) mod9, Q_R=3*2^t mod9.

Both remain nonzero, even at arbitrarily late selected contacts. This rules out absorption of either flank into exclusively neutral coefficients (including the actual middle digit in the right charge). These exact charge constraints must be preserved in any contact-to-renewal synthesis that does not transfer charge across its cut.

## Consequences and executed verification

Any fixed-time next macro is insufficient to renew the entire high reserve family to the original P2 or P15 nine-stock family (both contain no ordinary18): at time t at least M-2t+G_t old18 cells survive whenever that bound is positive. Returning to either family therefore requires time growing at least linearly in M. This does not exclude another independent stock birth or an actual width-dependent extinction/rebirth.

Executed python3 contact.py:

    BIRTH as in section1
    CONTACT_PASS 98 9893 post-contact checks 98 max Opp9 at/after contact 3 4 last (180, 111)

98 concrete original integers: 1862 birth transitions, 9893 pre-contact transitions, 98 additional post-contact steps, checked against the original integer n+reverse(n) and exact folded normalization. Last selection M=111, first contact at original clock199. The observed maximal newly available Opp9 gap was3 at contact and4 one clock later; these are finite results, not global bounds. The arbitrary-time theorem is by exact arithmetic induction, not this finite audit. No bounded root follows, since M=D_t+1 grows unboundedly. No replenishing return has been obtained.

Attempt to close the unrestricted W/E temporal-port transducer timed out after discovering over 1.1 million spatial states; no conclusion from that timeout. Lean 4.19 executable unavailable in this environment; no uncompiled theorem, changed definition, sorry/admit/native_decide, Work or Codex. Next gate is an actual nonlinear contact-to-birth return, with reserve at least the original M and true center, or concurrent independent stock recharge. Public mathematical references still describe decimal Lychrel existence as unresolved.
