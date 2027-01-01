# Quaternary extension: internal carries cannot rescue rank-changing borrow tapes

Follow-up to README.md in this checkpoint. This proves the same uniform eight-edge obstruction for **all quotient digits in {0,1,2,3}**, not just alternating ternary/quaternary roles. It does NOT presume that the polynomial identity holds in the interior, and it does not rely on the numerical absence of internal carries in the sanity checks.

Use notation from README: padded source length L=k+m, delta, e_j, reversed borrow E, target quotient length l and rank r, both ranks >=2. Let C(x) be RHS minus LHS of (P), now not presumed zero as a polynomial. C(10)=0 and every coefficient C_i lies in [-10,10]. Define integer carry z_0=0, z_(i+1)=(C_i+z_i)/10. Each division is exact by C(10)=0 (induct using the remaining polynomial tail), and z_i in {-1,0,1}. A coefficient in [-8,8] forces outgoing carry zero, regardless of incoming carry. Starting with incoming zero, any coefficient in [-9,9] forces both coefficient and outgoing carry zero.

## Actual target width

Let delta' be the target's padded-width correction, epsilon the actual width growth (0 or 1). The degree K of x^delta(x^r-1)V is L-1+epsilon+delta'. If epsilon=1 the actual target begins 1, since it is the sum of two integers of at most the source width. A short target product (delta'=1) begins 9, since its rank is at least 2. Therefore epsilon+delta'<=1 and K is L-1 or L. This argument does not use polynomial rigidity.

## Outer carries reset

For source and target quotient lengths >=3 (indeed the first two high equations also work when k>=2 and target shorter if absent digits are read as zero):

At coefficients 0 and 1, the rank-shift terms and x^2E vanish, leaving a sum of one quotient digit, one reflected digit, one tape bit and the target digit with the appropriate signs. Explicitly the source full case C_0=-t+h-e_(L-1)+T and C_1=-q+p-e_(L-2)+Q, both in [-7,7]. Short case C_0=h-e_(L-1), C_1=-t+p-e_(L-2)+T. Hence both coefficients are zero and z_1=z_2=0.

Full case: t=0 is again impossible by C_0=0 and the nonzero units of rev(n). For t>0, e_1=e_2=1, source degree-L coefficient is 1 and degree-(L-1) coefficient is 1+h-t. Whether K=L or L-1, the difference coefficient at L-1 is in [-4,3]; no low target term can reach this degree because r>=2. Thus z_L=0. Since C_L+z_L=0, K=L and H=1. At degree L-2 the difference coefficient is p-q+e_3-1-Cthird+[r=2]H, in [-7,4]. Thus z_(L-1)=0 and C_(L-1)=0, giving P=1+h-t. The low equation T=t-h+e_(L-1)>=0 and P>=0 now imply |h-t|<=1.

At degree L-3, the difference coefficient is the third-high source digit minus the third-low source digit, plus e_4-e_2, minus [m=2](h-t), minus the fourth-high target digit (or 0 if absent), plus [r=2]P+[r=3]H. It is in [-8,6], since e_2=1, H=1, P<=2, and |h-t|<=1. Thus z_(L-2)=0, C_(L-2)=0 and the third-high target digit is EXACTLY p-q+e_3-1+[r=2].

Short case: the actual width implies h=1,p=0. The low equation gives e_(L-1)=1, hence e_(L-2)=1, and T=t+1. The source degree-L coefficient is 1+[t>0]. Its degree-(L-1) coefficient is e_2-t. Regardless of K, C_(L-1) is in [-6,1]; hence z_L=0, K=L and H=1+[t>0]. At L-2 the source high part is u_(k-3)-q+e_3-e_1-[m=2]h; subtract the third-high target digit and add [r=2]H. This is in [-8,6], so z_(L-1)=0 and P=e_2-t. Nonnegativity of P rules out t>=2, even though the target alphabet permits digit 3. The short-case endpoint equations are therefore exactly the same as in the ternary proof.

The full-case first/tens/third and short-case endpoint equations of README are all recovered with no interior polynomial assumption.

## Uniform bound

The case analysis of README extends: after every successful full step the allowed difference t-h is -1,0,1, and the new first two and last digits are ternary. The h=1,t=2 case in README should be read as t=h+1 for the first step (h may initially be 2 or 3). If the high borrow is 1 then p=0, Q=q+1 and Cthird<=1-q. For q>=2 the third-high digit is negative, regardless of the new allowed digit 3. For q=1 target rank 2 and third-high zero are forced; target t=2 cannot survive the ensuing short step. For q=0 the same next-step argument forces rank 2 and third-high zero. Hence the same FIVE-edge bound for chains of long quotients.

For quotient length 1, a=1 is palindrome and a=2 or 3 maps at the same rank to 11, then 110. For length 2, 10 maps to 11. Any h0 with h>=2 is a full source ending in zero, impossible by C_0=0. For ht with t>0, source full, e_(L-1)=0 because t is its penultimate digit, so T=t-h>=0. The first two high equations proved above (using absent target digits as zero) hold already for source length 2: at L-2 the same bound [-7,4] applies and the same carry resets. Thus P=1+h-t>=0, forcing t=h or h+1. For t=h the next actual same-rank quotient is 110, for t=h+1 it is 101. The latter is a palindrome product at m=2 and maps to 1100 at m>=3. These exact same-rank formulas follow because the two nonzero digits give E=x*[m]_x, so H(n)=(10^m-1)(110+9(h-t)). Canonical terminal quotients 110 and 1100 forbid any next quaternary quotient by the low equation, independent of re-ranking. Consequently at most EIGHT safe transitions in the full quaternary grammar.

## Verification / limitation

Actual arithmetic verification: 141,064 sources, all quaternary quotients of lengths 1..7 for ranks 2..9 and 10,000 seeded random variable-rank sources (ranks 2..80); 17,225 admissible edges; all endpoint and carry checks passed. Interestingly no nonzero difference polynomial was observed on those edges; the proof above makes no such assumption.

This excludes the proposed alternating 2->3->2 shuttle without a larger alphabet or rank 1. It is not an exclusion of all original Lychrel orbits. Rank 1 and digit 4+ intermediate roles remain unexcluded. No all-time seed or bounded-root arbitrary-safe-horizon family obtained. No Lean binary in environment; this is an analytic proof, not Lean-checked.
