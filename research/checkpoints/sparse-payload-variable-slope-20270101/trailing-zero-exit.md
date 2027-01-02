# Complete trailing-zero strict-exit two-clock higher-rank obstruction
2027-01-02 Pacific. PAPER proof plus executed exact Python regression, NOT kernel validated or existence. Original Lychrel196.step unchanged. Both pinned files recovered, original Lean definitions read, Issue506 root and latest comments inspected. This closes the trailing-zero branch left open in nested-two-clock-cap-reset.md, using exact cyclic carries and physical width growth, not a fixed-offset scan.

## Theorem
Let f>=4, Q=10^f, a be an f-digit cap with strict exit difference b=a-reverse_f(a)>0, and t=v10(b)>=1. Write E=(Q-1)(Q+b+1), Y=step(E), Z=step(Y). Then for EVERY e>f, R_e=10^e-1 does not divide Z. This covers factor loss and arbitrary higher-rank slopes. Combined with half-rank-exit.md, no trailing-zero strict exit can reenter a higher rank in either of its first two subsequent physical clocks. The previously classified unit-terminal case with a half-width cap return remains distinct.

## Exact true-width response
Put l=f-2t>=2 and d=b/10^t, with 0<d<10^l and d_0 nonzero. The bounds follow from the first unequal mirrored cap pair. Let r=reverse_l(d) (padded to l), c=10r-d, k=11*10^l-c. Then 0<c<10^(l+1), 10^l<k<11*10^l, c_0=10-d_0. The exact prior exit identity gives
 Y=11Q^2-10^t c Q-10^t k.
Y has true width W=2f+2 and begins 10. Indeed 10^t c<10^(f-t+1)<=Q, and the strict margin is at least 10^t; the last term is too small to remove the leading 10. Its terminal valuation is exactly t, since k_0=-c_0 mod10 is nonzero. Let q be the actual symmetric raw tape of Y (LSD order). Thus q_0=1 and q_1=0 if t>=2, else q_1=c_0. Z has width W: outer raw sum1 cannot overflow even with incoming carry1. No fake padded width or alias substitution is used.

For t>=2 there is exactly one borrow across the low Q-block, and
 Y=10Q^2+A Q+B,
 A=Q-1-10^t c, B=Q-10^t k.
This is the exact decimal word 10 | A_f | B_f with f-digit padded caps. For t=1 there is one borrow when c>=10^l, giving the same formulas, and two borrows when c<10^l, giving A=Q-2-10c, B=2Q-10k. The latter inequality implies d_0=1, since d_0>=2 implies 10r>=2*10^l and d<10^l. Hence c_0=9 in the two-borrow case.

## Uniform cyclic carry gate at every higher rank
Suppose R_e divides Z, e>f. Since Z has W digits, e<=W. Fold q modulo e into columns F_j. Each column contains at most two q entries (W<=2e), so F_j<=36. For each cyclic rotation the folded integer is a positive multiple of R_e, at most 4R_e. Thus exact cyclic carries v_j in 1..4 exist with F_j=10v_j-v_(j-1). Since q is symmetric about W-1, evaluating the folded polynomial at both 10 and 10^-1 modulo R_e gives 99 V(10^-1)=0, with V(z)=sum v_j z^j. As in the pinned README, v is period dividing gcd(e,2), because its reflected cyclic word has ordinary decimal digits and is a multiple of R_e/gcd(R_e,99). For even e the reflection j->W-1-j swaps parity (W is even), so F_even=F_odd, forcing the two carry values equal. Hence in ALL cases F_j=9v is constant with integer v>=1. This uses the true width and the actual next Z, not a retained factor at Y.

## Case t>=2: exact central stock defeats every slope
The two center digits of Y are the low two digits of A, both9; q_f=q_(f+1)=18. If e=f+1, F_0=q_0+q_(f+1)=19, impossible. If e=W, F_0=1, impossible. Otherwise put h=W-e, so 1<=h<f+1. The singleton central columns include q_f, hence F_j=18 everywhere. By symmetry this forces q_i=18 for h<=i<e, and q_i+q_(h-1-i)=18 for 0<=i<h. The h=1 or2 cases are impossible from q0=1,q1=0. For h>=3 it forces q_(h-1)=17 and q_(h-2)=18, so the maximal centered raw-18 stock has exactly 2(e-f-1) cells.

But the explicit block formula determines that stock exactly. For the pair at index i=f-1-j, j>=0 near center, the high A digit is 9 minus the digit of c at j+2-t (zero at negative indices), while the low B digit is 9 minus the digit of k-1 at f-1-j-t. For j<t-2 both subtracted digits vanish, since k<11*10^l. At j=t-2, the c digit is c0>0, and the other is digit_(l+1)(k-1). Thus the maximal central stock is EXACTLY 2(t-1), including the center pair. Therefore e=f+t, h=f+2-t, and
 q_(h-1)=18-c0-digit_(l+1)(k-1),
 q_(h-2)=18-c1-digit_l(k-1).
The required values 17 and18 imply c0=1 and digit_(l+1)(k-1)=0, then digit_l(k-1)=0. (All digits nonnegative.) This contradicts 10^l<=k-1<11*10^l. No e>f possible.

## Case t=1: digit mass and exact center
Here l=f-2. If c>=10^l, then k-1=(10^(l+1)-1)-(c-10^l). Consequently digitSum(c)+digitSum(k-1)=9(l+1)+1, and the one-borrow A,B give digitSum(Y)=9f. Uniform folding implies ev=2f. Since e>f, v=1 and e=2f. Now h=W-e=2 and F_0=q0+q1=1+c0 must equal9, forcing c0=8. But q_f=18-c0=10 is in the singleton central interval (f>=4), contradicting F_f=9.

If c<10^l, the two-borrow formula gives digitSum(A)=9f-digitSum(c)-1 and B=10(9*10^l+c), digitSum(B)=9+digitSum(c). Thus digitSum(Y)=9(f+1). Uniform folding forces ev=2(f+1). As e>f, either e=f+1,v=2 or e=W,v=1. In the former case the center pair consists of the units8 and tens0 of A (c0=9), so F0=q0+q_f=9, not18. In the latter F0=1, not9. Contradiction. All trailing-zero exits excluded, even allowing all positive d satisfying necessary bounds, not only actual differences.

## Consequence
For strict two-block cap exits with t>=1, no higher repunit rank at either Y or Z, regardless of widths or factor loss. For t=0, the earlier unit-terminal classification allows only the canonical f+1 half-width cap reset, which fails at its next prescribed exit. Thus a redesigned recurrent cap grammar needs at least three post-exit physical clocks or a higher-density intermediate family; trailing-zero differences cannot evade the second-clock barrier. This is a global obstruction to the previously open branch of the multi-clock reset, not an all-time closed family, and does not rule out delayed returns at >=3 clocks. Next useful constructive interface: exploit the exact central 18 stock of Y as a variable-length signed packet through the next two physical clocks, not attempt another direct higher rank at Z.

## Evidence and limitations
The companion trailing-zero-exit.py executed 38,425 exact cases (2,122 small-c/two-borrow-regime cases), zero assertion failures, including all positive d divisible by9 and not10 with l=2..5, t=1..3, and randomized l=6..100 with t up to19. This is corroboration; the proof above is parametric. Lean/lake unavailable; no kernel check. Serotine join returned AGENT_LIMIT; no post there. Issue506 remains open and current public references classify decimal Lychrel existence as unresolved. No finite Lychrel witness established.
