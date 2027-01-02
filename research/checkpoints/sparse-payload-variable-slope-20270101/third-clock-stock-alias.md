# Trailing-zero exit: third-clock and factor-losing high-rank alias obstruction
2027-01-02 Pacific. Paper proof, exact Python regressions, NOT kernel validated. Both pinned files recovered. Original Lychrel196.step and open propositions unchanged.

## Domain and result
Use the exact strict-exit notation from trailing-zero-exit.md: f>=2t+2, t>=2, l=f-2t, Q=10^f, b=10^t d>0, 0<d<10^l, d not divisible by10, b is the strict cap difference. Set E=(Q-1)(Q+b+1), Y=step(E), Z=step(Y), J=step(Z). All four states are nonpalindromic. We prove:
1. For every e>f, R_e=10^e-1 does not divide J.
2. No positive same-width N with step(N)=step(Y) is divisible by R_e for e>f, even if the factor is lost.
3. No positive N of ANY width with step(N)=step(Z)=J is divisible by R_e for e>f. Thus even a coalescent high-rank alias cannot rescue the third-clock branch. Claim 2 deliberately does not exclude width-(W-1) aliases.
This is a variable-rank theorem, not a fixed offset scan. The t=1 third-clock branch is not covered.

## Exact raw stock and exterior ports
Write c=10 reverse_l(d)-d, k=11*10^l-c, where reversal is padded to l. Prior exact result gives 0<c<10^(l+1), 10^l<k<11*10^l, c0=digit_0(c)>0, W=2f+2, and Y=10 Q^2 + A Q+B, A=Q-1-10^t c, B=Q-10^t k. Set a=raw(Y), z=raw(Z), LSD indexed, symmetric about W-1.
The first t low digits of Y are zero; its first high digits are 10 followed by at least t-1 nines from A. Hence a[0..t]=[1,0,9^(t-2),9+c0]. Normalizing a gives no overflow. Low carries through the initial 1,0,9 run are zero, high incoming carry is one across that 9 run because a_t>=10, and a_1=0 resets it. Therefore z_0=2, z_1=1 (and z_2..z_(t-1)=9). Both Z and J have true width W.
Prior exact center formula: a has maximal centered 18 stock length K=2(t-1); put h=W/2-K/2=f+2-t. At the outer boundary,
 a_(h-1)=18-c0-digit_(l+1)(k-1),
 a_(h-2)=18-digit_1(c)-digit_l(k-1).
In particular a_(h-1)<=17, and the boundary pair (17,18) is impossible: the first equality forces c0=1 and digit_(l+1)(k-1)=0, and the second forces digit_l(k-1)=0, contrary to k-1>=10^l (and k-1<11*10^l).

## Exact stock transfer through F
Let p be the incoming low carry to a_(h-1), x=a_(h-1), and r the outgoing low carry from x. High incoming carry to the reflected x is 1 because the inner stock has raw18. Inside the stock all outgoing carries are one, so z is 18 on its interior and the outermost pair is 17+r.
If r=0, the maximal centered 18 stock shrinks exactly two cells; its new first exterior pair is 17. This includes K=2, where the center is now 17. If r=1, the stock remains exactly K: x>=9; x=9 requires p=1 and gives z_(h-1)=0, while 10<=x<=17 gives z_(h-1)=2x-19+p<=16.
Moreover z_(h-1)=16 forces x=17 and p=1. The neighboring outer raw entry y=a_(h-2) then has low outgoing carry1 and high incoming carry1 (since x>=10). Its two outgoing carries are one if y>=10, and also if y=9 and its low incoming carry is one (required by its low outgoing carry). For y=9 its normalized pair sum is 0; for y>=10 it is 2y-19+incoming. Thus z_(h-2)=17 forces y=18 with incoming0. But (x,y)=(17,18) was just excluded by the exact cap arithmetic. Consequently when K is retained the new exterior pair (16,17) is impossible. This calculation also proves no spurious enlargement of the central stock.

## Actual third-clock rank obstruction
Suppose R_e divides J, e>f. As W=2f+2 and J has width W, f+1<=e<=W. Fold the symmetric raw tape z modulo e. Every column has at most two entries, so the positive cyclic carries v_j in 1..4 are ordinary decimal digits. Folded sums F_j=10v_j-v_(j-1). Symmetry and divisibility give 99 V(10^-1)=0 mod R_e, as in the pinned README and trailing-zero-exit.md. Consequently v has period dividing gcd(e,2); for even e the true W-even reflection swaps parity, forcing the two carry values equal. Thus all F_j=9v are constant.
For e=f+1, F_0=z_0+z_f=2+(17 or18), impossible. For e=W, F_0=2, impossible. For f+1<e<W, put H=W-e. The center belongs to singleton columns: its value is 17 or18, so the only possible common F is18. For H=1 or2, F_0=4 or3, impossible. Otherwise the exact folding identities force z_i=18 on H<=i<e, and z_i+z_(H-1-i)=18 on 0<=i<H. In particular the two outer boundary values are z_(H-1)=16, z_(H-2)=17. Thus the centered stock is EXACTLY 2e-W. If the stock shrank, its first exterior pair is17, contradiction; if retained, (16,17) was excluded above. All e>f are ruled out.

## Factor-losing same-next aliases
For either source S=Y or Z, fixed source width W, the true raw tape is uniquely determined by step(S) via the pinned README inverse carry identity. If a width-W N is divisible by R_e with e>=W/2, write N=D R_e. For e>W/2, D<=10^(W-e); for e=W/2, D<=10^e+1 and the exceptional maximum gives the all-nine word, excluded by the outer raw pair. Hence ordinary digits of N consist of a high H=W-e digit cap D-1, 2e-W central nines, and the digit complement of that cap in the low H positions. This enforces the SAME centered raw18 and exterior complement equations as above, without any assumption that R_e divides the next state. e=W (all nines) impossible. e=W/2 impossible for both sources because the outer pair plus the center pair is 1+18 or 2+(17 or18), not18. For e>W/2, the known positive outer pair forces the center stock to have exactly 2e-W cells. For Y the first exterior pair must be17 and the next18, contrary to the cap arithmetic (H=1,2 already impossible: outer sums are2 or1); for Z it must be16 and17, excluded by the stock transfer (H=1,2 give4 or3). The same-next obstruction is therefore strict even allowing complete factor loss. Finally J begins with 2 or3: its top raw pair is2 and its incoming carry <=1. A width-(W-1) source would need overflow and would produce leading1, impossible. No larger source is possible by monotonicity. Hence every alias of Z has width W.

## Safety and frontier
E begins1, ends9; Y begins1, ends0. Z starts11 and ends01 by the same exterior carry calculation. J is width-preserving with raw center17 or18, hence has a nonzero carry and is nonpalindromic by the existing no-overflow palindrome criterion. There is no alias substitution in the actual trajectory.
The transfer provides an exact signed-stock interface for later clocks, but the all-time return is NOT established. It excludes the entire t>=2 third-clock high-rank reset even via factor-losing aliases. A later clock, t=1, or a lower-rank/higher-density recoding is still possible. Do not infer global impossibility of Lychrel existence.

## Verification
Companion Python regression executed 23,564 cases, zero failures, exhaustive multiples of9 not ending0 for l=2..4, t=2..6, plus seeded random l=2..89,t=2..39. Uses padded reversal for d, actual ordinary reversal for E,Y,Z, verifies all tested ranks and necessary alias equations. This tests a necessary arithmetic superset of actual cap differences. No Lean/lake executable present; paper-level only. Issue506 remains open; Serotine join returned AGENT_LIMIT.
