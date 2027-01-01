# Seven-clock affine anti payload bridge with independent long runs

Finite positive family, no all-time claim. Let \(r\ge8\) even, \(Q=10^r,P=Q/10,R=(Q-1)/9\), and let \(B\) be the base10 binary word of width r with bits \(b_i\), initial0, final1, \(b_i+b_{r-1-i}=1\), and every run length>=4. Thus \(B+R_rB=R\) (padded reversal), and B begins0000, ends1111. Define \(U=R+7B,\ E=U+1\), so U digits1/8 and E has first1,last9, interiors1/8; \(E+R_rE=Q+P\).

Take actual \(N_0=UQ+Q-1\), which starts1, ends9. By direct reversal and anti symmetry,
\[
N_1=(Q-1)(Q+E+1),\qquad N_2=11E(Q-1).
\]
The actual first two clocks are G,F; N1 has equal endpoints1 but a palindrome would require every adjacent pair \(E_{i-1},E_i\) (\(1\le i\le r-2\)) equal, because its literal digits are \(1|(E-1)_r|\operatorname{comp}_r E\). The final high run contains8, so this is false.

## Exact rank-preserving quotient clocks
For a word Z of length r satisfying \(Z+R_rZ=Q+P\), set \(C=11Z=aQ+D+1\), \(1\le a<10\). Suppose \(D-a\) is nonnegative and subtracting a has no borrow (its last digit suffices). The actual factor \((Q-1)C\) has digits \(a|(D-a)_r|\operatorname{comp}_rD\), and direct reversal yields
\[
f((Q-1)C)=(Q-1)(11Q+C-R_{r+1}C).
\]
The quotient divided by11 is \(2Z-P+9W_Z\), where \(W_Z\) is the reflected ordinary multiplication carry tape of 11Z. If the factor's first and last digits coincide, a palindrome would force the odd-length \(r-1\) prefix of D to have complement-pal symmetry (sum of middle with itself9), impossible when \(D-a\) changes only its last digit. Otherwise it is already safe by endpoints.

Apply this exact quotient clock three times. Write \(\delta_j=b_j-b_{j-1}\) at every run transition, \(1\le j<r\). All such transitions are at least 4 apart or from endpoints; their normalization stencils below do not overlap. The reflected 11-multiplication carry is forced high/low at same-category adjacent digits and retains at a mixed9 pair. The first quotient stage H has first2,last8, steady interior digit \(2+5b_i\). At each boundary j, its last old/first new bits have additional digit correction \(\delta_j(+1,-1)\) from the two carry-latch switches: 1/8 boundary becomes 3/6 (or6/3). The next stage K has first4,last6, steady interior \(4+b_i\) and boundary correction \(\delta_j(+3,-3)\) (boundary7/2 or2/7). Indeed for H low-cluster2/3 and high-cluster6/7, same-cluster sums are strict and mixed boundary sum9, so the reflected multiply carry is the same run latch. The normalization at a low-to-high boundary is: low3 with latch1 produces15 plus incoming2 =17, high6 retaining latch1 produces21 plus incoming1 =22; reverse boundary similarly yields2,7. Steady digits 2/7 with their latched carries give4/5.

Both H,K are exactly anti inside with endpoint sum10, because each boundary's two opposite corrections commute with reflection-complement. Using
\[
\sum_{j=1}^{r-1}\delta_j10^{r-1-j}=\frac{9B+1}{10},
\]
their exact integer forms are
\[
H=2R+(131B+19)/10,\qquad K=4R+(253B+37)/10.
\]
The factors \(11H(Q-1)\) and \(11K(Q-1)\) have leading quotient digits2 and4 respectively (their prefixes22 and44 ensure this), and D ends7 and5, so next subtraction is no-borrow as required. At E the quotient lead is1 (prefix11), D ends8. Thus all three quotient clocks are actual F and the intermediate states safe by the odd-prefix argument.

## Third quotient result, exact nonzero mirror debt
The next result L of the same exact clock on K has first8,last2 and steady digit \(8-7b_i\), with additional digit correction \(\delta_j(-4,+5,-1)\) at the three positions \(j-1,j,j+1\).
For a low-to-high transition K locally has \(4,7,2,5,5\); reflected multiplication latches at the last old digit7 become0, retain0 into first2, become1 into following5 (sum7), then0 at next5 (sum10). The normalization coefficients \(2K_i+9w_i\) there produce digits4,6,0 at the last low, first high, second high (incoming carries respectively0,2,1). At a high-to-low transition K locally has \(5,2,7,4,4\); the latches become1 at2, retain1 into7, then0 at4, then1 at next4. This gives digits5,3,9 at the corresponding three spots. All steady digits remain8 or1. Endpoint normalization gives first8,last2; the first and last runs have length>=4 so none of these stencils meets the endpoint.

Thus, by summing this fixed stencil over all run boundaries,
\[
L=8R-(3859B+251)/100.
\]
The mirror pairs are **not** uniformly anti: a boundary contributes the signed symmetric four-position pulse \(\delta_j(-1,+1,+1,-1)\). Its exact total is
\[
L+R_rL-(Q+P)=-891(9B+1)/100.
\]
This signed defect must not be dropped.

For ordinary multiplication 11L, its carry out at convolution column i (\(1\le i\le r\)) is exactly \(1-b_{i-1}\): in the steady runs digits8/1 give strict high/low, and the two boundary words \(8,4,6,0,1\) and \(1,5,3,9,8\) give high,high,low,low or low,low,high,high on their consecutive convolution cells. The carry flips precisely one position after each input transition, with external highest carry0 and lowest convolution carry0. The reflected tape is therefore exactly B:
\[
R_{r+1}(11L)=11R_rL-99B.
\]
The current actual N5=11L(Q-1) starts9, ends8, since L begins888 and ends2. It is safe. The subtraction in the overlapping-factor reversal now borrows exactly once (C last2, penult3, leading quotient9). Its correction is \(+99P\) at the resulting factor. Define
\[
H_4=Q+L-R_rL+9B=16R-P+(1201B+389)/100.
\]
Then the actual next row is
\[
N_6=11H_4(Q-1)+99P.
\]
It is G, width2r+2, starts1 and ends7, safe. This is distinct from the previous two anti payload bridges: all intermediate payloads are explicit affine functions of arbitrary independent run lengths, including the signed defect.

## Return to adjacent cap architecture and one safe clock
B starts0000, ends1111. Thus \(H_4\) is in a narrow interval around \(1.6777Q\) (its B-term is at most \(0.00014Q\)), and \(11H_4=18Q+D'\) with \(9<D'<9P\). Directly modulo100, \(H_4\) ends23 (B mod10000=1111), so \(D'\) ends53.
Put
\[
M=D'-9,\quad J=9P-D',\quad T=M+J=9P-9.
\]
Then N6=18Q²+MQ+J, and M ends44, J ends47. Their cap sum has exactly one units carry, as in the alternate a18 carry-equal branch; \(R_rM+R_rJ=119Q/100-2\).
Consequently
\[
N_7=18Q^2+119Q+(Q-1)(M+100R_rJ)+T-119
\]
is the next actual F. Its source outer raw sum8 and second raw sum12 (top8 plus mirrored J penultimate4), giving an internal carry and hence no palindrome in a nongrowth output. All eight actual rows are safe; the calendar is GFFFFGF.

## Scoped immediate role comparison
For any two actual adjacent states with same rank Q, top18, cap sum T and reflected cap sum fixed as above, their next integers are equal iff
\[
M_1-100R_rM_1=M_2-100R_rM_2.
\]
In particular \(M_1\equiv M_2\pmod{100}\). This is an exact same-next gate, not merely raw resemblance. The present long-run family has suffix44. In the earlier alternate carry-equal prefix11 branch, H's ending digits are33 or43: E penult \(2-b_2\), the relevant multiplication carry is0 if \(b_2=1\) (the following sum is8, or9 followed by a strict low), 1 if \(b_2=0\) (first following high sum>=14). The resulting M suffix is54 or64. Thus these two adjacent states cannot have an immediate common future at equal rank. This rules out only this role exchange, not other ranks or delayed bridges.

A scoped first width-alignment scout with long independent payload runs found an expanding interface coefficient, no immediate rank+2 extension/complement return; it is not part of the theorem. The exact seven-clock family does not provide all-time recurrence. Checker 2f39889162eaf0ec4a8790078727fcec0416922d audits 351 independent anti-run words and all eight literal rows.
