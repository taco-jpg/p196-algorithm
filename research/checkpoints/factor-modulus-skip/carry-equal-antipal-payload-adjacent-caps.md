# Carry-equal asymmetric anti payload bridge (alternate adjacent-cap role)

This is a second finite original arithmetic construction, distinct from the 4Q−1 anti payload bridge. Let \(r\ge4\) even, \(Q=10^r,P=Q/10,R=(Q-1)/9\), and let \(A\) have digits \(1+b_i\), with \(b_i\in\{0,1\}\), \(b_i+b_{r-1-i}=1\) and \(b_0=0\). Thus A starts1, ends2, and \(A+R_rA=3R\).
Define
\[
N=(8Q-5)A+P-1,\quad X=8A-1,\quad Y=5A-P,\quad E=\frac{31A+48R}{10}+1.
\]
The offset \(P-1\) is chosen algebraically to cancel the asymmetric decrement debt, not by a coefficient scan.

## Exact carry-equal rank bridge
Both 8A and 5A have r digits (A<.123Q). Under either multiplication, carry out equals \(b_i\): a digit1 with incoming bit is below10; a digit2 is at least10 and below20. Hence their reflected multiplication carry tape is identical,
\[
W=(2R-A)/10.
\]
Subtracting 1 from 8A modifies only its last digit6; subtracting P from 5A modifies only its first digit. Thus
\[
R_r X=8R_rA-99W-P,\quad
R_r Y=5R_rA-99W-1.
\]
The actual N is \(XQ+(Q-1-Y)\), width2r. Let \(U=X-R_rY,V=Y-R_rX\). The original addition is \(f(N)=(Q+U)Q-V-1\).
Now \(U-V=3(A+R_rA)=Q-1\), and
\(U=13A-15R+99W=(31A+48R)/10\). Consequently
\[
N_1=(Q-1)(Q+E+1).
\]
E lies strictly between0 and Q. N1 is odd width2r+1, a genuine G. If A second digit1, N starts8 and ends9; if second digit2, outer digits both9 but second high digit6/7 differs from mirrored low digit3. Hence N nonpalindromic.

The E palette is exact and linear. Normalize the raw 79/110 coefficients of \(Z=31A+48R\). At high-first column i its carry out is \(8+3b_i+b_{i+1}\), taking \(b_r=0\) and initial low carry0 at the true last column (which emits0 and carry11). Inductively the possible carries are8,9,11,12, and the next carry category records the next b-bit. Dividing the normalized Z by10 and adding1 gives
\[
E_0=8+b_1,\quad E_{r-1}=2-b_1,\quad
E_i=7+b_{i-1}-7b_i+b_{i+1}\quad(1\le i\le r-2).
\]
In particular interior mirror sums are9 and endpoint sum10, so \(E+R_rE=Q+P\). There is no run-length assumption for this identity. N1 starts1 and ends8 or9, safe. Its same exact overlapping-factor reversal as the earlier bridge gives
\[
N_2=f(N_1)=11E(Q-1).
\]
No safety for N2 is asserted when the second input digit is2: some such words hit a palindrome here.

## Restrict A to prefix11 (all later bits arbitrary)
Then E starts87/88 and ends2. Write \(C=11E=9Q+B_0\). Its remainder is large, \(B_0>9+1\), and N2 starts9, ends8. It has width2r+1 and is safe. For \(D=B_0-1\), the subtraction \(D-9\) has exactly one borrow: D last digit1 and penultimate digit3 or4, since E's penult digit1/2 and last2 produce C's penult3/4. The overlapping-factor reversal correction \(R_r(D-9)-R_rD=-9P+99P/10\) gives
\[
N_3=f(N_2)=11H(Q-1)+99P,\quad
H=\frac{11Q+C-R_{r+1}C}{11}=2E-P+9W_E.
\]
Here \(W_E\) is the reflected carry tape of ordinary multiplication \(11E\). The clock is G since N2 head raw17, so N3 starts1, ends7 and remains safe with width2r+2.

The new H starts164..168 and ends3. In fact the first two digits of the reflected carry tape are zero: E's last two convolution sums are2 and3/4. The leading coefficient of H's normalization is \(2\cdot8-1=15\), the next is14 or16; incoming carries are at most2, and the second coefficient carries out1. Thus H has leading extra1, then6, then4..8. The last coefficient is \(2\cdot2+9=13\) since the first inner E convolution has carry1. Its penultimate digit is2..5: the E penult is1/2, it receives normalization carry1, and its reflected multiply carry bit0/1. Therefore \(11H=18Q+B\), with \(9<B<9P\), B last3, penult5..8.

Substitute into N3:
\[
M=B-9,\quad L=9P-B,\quad T=M+L=9P-9,\qquad N_3=18Q^2+MQ+L.
\]
This is the alternate adjacent-cap state. Its cap sum has exactly one carry from units: subtract9 from B (last3, penult positive) produces M last4 and penult decremented1; L is the digitwise complement of \(B-1\) relative to \(8\mid9^{r-1}\), and ends7. Hence units sum11, penult unnormalized8, and all remaining carries zero. Using \(R_rT=2P-2\),
\[
R_r M+R_rL=2P-2+99P/10=119Q/100-2.
\]
With literal top two digits18 (reversed81), the next original identity is
\[
N_4=f(N_3)=18Q^2+119Q+(Q-1)(M+100R_rL)+T-119.
\]
The clock is F since N3 has outer raw8. It is safe: the next raw pair of N3 is \(17-B_{\rm penult}\), which is at least10 unless the penult=8; in that case the actual inner central pair is \(B_{\rm penult}+3=11\). Thus there is an internal carry, and the reflected no-growth carry-tape identity precludes palindrome at N4.

This gives four safe actual clocks \(GFGF\) for arbitrary anti 1/2 payload of prefix11, including isolated runs. Unlike the a13 branch, the new adjacent-cap state has a18 and one reflected cap carry, and its next literal residue modulo Q−1 is the same \(9P+9\) rather than a −99 drift. This is a possible future role exchange, not a proven recurrence. After two actual growths and rank repartition both example branches reach two-digit top17, but their C values and raw head/center shapes differ; no common future is asserted.

Exact checker blob 227da9dd0c7469de1b8f10404809103ac6b401cf audits 510 arbitrary anti prefix1 words for the first identities and safe first two rows, 255 unrestricted-inside prefix11 words for all five safe rows, and 24 larger periodic representatives. No Lychrel conclusion.
