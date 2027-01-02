# Odd-rank endpoint-biased pal payload bridge

A finite original arithmetic family, not an all-time result. Let \(r=4k+1\ge5\), \(m=r-3=4k-2\), \(Q=10^r,\ P=Q/10,\ Z=10^m,\ X=10^{(r-1)/2}\). Let W be any padded m-digit binary palindrome beginning and ending with at least two zeros, every run length>=2 (all-zero allowed).
The variable endpoint-bias relation for an odd-width auxiliary E is
\[
E+R_rE=Q-1+\lambda(P+1)+\epsilon X,\quad \epsilon=\pm1
\]
when the interior reflected pairs sum9 and the actual middle is4 or5. As long as E's last digit is nonzero, the original reversal of \(N_1=(Q-1)(Q+E+1)\) is exact:
\[
f(N_1)=(Q-1)\{11E+(1-\lambda)(Q+10)-10\epsilon X\}.
\]
For odd r the bracket is divisible11 iff \(2(\lambda-1)\equiv-\epsilon X\pmod{11}\), which in this parity and \(\epsilon=1\) selects \(\lambda=6\).

## An explicit arbitrary pal payload at this bias

Define
\[
D=\frac{5(Q+10)+10X}{11},\qquad
H=19\cdot10^{m+1}+90W+9,\qquad E=D+H.
\]
The r digits of D are \((45)^k\mid5\mid(45)^{k-1}50\). Indeed \((45)^k=5(X-1)/11\), the final 2k-digit word is \((5X+50)/11\), and substitution gives D. Its mirror sums are4 at endpoints,10 at pair1,9 on all other ordinary pairs, and true middle5.
The digits of H are \(19\mid (9W)_m\mid9\). Let the binary word \(\mathtt{01}W\mathtt0\) have bits \(b_i\). Addition of D and H carries out exactly \(b_i\) at each interior position: the raw digit is D_i+9b_i plus a bit, crossing10 iff b_i=1. At the final units9+0 no carry. Thus the resulting E interior digits are \(D_i+b_{i+1}-b_i\), and endpoints6,9. The palindrome of W ensures the added derivatives cancel under reflection on every pair i>=2, the exceptional pair1 receives total -1, and the middle derivative vanishes. Hence E satisfies the stated bias identity \(\lambda=6,\epsilon=1\) exactly.

N1 has genuine width2r+1. Its endpoints both1, but second high digit E0=6 differs from the mirrored low digit E1=4 or5 (pair1 has mirror sum9), so it is safe. The identity above gives
\[
N_2=11H(Q-1),
\]
an actual F. Since \(H=19\mid9W\mid9\) and W begins00, \(11H\) has leading quotient digit2 and last9; N2 starts2, ends1 and is safe.

## Three further exact affine payload stages

For a quotient \(C=aQ+B\) with \(1\le a\le9\), \(B\ge a+1\), set \(D_B=B-1\). The factor \((Q-1)C\) has literal digits \(a|(D_B-a)_r|\operatorname{comp}_rD_B\). If subtracting a changes only the last digit (no borrow), the exact reversal gives its next factor
\[
(Q-1)(11Q+C-R_{r+1} C).
\]
If it borrows exactly once at units, the correction to this formula is \(+99P\). These identities follow by reversing the displayed three blocks; \(R_r(D_B-a)-R_rD_B\) is \(-aP\) or \(-aP+99P/10\), respectively.
For \(C=11H_j\), the ideal next quotient divided by11 is \(Q+H_j-R_rH_j+9W_j\), where \(W_j\) is the reflected internal carry tape of the multiplication, i.e. \(R_{r+1}(11H_j)=11R_rH_j-99W_j\).

For H, the reflected multiplication tape is \(W_0=1+10W\). Indeed prefix convolution10 has carry1; in the 0/9 payload, equal adjacent bits force carry0/1 and at a mixed9 cell the next same-bit adjacency fixes carry as the current payload bit, because all runs have at least2. The final convolution of last payload0 and suffix9 has carry0 (the final digit9 receives no carry). Palindromic W then gives the displayed reflected integer. The no-borrow condition holds (D_B units8, leading a2). Since \(R_rH=9\cdot10^{m+2}+900W+91\), direct substitution gives
\[
H_1=29\cdot10^{m+1}-720W-73,\qquad N_3=11H_1(Q-1).
\]
H1's actual digits are \(28|\operatorname{comp}_{m+1}(720W+72)\); W starts00 so the low block fits. Multiplication 72W has no decimal carries because its adjacent binary coefficients are \(2w_i+7w_{i+1}\le9\). Its shifted reversal is exactly \(27W/10\), and the added72 occupies two vacant terminal zeros. Hence \(R_rH_1=Q-270W-270Z-18\).
To check the next multiplication of H1, its complement block has ordinary digits \(9-2w_i-7w_{i+1}\) through i=m-2, then2,7. Adjacent interior sums are \(18-2w_{i-1}-9w_i-7w_{i+1}\); because runs are at least2, they are strictly high when w_i=0 and strictly low when w_i=1. The initial top28 gives first carry1, and the last modified complement positions give carries1 then0. Thus \(W_1=1+10(R_m^{\rm rep}-W)\), where \(R_m^{\rm rep}=(Z-1)/9\). H1 starts28, its quotient lead3, last7; DB last6 permits no borrow. Substitution yields
\[
H_2=570Z-540W-56,\qquad N_4=11H_2(Q-1).
\]
The same literal calculation applies to \(H_2=56|\operatorname{comp}_{m+1}(540W+55)\), since the 54W adjacent coefficients are \(4w_i+5w_{i+1}\le9\). The reversal is \(450Z-450W-35\), and \(W_2=1+10(R_m^{\rm rep}-W)\): its interior convolution sums \(18-4w_{i-1}-9w_i-5w_{i+1}\) are strict according to the current bit, and the final modified complement digits4,4 give carry1 then0 at their entering cuts. H2 has leading quotient6 and last4; DB last3, penult8, so subtracting a=6 borrows once. Therefore
\[
H_3=1130Z-180W-22,\qquad N_5=11H_3(Q-1)+99P.
\]
N2,N3,N4 all have width2r+1 and the intervening clocks F,F. For N3 and N4 the endpoints can agree (3 and6 respectively), but the actual second high digit of N3 is1 (the remainder of \(11H_1\) starts1) and its mirrored low digit0 (11H1 ends97); for N4 they are2 and1 respectively (11H2 ends84). The small subtraction of the leading quotient cannot change that high first remainder digit (it borrows at most one units position). Thus both are safe. N5 is a genuine G from outer raw12, starts1, ends2 and is safe width2r+2.

## Exact adjacent a12 cap state and first rank alignment

Since W starts00, \(11H_3=12Q+B\), with \(B/Q\in(.427,.431)\); its last three digits758 (W ends00). Put
\[
M=B-3,\quad L=9P-B,\quad T=M+L=9P-3.
\]
Then N5=12Q²+MQ+L, M ends755,L ends242. Their ordinary cap sum is digitwise carry-free (lead8, interior9,last7), so \(R_rM+R_rL=8P-2\). The exact next row is
\[
N_6=12Q^2+80Q+(Q-1)(M+100R_rL)+T-179.
\]
It is actual F from outer raw3. The inner central raw pair of N5 is5+5=10, thus the nongrowth output is nonpalindromic by its nonzero reflected carry tape.

The first alignment at the larger rank \(r+1\) after N5 requires two F clocks and one G. This is forced physically: N5's first 3 raw sums are [3,6,6], so N6 has head6,next12 (the high carries at the first two cuts are0), N7 has head13 (true F because 6+1<10), then N8 has head4 at a G. N6 has a high second raw12, making its nongrowth N7 safe, and N8 starts1, ends3, safe. At the right end N5's last two raw sums are11,10 (M third-last7 paired with L leading4, then M penult/last5,5). These give terminal raw10→2 with neighboring3/4 at first F; then terminal2→4. At the next even-to-odd G the true new middle is the old high-central output digit4, since old raw4 cannot carry through the center. Thus N8 has actual width2r+3, raw head4 and center digit4.

Any normalized overlap rank r+1 representative \((10^{r+1}-1)(10^{r+1}+E'+1)\) with nonzero last digit in E' has ordinary head \(10-E'_{\rm last}\) plus true center \(E'_{\rm last}-1=9-\mathrm{head}\). The N8 head4 would require center5, contrary to the true4. Thus there is no immediate same-folded overlap reentry of this exact type at first rank alignment. It says nothing about later clocks, alternative factor geometries, or cross-width same-next.

We have seven safe physical transitions FFFGFFG for this arbitrary pal W family. This is an exact finite bridge, not a proof of Lychrel existence. Checker 3c83d51f4b3d01d0fce6d96dc9db271ada72bbb5 audits 66 independent pal payloads and all eight rows, including the true center exclusion.
