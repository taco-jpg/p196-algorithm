# Asymmetric arbitrary anti-pal payload bridge to adjacent cap arithmetic

A positive finite family, not an all-time recurrence. Let \(r\ge4\) be even, \(Q=10^r,\ P=Q/10,\ R=(Q-1)/9\). Let \(A\) be any \(r\)-digit word of digits1/2 whose reflected digits sum to3. Then \(A+\operatorname{rev}_rA=3R\). Put
\[
N=(4Q-1)A,\qquad E=5A+P-3R.
\]
The digits of \(4A\) are4/8 without carries. The digits of E are2/7 except its first digit is increased by1; hence
\[
E+\operatorname{rev}_r E=Q+P,\qquad E_{\rm last}=7\ {\rm or}\ 2.
\]
All exact reversals below are original decimal reversal, using padded widths only to calculate the actual full-width integer.

## First two actual clocks, unrestricted anti payload
Write \(N=(4A-1)Q+(Q-1-(A-1))\). Since the last digits of \(A\) and \(4A\) are positive, decrement by1 alters only the last digit and the corresponding reversed value by P. Direct expansion gives
\[
N_1=f(N)=(Q-1)(Q+E+1)=Q^2+EQ-E-1.
\]
The literal width is \(2r\to2r+1\). N has unequal endpoints: first4 or8, last8 or9 respectively. N1 starts1 and ends \(10-E_{\rm last}=3\) or8, so it is nonpalindromic.

The literal digits of N1 are \(1\mid(E-1)_r\mid\operatorname{comp}_r E\). Its reversal is
\[
10Q(Q-1-R_r E)+10(R_r E-P)+1 =10EQ-Q^2-10E+1,
\]
where \(R_r\) denotes width-r reversal. Thus
\[
N_2=f(N_1)=11E(Q-1),\qquad C=11E.
\]
This is actual F, width still \(2r+1\). Let \(C=aQ+B\). If A starts2, then \(a=9\) (E starts8 followed by2 or7), and N2 starts9, ends8. If A starts12, then \(a=4\) and N2 ends3. If A starts11 then \(a=3\); these bounds also ensure \(B\ge a+1\) for \(r\ge4\). In this remaining case put \(D=B-1\), so N2 digits are \(a\mid (D-a)_r\mid\operatorname{comp}_rD\). Because \(C_{\rm last}=7\), the subtraction \(D-a\) for \(a=3\) changes only the last digit. A palindrome would require every mirror pair in the \(r-1\) digit prefix of D to sum9. That prefix has odd length, whose middle cannot double to9. All three rows are safe for arbitrary A.

## Restrict to A starting1 with all runs length>=2
This ensures A starts11 and ends22. Then D last digit6, \(a=3\), and the subtraction \(D-a\) has no borrow. The same direct literal reversal of N2 establishes
\[
N_3=(Q-1)(11Q+C-R_{r+1}C)=11H(Q-1),\qquad
H=2E-P+9W,
\]
where \(W=\sum_{j=1}^r \kappa_j10^{j-1}\) is the reflected internal multiplication carry tape of \(C=11E\), high-first cut indexing. This follows from \(R_{r+1}C=11R_rE-99W\). The exact clock is F again.

We give an explicit nonregular payload map. Let \(a_i\in\{0,1\}\) be the bits encoded by input A's 1/2 digits (equivalently by E's 2/7 digits away from its modified first digit). The digits \(w_i=\kappa_{r-i}\) of W satisfy \(w_0=0,w_1=1\), and for \(i\ge2\), adjacent 22 in E forces \(w_i=1\), adjacent77 forces \(w_i=0\), mixed adjacent digits retain the previous bit. This is just the ordinary 11 multiplication of the reflected anti word.
For interior \(i\), the unnormalized coefficient \(2e_i+9w_i\) is \(10(a_i+w_i)+(4-w_i)\). The possible incoming carry from the next coefficient is \(a_{i+1}+w_{i+1}\le2\), which never causes extra normalization overflow. Thus
\[
H_0=6,\quad H_{r-1}=4,\quad
H_i=4+a_{i+1}+w_{i+1}-w_i\in\{4,5\}\quad(1\le i\le r-2).
\]
For runs length>=2 in A, the bit \(H_i-4\) at interior positions is exactly the original a-word with the two adjacent bits at every run boundary exchanged: at a change the last old bit becomes the new bit, then the first new bit becomes the old bit when the carry latch switches, and all others are unchanged. These swaps are disjoint, commute with reflection-complement, and do not touch the endpoints. Hence **exactly** \(H+R_rH=Q+P\) with the same endpoint defect. This statement is not claimed for isolated one-digit runs.

Now \(11H\) has first digit7 (because H starts64/65) and last4. N3 starts7, ends6, so safe. Its low cap subtraction is one borrow: if \(11H=aQ+B\), then \(a=7\), \(D=B-1\) ends3, the preceding digit is at least8, and subtracting a borrows only at the units. The reversed subtraction correction is \(R(D-a)-R(D)=-aP+99P/10\). Thus, by the same exact overlapping-factor reversal,
\[
N_4=11K(Q-1)+99P,
\quad K=2H-P+9W_H,
\]
where \(W_H\) is the reflected carry tape of \(11H\). This clock is genuine G because the prior outer raw sum is 13. N4 starts1, ends3, safe and width \(2r+2\).

## Exact adjacent cap reembedding and one further safe clock

The new K has length \(r+1\), begins119/120/121/122 and ends7. Indeed \(H_0=6,H_{r-1}=4\), \(w_{H,0}=w_{H,1}=0\) (the two low convolution sums are4 and8/9). The unnormalized leading coefficient is11 and the second is8 or10; if the latter is8, the next carry is at least1 because equal next 4 forces the mirrored multiplication carry1, or next5 gives coefficient>=10. All incoming normalization carries are at most2. The last coefficient is \(2\cdot4+9=17\), since the first inner convolution \(6+H_1\ge10\).
It follows \(11K=13Q+B\) with \(4<B<9P\) and B ends7. Substitution into N4 gives the exact **three-slot positive cap state**
\[
M=B-4,\quad L=9P-B,\quad T=M+L=9P-4,\qquad
N_4=13Q^2+MQ+L.
\]
These ordinary cap sums are digitwise carry-free: leading digit sum8, interior9, last6. In particular \(R_r(M)+R_r(L)=R_r(T)=7P-2\). Thus the next actual identity is
\[
N_5=f(N_4)=13Q^2+70Q+(Q-1)(M+100R_r(L))+T-169.
\]
It is F (outer raw sum4). To see it is safe, it suffices to exhibit any high raw sum in N4; an actual nongrowth reverse-add with any internal carry cannot be palindromic, by the reflected carry-tape identity \(f(n)-R(f(n))=99W_{\rm actual}>0\).

If H second digit4, its mirrored penultimate digit5; the penultimate digit of K is1 or0, and the penultimate digit of B is correspondingly8 or7. Hence the inner central raw pair of N4 is \(B_{\rm penult}+3\ge10\).
If H second digit5, its third digit4 (the initial run of A has exactly two1s). Multiplication \(11H\) has equal carries at the two convolution cells with sum9 and preceding sum8/9. With that carry w=0 or1, K ends respectively 097 or087, so B's third-last digit is0 or9. K then starts12, hence \(2\le B_{\rm first}\le5\). The mirrored core pair of N4 has raw sums \(9+B_{\rm first}-B_{\rm third-last}\), \(8+B_{\rm third-last}-B_{\rm first}\); one is at least10 in either case. Therefore N5 is nonpalindromic.

We have five exact safe actual transitions \(GFFGF\) for arbitrary anti-palindromic 1/2 payloads with every run length>=2 and initial1. The first two are valid for arbitrary anti payload r>=4. There is no fixed periodic body hypothesis; it is an exact nonregular finite macro.

## Further direction and scope
The last cap identity is an adjacent, not separated, affine architecture. Its payload changes by \(M\mapsto M+100R_r L=M-100R_rM+100R_rT\), a shifted reverse-subtract map. Literal residue at rank Q−1 is \(9P+9\) at N4 and \(9P-90\) at N5. Neither the next cap-sum recurrence nor rank regeneration has been established. For growing rank by one at a later width gain, repartitioning \(a=100a'+b\), \(M=10m'+d\), gives \(M'=bP+m'\), \(L'=dQ+L\), and the exact linear relation \(L'+10M'=T+bQ+d(Q-1)\); this motivates a changing shift role, not an all-time claim.

Checker blob 0961539296a51b4d2819abb21e4515f8b9607069 audits 1020 unrestricted anti words and 54 run-restricted nonperiodic words, plus 24 larger periodic witnesses. Its finite checks illustrate the equations; the proof above supplies the arbitrary-width algebra. No Lychrel conclusion.
