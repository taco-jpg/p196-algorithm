# Decorated anti-mask rank corridor and a binary-palindrome entry

Let \(f(n)=n+\operatorname{rev}(n)\) with the ordinary, unpadded decimal reversal. Write \(K(A,B)=(10^A-1)(10^B-1)\). For integers \(a>b\ge2\), \(L=a+b\), \(H=10^a\), \(P=10^b\), \(U=10^{L-1}\), put \(D_c=10^L-P+c\) for \(1\le c\le9\).

For every \(0\le t\le b-1\), \(1\le\lambda\le9\), put \(A=a+t,\ B=b-t\) and
\[
N_{t,\lambda}=\lambda K(A,B)/9+H.
\]
These are integers. Their actual decimal words, high to low, are exactly
\[
\lambda^B\,0^t\,9^{a-B}\,(9-\lambda)^{B-1}\,(10-\lambda).
\]
Here superscripts on digits denote repetitions, not powers; the final parenthesized expression is one digit. To see this, use \(C=\lambda(10^B-1)/9\), \(D=C-1\), and write \((10^A-1)C=D10^A+(10^A-1-D)\). The padded upper block \(D\) has digits \(\lambda^{B-1}(\lambda-1)\); the lower block has digits \(9^{A-B}(9-\lambda)^{B-1}(10-\lambda)\). Addition of \(10^a\) clears its top \(t\) nines and increments the upper-block units. For \(t=0\) it directly increments the upper-block units. Even in the exceptional pre-decoration case \(B=\lambda=1\) the resulting first digit is 1, so the actual width is \(L\).

Thus the full reflected pair-sum word is exactly
\[
10\,9^{b-1}\,18^{a-b}\,9^{b-1}\,10.
\]
There are \(B-1\) pairs of sum 9 from the upper and lower digit caps, then \(t\) such pairs from the zeros against nines. Since \(a>b\), the remaining central nines have length \(a-b\); for odd width their true central digit is 9. In particular all \(N_{t,\lambda}\) are nonpalindromic because \(b-1>0\) gives an odd reflected sum. No virtual padding is used.

Every \(N_{t,\lambda}\) has the same folded word as \(D_1\), hence
\(f(N_{t,\lambda})=11U+H-P=f(D_1)\).
This common successor has leading digit 1 and units 0, so is nonpalindromic. At \(t=b-1\) this corridor includes every simple rank-one alias \(\lambda(U-1)+H\).

More generally, for \(\lambda\ge c\), \(N_{t,\lambda}+c-1\) increases the units digit without carry. For \(\lambda\le10-c\), \(N_{t,\lambda}+(c-1)U\) increases the leading digit without carry. Either construction changes just the two symmetric endpoint sums to \(9+c\), so shares the actual folded word and next value of \(D_c\):
\[
f(D_c)=(10+c)U+H-P+c-1.
\]
All sources are nonpalindromic by their interior odd sum. The common successor is nonpalindromic: it begins \(1,c\), ends \(0,c-1\), with \(b\ge2\); if its first and last digit agree then \(c=2\), and the second pair differs.

## Binary-palindrome entry in residue zero

Assume additionally \(b\ge3\), \(a-b\ge2\) and take \(c=9\). Put
\[
E=U+1+(H-P)/9.
\]
Its literal digits are \(1\,0^{b-1}\,1^{a-b}\,0^{b-1}\,1\); it is a binary palindrome. The independent sparse decorated identity gives \(f^2(D_9)=99E\). Directly, \(f(D_9)=19U+H-P+8\) has true width \(L+1\), and its reverse is \(80U+10H-10P+91\) (reverse the literal prefix 19, inner block \(H-P\), and final digit 8). Thus the second-step identity follows with exact ordinary reversal.

There is a genuine independent one-clock entrance \(81E\to99E\). Indeed \(81E=81U+81+81P\,R_{a-b}\), where \(R_m=(10^m-1)/9\). The end blocks 81 and the middle block \(81R_m=9(10^m-1)=8\,9^{m-1}\,1\) are separated by positive zero gaps, because \(b\ge3\). The true width is \(L+1\); reversing sends both end blocks 81 to 18 and the middle block to \(18R_m=1\,9^{m-1}\,8\), at exactly the same positions. Hence \(\operatorname{rev}(81E)=18E\). The two source paths \(D_9\to f(D_9)\to99E\) and \(81E\to99E\) have only nonpalindromic vertices: the first two follow above, \(81E\) starts 8 ends 1, and \(99E\) has unequal mirrored center-run boundary digits. Its end blocks 99 are unchanged by reflection but the central literal block \(10\,9^{m-2}\,89=99R_m\) has true width \(m+2\), and reflection sends its starting exponent \(b\) to \(b-1\). Both separated central blocks have nonzero units, so their different starting exponents preclude equality.

This establishes fixed-width rank redistribution and an unequal-age binary palindrome quotient entrance. It does **not** establish a repeated net-width-growth component or an infinite nonpalindromic trajectory.