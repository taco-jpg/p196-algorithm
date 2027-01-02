# Arbitrary high-adjacent palindromic payload: actual retained rank gain

**Scope:** all-width original decimal G,F bridge with arbitrary (not necessarily repeating) palindromic high-adjacent payload. Rank+1 factor gained and retained across the next actual flat clock, no palindrome in the three rows. No recurrence or Lychrel proof. This extends the narrower alternating 747...747 overflow result in this folder.

Let P be a true p-digit palindrome, leading digit d in6..9, with every pair of adjacent digits having sum at least10. Let W=10^p, X=10^5 W, Y=10X, C=W−1−P (digitwise nine-complement, padded to p). In particular this admits arbitrary palindromic tapes of digits6..9, with independent positions in a half-word. Use the original guard:
\[
b=3X/10+23,\quad V=400W+100P+17,\quad B=b+V+1,\quad N_0=(X-1)(bX+B).
\]
The original rank+1 factor release already verified in blob bf9b8e9211d5edd7762a8f13e6efda2eebf8e29e gives N1=(Y−1)Q, Q=`125|C|61|984|P|38`, exact G.

## Arbitrary overflow and reversal correction

Put U to be the p−1-digit palindrome of adjacent sums of P minus9. The initial guard reembedding has new quotient middle payload 11P+4(W+1), a symmetric raw coefficient word all >=10. The original normalization carries1 throughout, including a genuine new leading1; the resulting trimmed payload has true p+1 digits
\[
Q_0=11P-6W+4=\texttt{(d-5)}\mid U\mid\texttt{(d-6)}.
\]
Since U is palindromic, ordinary reversal of this padded p+1 digit word is exactly R(Q0)=Q0+1−W, independent of the nonperiodic interior. The full literal N1 and reversal are therefore, with all widths exact,
```
N1    = 125 | C | 61972 | Q0      | 18015 | C | 62
R(N1) =  26 | C | 51081 | R(Q0)   | 27916 | C | 521.
```
Expanding these concatenations in W, using C=W−1−P and the displayed Q0 formula, gives the exact original N2=N1+R(N1):
\[
N_2=(Y-1)[3960000000W^2-52718600W+517-1100(X-1)P].
\]
So the newly gained factor Y−1 is **literally retained** across this actual F for every such payload. Group its quotient at rank Y:
\[
\begin{aligned}
b_2&=3960W-110P-53,\\
B_2&=281400W+1100P+517,\\
V_2&=B_2-b_2-1=277440W+1210P+569.
\end{aligned}
\]
These are true quotient blocks (B2 in [0,Y)), not padded fictitious original widths.

## Original safety and width

N0 has leading/units digits3/9 (as in the exact source release); N1 has1/2. Their actual widths are3p+15 and3p+16. For N2, N1's outer mirrored raw sums through position p+4 are all <=9: C begins/ends with 9−d<=3 and adjacent sums of C are <=8. At exact mirrored position p+4 the raw sum is1; the next inward raw sum is17 because of the literal guards. From the high side the digit at this raw-one pair receives carry1 and becomes2; from the reflected low side all preceding columns carry0 and it becomes1. This is a genuine nonpalindromic digit disparity, independent of interior payload and true center. The leading raw sum3 plus carry<=1 ensures no width growth at this second clock. Hence actual calendar GF and no palindrome in these three rows.

The executable checks 55 actual literal instances across variable p, both parities and nonperiodic palindromic payloads, validates the original reverse-add, Q0 and reversal, widths, guard mismatch, and exact quotient. The all-parameter proof is the exact raw carry normalization and signed polynomial expansion, not extrapolation from finite samples.

## Remaining gap

This broadens the positive retained-factor family substantially beyond the alternating payload (that particular payload's next natural width event was separately analyzed). It does not show an actual return to an earlier family at larger rank. To prove existence one still needs a true role renewal preserving/rebuilding the payload and its finite guards indefinitely; a same-next alias is an alternative representative only and cannot be counted as an actual forward step.
