# Rank-birth scale-eleven companion

Use the definitions and guard of one-column-rank-birth.md: t>=2, t<lambda<=2t, X=10^t, Y=10^lambda, d=lambda+2t, a=d-t, b=2t. The exact rank-birth target F is 99E, where E is the literal binary string 1^a 0^d 1^t 0^b.

Let n=9E. Actual n has width m=2d+2t and trailing b zeros. Since multiplying binary E by9 introduces no digit carries, rev(n)=9 R_m(E) with actual reversal (leading zeros of the reversed padded tape do not change its value). Therefore f(n)=9P where P=E+R_m(E) is literal PAL, digits 0/1/2. Put h=lambda-t (1<=h<=t). Low-first P is
1^b 2^h 1^(t-h) 0^(2lambda) 1^(t-h) 2^h 1^b.

The lag-one borrow in (10-1)P has sign controlled by successive digits of P. It starts1 on the initial rise 0->1, remains1 through the first1/2 plateau, clears on the first decrease (or the immediate decrease2->0 if t=h), then starts again on the second rise0->1 or 0->2, and clears on the last decrease2->1. Hence the outgoing borrow bits on the P positions are literally 1^a 0^d 1^t 0^b, low-first, and the top outgoing borrow is0. The top normalized digit is1, so 9P has true width m+1, not a virtual padded top. Reversal of the signed lag-one coefficients of the pal P negates the signed value; the carry adjustment gives f(9P)=99 B*, where B* is the reflected internal borrow tape. Here B* is exactly the original E. Equivalently one can sum the literal block formula via actual decimal reversal.

Thus f²(n)=99E=11n=F. The three actual sources n,9P,F are nonpalindromic: n,F end zero; 9P has first digit1, last9. Their true widths are m,m+1,m+2, so this connects n with the already-verified rank-birth source D by actual shared descendant F. This is finite scale11 only, not a repeated scale law or a claim that multiplying components by11 preserves connectivity.

RankBirthScaleEleven.lean proves the original actual two-clock result, numeric factor11, safety and widths for the special lambda=2t-1,t>=3 using the already verified Fword of OneColumnRankBirth.lean; no assumptions or changed reverse-and-add. General t/lambda arithmetic above is checked in the companion literal checker below.