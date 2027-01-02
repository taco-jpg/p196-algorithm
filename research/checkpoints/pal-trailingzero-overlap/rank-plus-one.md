# Arbitrary high-palindrome overlap and true rank+1 same-fold transfer

This is a finite genuine two-clock transfer, not a closed recurrence. Use f(n)=n+rev(n) with ordinary decimal reversal. Let m>u≥2, A be any decimal palindrome of length m over {5,6}, and start N=10^u A. The first operation is flat and second growing, and all three literal states are nonpalindromic. The second is same-fold with 10P for an exact palindrome P; on a special subfamily there is an alternative same-fold representative of trailing rank u+1 (strict gain, rather than losing rank to1).

## General map
Use digit polynomials low-first, formal x. Let l=m+u and S=(1+x^u)A be the first raw sum, symmetric of length l. Its raw coefficients outside the overlap u..m−1 are 5 or6, inside are 10..12. Thus the actual binary outgoing carry polynomial is C=sum_{i=u}^{m−1} x^i, with no leading carry. The first literal row is the normalized digit polynomial S+(x−10)C; C is symmetric in width l, and reversing the first row gives S+(x^−1−10)C. Therefore the second raw sum U=2S+(x+x^−1−20)C is symmetric of length l. Outside overlap U digits10..13, inside U digits0..6. Its exact outgoing carry is D=sum_{i=0}^{u−1}x^i + sum_{i=m}^{l−1}x^i, also symmetric of length l and with last carry1. For U outside overlap the output carry is1 irrespective incoming; inside U≤6, carry0. Both actual widths are l then l+1 as claimed. The actual second row is U+(x−10)D with width l+1. In width l+1 reversal is xU+(1−10x)D, so its raw sum is (1+x)P where P=U−9D is a legal palindrome: coefficients outside overlap 1..4 and inside0..6. This is precisely the full raw sum of 10P, which also has true width l+1. No normalization of virtual digits is needed. Safety: N ends0, starts5/6; first literal row differs from its exact reversal by numeric (10−1/10)C(10)>0; second row leading1, LSD 0 or2 (since u≥2 ensures no extra C at index0); hence all nonpal. 10P also nonpal.

## Larger rank
Choose k=u−1≥2, s=k+2=u+1, j≥0, w=(2j+1)s+1. Let A=5^u 6^(u+w) 5^u, m=3u+w. General map above gives
P=1^k 23 4^k 6^w 4^k 32 1^k.
Define L=1 2^(k−1) 35 6^k and
Q=L (77 6^k 55 6^k)^j 77 rev(L).
All are genuine decimal strings; Q palindrome (center alternating 77,55 markers, begins and ends with77). The key coefficient identity (1+x)P=(1+x^s)Q holds as formal polynomials. Thus 10^s Q has trailing rank s=u+1 exactly and same full raw sum as actual f²(N). Width check: f²(N) has width 4u+w+1=4k+6+(2j+1)s, Q has length4k+6+2js, difference s. All true parity centers are included automatically; the representative has leading1 ending0, nonpal. No claim of literal numerical divisibility by 10^(u+1) for f²(N), only exact coalescent rank.

Proof of identity: define ΔW=(1−x)W. Endpoint polynomial for P is
ΔP=1+x^k+x^(k+1)+x^(k+2)+2x^(2k+2)−2x^(2k+w+2)−x^(3k+w+2)−x^(3k+w+3)−x^(3k+w+4)−x^(4k+w+4).
Reduce mod 1+x^s, put x^k=−x^−2 (x invertible), giving (1−x)x^−2(1+x^(w−1)), zero because w−1 is odd multiple s. The fully constructive quotient is Q above, not merely divisibility. For exact coefficient check set h=2js, ℓ=2k+2, T=77 6^k 55 6^k, R=77 rev(L); write all strings low-first (P and Q are symmetric). Concatenation Δ(AB)=ΔA+x^len(A)ΔB. For repetition,
(1−x^(2s))ΔQ=(1−x^(2s))ΔL+x^ℓ(1−x^h)ΔT+x^(ℓ+h)(1−x^(2s))ΔR.
Substitute endpoint expressions of L,T,R and multiply by1+x^s. The symbolic checker compares exactly the resulting coefficients to (1−x^(2s))(1+x)ΔP, treating monomial exponents as formal affine triples a*k+b*h+c with w=k+h+3. Equality of these finite dictionaries implies equality for all parameters; cancel nonzero factors in the polynomial integral domain. This is an exact symbolic proof, not interpolation.

The dependency-free JS checker also verifies 186 literal rank-gain cases (k2..32,j0..5) and 3348 arbitrary pal {5,6} cases (m3..13 and 2≤u<m), original actual reversals, parity and folds, widths, and safety. The same-next relation does not give an actual recurrent source: Q head1 rather than5/6, and restoring the high palindrome with growing ranks remains open. No all-time claim.
