# Non-disjoint rank doubling by a separated stride-borrow run

This is an original two-clock all-parameter factor transfer, with arbitrary rank and arbitrary stock lengths. It does **not** close the orbit recurrence.

## Parameters and literal source

Let p≥3, Q=10^p, R=Q², u≥3 odd, w≥2 even, X=Q^u, Y=Q^w, S=(X−1)/(Q−1), d=p(2u+w).

Use the following genuine p-digit block Δ (exponents denote repeated digits):

- Odd p=2h+1: Δ = 35(45)^(h−1)6.
- Even p=2h: Δ = 2·4^(h−1)·5^(h−1)·8.

Let rev_p mean padded p-digit reversal and L=11Q/10−rev_p(Δ). The first and last digits of Δ are nonzero, so subtraction from 11Q/10 takes each interior digit x to 9−x and each endpoint x to 10−x. Therefore L is a genuine p-digit block and rev_p(L)=11Q/10−Δ. Direct digit sums give

    Δ + rev_p(Δ) = 11Q/10 − (Q+1)/11    for odd p,
                    11Q/10               for even p.

In the odd case, this can also be checked by observing that the raw symmetric digit sums of Δ are outer 9, followed by alternating 10,8,10,8,... and final 9. Their numerical value is 11Q/10−(Q+1)/11 by the geometric sum. In the even case, the outer sum10 and all inner sums9 give 11Q/10. Consequently L−Δ=(Q+1)/11 for odd p, and L=Δ for even p.

Set H0=Δ XYS, so H0 is the literal base-Q word Δ^u 0^(u+w). Take the ordinary positive integer N0=(Q−1)(H0+1).

## Exact stride-borrow rule

For any H with canonical decimal width d_H, write its digits h_i from least significant (extend by zero outside the width). The raw signed columns of (Q−1)(H+1) are

    a_i = h_(i−p) − h_i + 9 [i<p].

From incoming borrow b_i, the actual normalized digit is a_i−b_i+10 b_(i+1), where b_(i+1)=1 iff a_i−b_i<0, with b_0=0. If the high tail clears the borrow and the width is exactly d_H+p, ordinary reversal gives the identity

    rev((Q−1)(H+1)) = (Q−1)(10^d_H − rev(H)) + 99 W,
    W = sum_{i=1}^{d_H+p−1} b_i 10^(d_H+p−1−i).

Indeed reversing the signed raw columns contributes (Q−1)(10^d_H−rev(H)); reversing each borrow correction −b_i+10b_(i+1) contributes 99 times its corresponding reversed place. This is the literal original decimal reversal, not padded reversal of a smaller numeral: the width guard is checked below.

## First exact clock

For H0, all borrow bits are zero until index p(u+w)+1. The first nonzero Δ digit at original position p(u+w) compares with zero and starts the borrow. It persists through exactly the u high blocks (first block positive digits; then equal shifted Δ blocks), and clears at position d, where the high-tail digit of Δ is nonzero. Thus the **borrow bits** equal one precisely at indices p(u+w)+1,...,d, an interval of length pu. The highest digit of the product is the first digit of Δ, nonzero, so N0 has true width d+p.

Here W=(Q/10)(X−1)/9. Also rev(H0)=rev_p(Δ) S, with the original leading zero reversal interpreted numerically. The first true reverse-and-add is then exactly N1=(Q−1)(H1+1), with

    H1 = X²Y + Δ XYS + LS
       = literal 1 | Δ^u | 0^w | L^u.

This is an arbitrary-width, overlapping quotient, not a disjoint two-block complement.

## Second exact clock

H1 has width d+1. Its low L blocks and middle zero blocks cause no borrow. The same high Δ interval as above starts the borrow at the same position p(u+w)+1, persists through index d, and clears at the top digit 1 at position d: its raw difference is units(Δ)−1≥1, since units(Δ) is 6 or 8. The rest of the high tail has no borrow, with leading digit 1, so true product width is d+p+1. The borrow bits again form exactly the same interval, and W=Q(X−1)/9 (the extra width shifts the reversed place by one decimal).

The actual reversal of H1 is

    rev(H1) = 10 rev_p(L) XYS + 10 rev_p(Δ) S + 1.

Substituting in the stride-borrow identity and adding N1 gives the literal N2=F(N1), where F(n)=n+rev(n), as

    N2 = 11[(Q−1) X²Y + (Δ−Q) XY(X−1) + L(X−1)]
       = 11[(Δ−1) X²Y + (Q−Δ) XY + LX − L].

No arbitrary chosen growth flag is used. The first clock grows by one real decimal digit; the second is flat as verified below.

## Exact rank doubling and resulting three-stock quotient

Since X=Q^u with u odd, and Y=Q^w with w even, modulo Q+1 we have X=−1, Y=1 and S=1. The first line for N2 gives

    N2/(Q−1) ≡ 11(L−Δ) ≡ 0 (mod Q+1).

Hence N2 is genuinely divisible by R−1=10^(2p)−1. This works for both parities of p.

More precisely put a=(u−1)/2, b=w/2, S_j(R)=(R^j−1)/(R−1), and

    A=11(Δ−1), B=11Q(Q−Δ), C=11QL.

Then ordinary geometric division gives the entire new rank-R quotient

    H2=N2/(R−1)−1
      = A S_(2a+b+1)(R) + B S_(a+b)(R) + C S_a(R) + κ,
      κ=11 for odd p, 10 for even p.

To check the constant, evaluate the polynomial numerator A R^(2a+b+1)+B R^(a+b)+C R^a−11L at R=1 (treat Q fixed): A+B+C−11L=11(R−1)+11(Q−1)(L−Δ), equal to 12(R−1) for odd p or 11(R−1) for even p. Subtracting 1 gives κ. Thus H2 has three independent repeated base-R coefficient intervals (and fixed boundary normalizations), not the two-stock Δ^u0^(u+w) source.

## All-parameter nonpalindromicity at all three real rows

- N0 has leading digit of Δ (3 or 2) and units9; the high tail borrow cleared as proved above.
- N1 has leading1, and its low p digits are the digitwise complement of L. For odd p, L ends7, so N1 units2, different. For even p, L=Δ ends58, so the final two digits of N1 are41, whereas its leading two digits are12: the high tail borrow cleared at d and high prefix of H1 begins12. Thus N1 is nonpalindromic.
- N2 has leading coefficient A=11(Δ−1) followed by a positive remainder less than X²Y: the remaining expression 11[(Q−Δ) XY + LX−L] lies between 0 and 22QXY<X²Y because u≥3. A has p+1 digits. Hence N2 has width d+p+1, a true flat second clock. Its low p digits are the residue of −11L, since every other term is a multiple of X.
  - Odd p: A starts39 (the final 5+5 in 11(Δ−1) produces a carry through every alternating adjacent sum9, reaching the initial 3+5). L ends47, so −11L ends83. The second outer digits are 9 and 8.
  - Even p=2h: for h=2, the leading h digits of A are 27. For h≥3 they are 26·8^(h−3)·9. This follows from ordinary adjacent addition by 11: carries from the ending7 of Δ−1 pass through the 5-run and the boundary4+5=9, but stop at the preceding 4+4=8 (or 2+4=6 when h=2). Meanwhile L=Δ ends 5^(h−1)8, so 11L ends 1^(h−2)38 and −11L ends 8^(h−2)62 modulo 10^h. Reversing that low suffix gives 26·8^(h−2), which differs in its final digit from the leading h-digit prefix of A. Thus N2 is nonpalindromic for every h≥2.

All three rows are safe, with two genuine decimal clocks. No conclusion about clocks after N2 is made; the new three-level quotient must be recharged or recoded for an actual all-time proof.

## Replay

The companion JS verifies the signed arithmetic identity using every true decimal borrow column, both exact borrow-interval gates, ordinary reversal, exact quotient formula, true widths, rank doubling and all three nonpalindromic rows. It defaults to 135 parameter choices p=3…17, u∈{3,5,9}, w∈{2,4,8}; these finite diagnostics supplement the all-parameter algebra above. Run using Node (no packages).

Literal example p3,u3,w2:

    N0=355999999644000000000000999
    N1=1354999999644000447000000552
    N2=3905000007084004916999995083
    H2=3905003912087917004916

No Lean proof is claimed.
