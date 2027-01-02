# Palindromic overlap quotient: next-square component

Let (s\ge2), (X=10^s). Take any literal palindrome (C) of true width (s+2) with first digits (a,b) satisfying (1\le a<b\le9). The remaining (s-2) internal digits are an arbitrary padded palindrome. Then

[
N=(X-1)C
]

has true width (2s+2), is nonpalindromic, and satisfies the exact original identity

[
f(N)=110X^2-11X=f((10X-1)^2).
]

In particular the original safe component of the next square contains every such (N).

## Numeric proof

Write (C=AX+B), (A=10a+b), (E=10b+a), and (B=100z+E), where (z) is an arbitrary padded palindromic interior. Put (W=10^{s-2}), so (X=100W). The rising endpoint digits ensure (B\ge A+1). The literal normalized low-to-high blocks of (N) are

[
[X-B,\ B-A-1,\ A]
]

with widths (s,s,2). The first block reverses by the complement identity applied to (B-1), whose low two digits are (10b+a-1). The middle block reverses without a borrow across its low two digits, because (E-A-1=9(b-a)-1\ge0); the reversed two-digit adjustment is (89-9(b-a)). Exact block reversal and the palindrome relation for (z) cancel the interior terms, giving the stated polynomial identity. The source cannot be a palindrome: its final two digits are (100-E), while the final two digits of its reversal are (E); equality would force (E=50), contradicting the stipulated positive last digit (a).

The adjacent `PalQuotientNextSquare.lean` exact blob `877eb1f8c0af7dd66bb01e6d63c49085427ebdf6` passed independent strict Lean 4.19 elaboration and the official kernel checker, seven printed endpoints, only standard axioms. Width, palindrome of (C), normalized literal source, original reversal/addition, nonpalindrome of (N), and the original safe-component membership are all formalized.

## Connection still missing

The four scaled-square sources (c(X-1)^2), (c=19,28,37,46), are special cases: (C=c(X-1)) is the palindrome having first two digits (a,b) with (a+b=9), (a<b), and an all-nine interior. This theorem permits an arbitrary palindromic interior and arbitrary rising first pair.

To establish diagonal component growth, it would suffice to connect **any** such (N=(X-1)C) to the old square ((X-1)^2) via a true finite safe path. That separate earlier-component attachment has not been found. In particular neither divisibility nor scaling a known component edge proves it. This result is an all-parameter finite family in the next-square component, not a recurrence or a Lychrel-number existence proof.
