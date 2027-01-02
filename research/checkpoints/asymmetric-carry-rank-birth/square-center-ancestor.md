# Literal reverse-square central-nine ancestor

Let (s\ge2), (X=10^s), and (K=(10X-1)^2).
The literal number

[
N=5X^2-X+5
]

has true width (2s+1), paired digit sums (9^s), and center raw digit sum 18. Exact reversal gives (\operatorname{rev}(N)=5X^2+10X-6), so

[
f(N)=10X^2+9X-1=\operatorname{rev}(K).
]

Both (K) and its true reversal are nonpalindromic and have nonzero outer digits, hence share the same original next iterate. The source (N) is nonpalindromic, and the original safe component contains both (K) and (N).

For odd (s=2u+1\ge3), another genuine source is the trailing-zero Pal4 role

[
10P_4,\qquad P_4=\texttt{(45)^u 99 (54)^u}.
]

Its first iterate is the literal word `5 0^(s-2) 5 9 4 9^(s-2) 4`, which has the same paired digit sums and true center as (N), and is nonpalindromic. Thus its second actual iterate is exactly the same literal reversal of (K), and the two safe clocks connect it into that square component.

The adjacent source `SquareCenterAncestor.lean` exact blob `f2422f83869bfa48514d96047fae59055e102afc` passed independent strict Lean 4.19 and the official kernel checker, with four printed endpoints using only standard axioms. The formal proof uses true literal digit blocks and exact polynomial coefficients for the repeated two-digit stock.

**Scope:** This is a finite family of actual ancestors into the next square. Although (N=5(X-1)^2+9X), the lower-center comparator (5(X-1)^2) has center raw 0 and reaches a palindrome immediately. The arithmetic correction does not connect their safe components. No rank-increasing recurrence is asserted.
