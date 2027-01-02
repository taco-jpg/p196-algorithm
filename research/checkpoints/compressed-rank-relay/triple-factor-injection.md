# Triple-minus overlap multiplier injection

**Scope:** a verified finite safe component edge, including actual true-width growth by one. No repeatable rank increase, unbounded component, or Lychrel seed follows.

For integers 3≤s≤h, let T=10^h, H0=T−1, U=10^(s−2), L=10U, K=100U=10^s, V=T/10. Put
[
Q=(T^2-1)(T-1)^2=H_0[T^3+1-(T^2+T)].
]
For n=5U Q, there is an exact literal involutive reversal:
[
\operatorname{rev}(f^2(n))=(K-1)Q=:n',\qquad\operatorname{rev}(n')=f^2(n).
]
Thus f³(n)=f(n'), with actual safe connecting paths and source widths 4h+s−1 and 4h+s respectively.

## Exact base-T normalization

The following five-block lists are least-significant-first. The first four blocks each use padded width h; final blocks carry the indicated actual cap width.

| row | low-first blocks | top width |
|---|---|---:|
| n | T−5U, L−1, 0, T−L, 5U−1 | s−1 |
| R(n) | T−6, 0, 0, T−1, 5 | unpadded width 1 |
| f(n) | T−5U−6, L, 0, T−L−1, 5U+5 | s−1 |
| R(f(n)) | 9V−(5U−5), L−1, V, T−L, 5U−6 | s−1 |
| f²(n) | 9V−L−1, 2L, V, T−2L−1, L | s |

In each of the first two sums, precisely the low and fourth blocks carry into their successor. The reverse rows follow from real padded decimal reversal, e.g. the first cap reverses 5U−1 to L−6 and the second reverses 5U+5 to itself. For the last row R(L)=1 as a width-s block; R_h(2L)=2·10^(h−s), R_h(V)=1, and R_h(V+L)=1+10^(h−s), valid even when h=s. Complementing the low and fourth blocks gives
[
\operatorname{rev}(f^2(n))=(K-1)T^4-(2K-2)T^3+(2K-2)T-(K-1)=(K-1)Q.
]
In the equality boundary h=s, the final reversed expression normalizes with an additional inner borrow; the polynomial identity already comes from the exact physical reversal, so no inappropriate separated-block approximation is used.

The source, first image, and second image have units digits 0,4,9 respectively, while their reversals have units digits 4,5,1. All are nonpalindromic; the second image has true width 4h+s, and its reverse has the same width as it ends9. Its reverse is nonpalindromic by involution. Their common next ends0, is positive, and has true width 4h+s+1 (their leading digits 1 and 9 sum to 10). No path passes through a palindrome.

Example h=4,s=3: n=499900000000999950, n'=9988002000019979001, common next=10997801100021987900.

The independent literal checker `triple-factor-injection.js`, blob `08909060bf0cf6615644ac6a1d31e1e90c724129`, reports PASS561 pairs 3≤s≤h≤35, 2805 safe rows, both exact reversal equalities. The proof covers all guarded parameters; the finite checker is a separate regression test.

## Remaining obstacle

The edge injects an arbitrary factor 10^s−1 in a guarded scalar amplitude of the equal-inner triple Q. Factor acquisition alone is not an unbounded safe component: in the product with factor exponents {h,h,2h,s}, an independent actual same-component relation is needed to transport the newly injected factor to another rank role. The plus-factor analogue, different inner ranks, and parameter permutation require separate exact physical proofs. No scaling covariance or recurrence is assumed.

Exact Lean `TripleFactorInjection.lean` blob `65708c7beba1cf08b4e6458179874eea7a1b3790` independently strict Lean4.19 and official lean4checker PASS 13 endpoints, all standard propext/Classical.choice/Quot.sound. Includes true h=s boundary, involutive original reversal, actual common next, safe intermediates and exact widths.
