# Safe opposite-sign first-overlap crossing: minus 6s, plus 7s

This is a finite, actual reverse-and-add component edge (not a Lychrel
construction or a rank-renewal theorem). It is distinct from the plus 3s to
minus 4s crossing. Here the old minus factor **survives**. No connection to
the same family at a larger parameter has been proved.

Let s≥2, T=10^s, B=T−1, Q=T^6, and let H be any padded s-digit word.
Write A in s-digit blocks, most significant first, as
`B | H | B | 0 | reverse_s(H) | 0`. Define

```
n0 = (Q−1)(A+1)
C = B(1+T²+T⁴)
P = C(1+T⁷)
n2 = 11P.
```

The literal n0 is A|comp_{6s}(A), of width 12s. If it were a palindrome,
each digit of H would equal 9 minus itself at its reflected position, an
impossibility. The first original reverse-add gives

`n1 = (Q−1)(Q+1+D)` where D=A−R_{6s}(A)
=B(T⁵+T³−T²−1), independently of H.

Its literal base-T blocks, low first, are
`[T−2,0,B,1,B,0,0,B,0,T−2,0,B]`, followed by a single leading decimal 1.
Indeed, the unnormalized sum of n0 and its ordinary reversal has blocks
`[2B,B,2B,0,B,0,0,B,0,2B,B,2B]`, with outgoing carries
`[1,1,1,0,0,0,0,0,0,1,1,1]`. Therefore n1 is exactly 12s+1 digits,
starts 1 and ends 8. The true reversed n1 is 1+10 times its reversed
12-block tape, not a padded base-T reversal. Let q=T/10 and Lr=9q−1,
the padded reversal of T−2. Then the second unnormalized sum has entries
`[T−2+10B+1,0,B+10Lr,1,11B,0,0,11B,10q,T−2+10B,0,B+10Lr,1]`.
Relative to the target tape with coefficient 11B at indices 0,2,4,7,9,11,
the signed carries are −1 after indices 2 and 11 and +1 after index 8,
each canceled by the next column. Thus f(n1)=11P literally.

The six 9-runs of P start at indices 0,2s,4s,7s,9s,11s, each of length s.
They are reflected in the true width 12s, so P is a literal palindrome and
f(10P)=11P=n2. The normalized run 11B has width s+2 and ordinary reversal
99B. The gaps between the six runs are at least s≥2, so no normalized
runs overlap. Consequently n2 has true width 12s+2 and R(n2)=99P; hence
it is nonpalindromic. The repick 10P has width 12s+1 and is also nonpal.
Its common next is the same positive integer, not solely a folded
equivalence. In particular all four vertices are joined by safe original
edges. Moreover

```
P = (T⁷+1)C
P = (T⁶−1)(1+TC).
```

The second identity follows from (T+1)C=T⁶−1 and
(T+1)(1+TC)=T⁷+1. This explicitly prevents interpreting the new plus
factor as release of the old minus factor.

Compare the minimal formal-looking case with a single 9-run, in which
A=B T and n0=9^s 0^(2s) 9^s is already a palindrome. The present six-block
A introduces an arbitrary reflected-equal H region and avoids this trap
while preserving the exact original two-clock plus crossing.

## Verification

- `lean/P196/Foundations/PlusRankCrossing.lean`: all-param proof from the
  original numerical step, palindrome and width definitions. The central
  two-clock normalization uses an exact finite block relation with
  signed carry represented by a pair of natural debts. No bounded
  trajectory inference.
- `check.js`: 28 literal all-formula regression cases (112 original
  evaluations), including safety and true widths.
