# Constant-count even-to-odd minus-rank crossing

A literal two-clock safe rank+1 edge with width gain only one digit.
This is an actual finite component relation, not yet part of a proved
recurrent family.

Let t≥1, T=10^t, R=T², J=(T−1)/9 and d in {1,…,9}. Put H=J+d−1,
A=HT, and N=(R−1)(R+A+1). A is the width-2t word
`1^(t−1) d 0^t`. N has true width4t+1 and literal blocks
`1 | H−1 | T−1 | T−H−1 | T−1`, each block after the leading
single digit padded to width t.

For t≥2 its original first sum is independent of d:

```
F(N)=11T^4 + (J−2)T^3 + (8J+1)T² + (T−J−10)T + J−1.
```

The literal word is leading 11 followed by the four width-t blocks
J−2, 8J+1, T−J−10, J−1; true width4t+2. On the first sum, the exact
base-T carries are d,10,10−d,10,0. In the second calculation compare
the raw numeric sum to 11Q (below); the signed carries are
89,90,1,−11,0, each with exact preceding/following block relation
in the Lean proof.

```
Q = literal palindrome 1^t 8^t 9 8^t 1^t
  = (10R−1)((T+8)J+1),
F²(N) = 11Q = F(10Q).
```

The original source, first image, second image and 10Q are nonpalindromic;
their widths are respectively4t+1,4t+2,4t+2,4t+2. In particular the
palindrome Q is only a quotient, not an encountered original state.
Its preceding rank-1 padded state 10Q has raw adjacent sum at least10
and no overflow, so original flat-palindrome criterion guarantees
11Q is nonpalindromic. The t=1 initial source (all d1..9), 109890,
208791 and 189810 are independently certified in Lean.

The new factor M_(2t+1)=10^(2t+1)−1 appears after exactly two original
clocks. The source uses a constant number of padded blocks, unlike
adjacent-rank constructions whose stock requires quadratically growing
width. Neither this observation nor the finite edge by itself proves
that the new rank role is connected to the next parameter. That
reciprocal actual relation remains missing.

- `lean/P196/Foundations/ConstantRankCrossing.lean`: original step,
  palindrome, and decimalLength definitions; all t≥2 symbolically and
  t=1 finite exact cases.
- `check.js`: literal safe clock/width/factor regression in 72 cases
  (216 actual evaluations), not a finite-horizon inference.
