# Asymmetric physical +1 rank contact

**Finite actual same-component edge, not a recurrence.** All theorems in `AsymmetricRankContact.lean` use the original decimal reverse-and-add (`step`), canonical true-width reversal, and original `Palindrome`. The original Lean 4.19 compilation and official kernel replay of exact source blob d173271e4f3a7802b5c8b74fc9b2ca9b2cacc8c5 passed; all six printed endpoints depend only on `propext` and `Quot.sound`. The module imports `CompressedRankBridge` and `P196.Foundations.PalHighTailAlias` (previous original verified providers).

## Formula

Set physical h≥3, T=10^h, R=T/10, U=T², M=U−1, P=10U−1. For integers 1≤β<α≤9,

```text
A = αT+α+1
B = 10(βT+β+11)
N = M[A(U+1)−BR].
Y = P(T³+RT−T+1).
Z = P(T³+99T+1).
C = 110T⁵−99T⁴+979T³+1089RT−99T.
```

Actual literal identities: f(N)=Y and f(Y)=f(Z)=C. True widths are respectively 5h+1, 5h+2, 5h+2, 5h+3, and all four numbers are nonpalindromic. The exact source digit blocks, **least significant first**, at width h except for the final indicated cap:

```text
N: [T−α−1, β+10−α, β, T−β−11, α−β, α (width 1)]
Y: [T−1, 9R, 9, T−11, 0, 10 (width 2)]
Z: [T−1, T−100, 9, 989, 0, 10 (width 2)]
C: [0, 9R−99, 108, 979, T−99, 109 (width 3)]
```

The Lean index h is offset by 3 from the physical exponent above. The proof checks full blocks, explicit padded reversals, positive arithmetic balances, and exact true widths. Since 10Y = 99+M[100T³+10T(T−1)+109], the original factor M is lost, while P divides Y. This is an actual physical +1 rank event. The new same-next repick from Y to Z does **not** give a recurrence: both converge at C; the literal new factor is also lost there (10C mod P = 99, directly checked algebraically and in the replay).

The separate `check.cjs` is only a finite independent literal replay (504 parameter instances, 2016 safe rows); it is not the all-parameter proof and is not evidence of all-time safety. No link from this family to the older aligned residual reset or to the same family at increased h is known. In particular, isolated rank increases and scale variants are not sufficient to establish an unbounded safe component.
