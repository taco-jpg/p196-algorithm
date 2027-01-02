# Scaled square enters the next square component

**Verified finite same-component edge; not a recurrence.** Let physical (a\ge2), (T=10^a), (K_a=(T-1)^2). For (c\in\{19,28,37,46\}),

```text
f(c K_a) = 11 T (10T−1) = f(K_(a+1)).
```

Both sources are literal nonpalindromes of exact width (2a+2). Indeed the scaled source is normalized in base T, with blocks least-significant first `[c,T−2c,c−1]`; the last block has width two. Since padded two-digit reversals satisfy

```text
R_2(c)=110−c,   R_2(c−1)=100−c,   R_2(2c−1)=111−2c,
```

the exact reverse of the scaled source is ((110-c)T^2+(2c-11)T-c). Summing gives the displayed common-next identity. Both sources cannot be palindromes, since their doubled unit digits are nonzero modulo 10, but the common next has trailing zeros.

The Lean proof `ScaledSquareNext.lean` uses original `step`, `reverse10`, `Palindrome` and actual decimal width. The Lean parameter is physical (a-2). It imports previous original verified providers `CompressedRankBridge` and `P196.Foundations.PalHighTailAlias`. Root independent strict original Lean 4.19 and official kernel replay of immutable blob 3d7571e691766afa6bbe7d8c639e4c133af900ae passed all three printed endpoints with standard axioms only. The accompanying literal sample checker independently tests 396 common-next pairs. Neither this finite replay nor the all-param edge is a proof of existence.

**Missing:** a genuine safe-component connection from *unscaled* (K_a) to at least one scaled (cK_a), with guards for arbitrary rank. Multiplication does not preserve reverse-add components in general. Without that missing attachment, the family is a collection of finite edges, not a recurrent width-increase proof.
