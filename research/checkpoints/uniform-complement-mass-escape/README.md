# Uniform escape from bounded complementary digit mass

For a positive actual decimal reverse-add orbit, let L(n) be its canonical
width and S(n) its digit sum. Its complementary digit mass is
D(n) = 9 L(n) - S(n), the digit sum of E(n) = 10^L(n) - 1 - n.
**D is unbounded arbitrarily late on every positive orbit.**
This is a global obstruction to a bounded-deficit Lychrel construction,
not a decimal Lychrel existence result.

Original Lean 4.19 source:
[`UniformComplementMassEscape.lean`](../../../lean/P196/Foundations/UniformComplementMassEscape.lean),
exact blob `3e9ea72f9536e4abdce585baf45b6b5062e7c1fd`.
Local strict Lean and independent strict + official kernel checker passed
all four printed endpoints with only standard axioms.

## Exact modular additive relation

Write R_L for padded reversal in the true width L. Put
Y(n) = R_L(E(n)) + 1 and n' = step(n). The literal complement and
padded-reversal equations yield, if L' is the true new width,

```
E(n') + 2*10^L = E(n) + Y(n) + 10^L'.
```

Consequently for every B at most both widths,

```
E(n') mod 10^B = (E(n) + Y(n)) mod 10^B.
```

The leading true digit of n is at least 1, so the units of R_L(E)
are at most 8. Addition of 1 has no carry: Y has positive units,
and its digit sum is exactly D(n)+1.

## No-wrap reduction

Use the earlier verified
[width-independent sparse mass bound](../uniform-sparse-mass-escape/README.md).
Write H = horizon(M+1,M) and B = (H+1)M + H(M+1) + 1.
If all H+1 successive complements have mass at most M, the H increments
have mass at most M+1. Across these words some common digit column
k < B is zero. Truncate modulo 10^(k+1). Every truncated summand is less
than 10^k, so the modular additions become literal additions, with positive
units in every increment and the same mass bounds. This contradicts
the previously verified bounded additive interval theorem.

The original positive-orbit width bound guarantees width at least B from
time 4B onward. Hence for any requested start time there is a complement
of mass exceeding M by time max(start,4B)+H. The result is independent
of the starting number.

Printed endpoints: `no_bounded_modular_interval`, `complement_mass_identity`,
`complement_escape_after`, and `deficit_unbounded_after`.

Together with the earlier uniform sparse mass theorem, both an orbit
with uniformly bounded ordinary digit mass and one with uniformly bounded
complementary mass are impossible. No invariant guaranteeing infinite
palindrome avoidance is established.
