# Actual Q edge, cyclotomic mask exchange, and negative derivative regulator

These checkpoint-local Lean 4.19 modules use the repository's original decimal reversal and reverse-add, not a substitute dynamical system. Strict compilation and independent official kernel replay succeeded with only standard axioms.

## Actual finite positive derivative edges
- `DerivativeMaskGeometry.lean` 162c26fc392b13d25b745e031625b60c5327fcfd: explicit actual run-list high-stock bounds and top-gap transformation.
- `DerivativePhysicalBounds.lean` aae18389103a8bc0350dd0e2220ff26ea8108196: source safety, physical N2 contact interval, and exact pal-cap/nines/F coefficient identities.
- `DerivativeSafeEndpoints.lean` 4bd40acc5b9cd4342e54bc3fa171e659bd1df16c: actual common endpoint not palindrome (leading 11, trailing 01).
- `DerivativeQClosure.lean` 5664143a86e844bf53e563410aabb3a3880b568e: `actual_Q_edge`, original N→N2→N3, Q→N3, all four rows nonpalindromic, source and Q exact widths differing by one, actual undirected SafeComponent edge.
- `DerivativeQFamily.lean` ab507d40ed8f543e24e4cadd9f16008e19fd0b84: incorporates `QCoefficientGrammar.lean` and proves the actual coefficient exists; explicit nonempty one-run source family.

The parameterized one-run Q edges need not lie in a single connected component; no unbounded component follows.

## Cyclotomic exchange
- `CyclotomicMaskTransform.lean` d0069ff0c133ae66f0a4e4e4e150ecc030c9c90d: for u>0, every old 9-run of length h≥3u transforms under ρ=10^(2u)−10^u+1 into three runs of lengths u,h−2u,u separated by two u-zero gaps. Interior gaps shorten by 2u, final top gap unchanged. This broadens the earlier block-aligned mask proof; no h divisibility by 2u is needed. Exact decimal mask and padded reversal identities.
- `CyclotomicMaskSafety.lean` d1f4e74dcf36b3f87010645fa6ff5728238390b8: physical source nonpalindromicity for both separated geometries.
- `CyclotomicActualExchange.lean` 73f6116383601af747ebb52dc2ede9e1363b48fb: actual nonpalindromic common-next representatives from the realized run transformation and verified coefficient grammar, with equal true width. Rank increases 2u while cap precision decreases 2u. A single exchange does not grow the component.

## Negative derivative source (new independent A/B/C form)
- `NegativeDerivativeOracle.lean` 8034f5889b4cec9af40aef83328cd7f26ddada97: actual low-to-high normalization of A10^M−B−CZ using low block (j,10^j−B), run blocks (h,C−1),(g,10^g−C), top (a,A−1). True top width guard and positive separated borrow included. Exact full numerical reversal identity.
- `NegativeDerivativeRegulator.lean` 6626f065a799e66b57f1f6ce23a29cd673e48296: original step for palindromic padded mask Z, independent outer cap A, low cap B, amplitude C. Updates are A′=A+10^(a−b)Φ_b(B), B′=B+Φ_a(A), C′=C+10^(a+1−c)Φ_c(C) under explicit width/separation; Φ_c(C)=10^c−R_c(C−1). The subordinate scalar shape A=10^(2t−1)B,C=10^tB recovers B↦B+Φ_b(B), with exact palindrome safety iff Φ_b(B)≠B. This subordinate case is a specialization of the prior separated palindromic 0/9 payload scalar lane; the independent A/B/C recurrence is the novel part.

The separated recurrence does not assert infinite separation or replenish finite stocks. The signed component reentry remains an open target.
