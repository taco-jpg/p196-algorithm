# Width-independent escape from bounded digit mass

This is an unconditional obstruction to bounded-digit-mass and bounded-carry
constructions, not a decimal Lychrel existence proof.

Lean 4.19 original arithmetic:
[`UniformSparseMassEscape.lean`](../../../lean/P196/Foundations/UniformSparseMassEscape.lean).
Exact blob `eefc34b5fdc18dc8ba94c6acf12f497f59cfec37`.
Both local strict Lean and independent strict + official kernel checking passed;
all three printed endpoints depend only on `propext`, `Classical.choice`, and
`Quot.sound`.

## General additive escape

Let (x_{t+1}=x_t+y_t) in the natural numbers, with `y_t mod 10 > 0`.
Suppose each (x_t) has digit sum at most (M), and each (y_t) digit
sum at most (K), for a finite interval. Define
```
T(0,K) = 1
T(M+1,K) = 10^((L+1)*(M+1)+L*K+1)+L, where L=T(M,K).
```
No such interval can have (T(M,K)) transitions, regardless of the initial
width or value of (x_0).

Indeed, in the inductive step let (B=(L+1)(M+1)+LK+1), and start at
time (s=10^B). Positive increments ensure (x_{s+i} ≥ 10^B). Across the
next (L) transitions, the (L+1) x-words and (L) y-words together have
digit mass at most (B-1). Thus some position (k<B) is zero in all of
them. Truncate every word modulo (10^{k+1}). Each truncated x and y is
less than (10^k), so the addition has no wrap. The y units remain positive;
each x loses at least one digit of mass because it was at least (10^B).
This is an interval with at most M x-mass and L transitions, contradicting
induction. For M=0, one positive increment is already impossible.

## Original decimal orbit

For actual reverse-add, take (x_t=orbit(n,t)) and
(y_t=reverse10(x_t)). Positive x implies positive units
of y and equal digit sums. Hence every positive orbit exceeds M within
(T(M,M)) steps, a uniform bound independent of original width. The
older `DecimalUnboundedMass` and `DecimalQuantitativeMass` results in
`LychrelDigitSums.lean` already prove unbounded digit sum and a much
smaller escape bound depending on initial width. The novelty here is
width independence and the stronger arbitrary-additive-increment scope.

Actual outgoing carries are also unbounded. If their count is always
at most B, exact mass balance gives (S_{t+1}+9B ≥  2S_t). Once
(S_t>9B), the excess at least doubles each clock; after four clocks it
grows at least 16 per clock. This contradicts the original linear upper
bound on actual decimal width. The formal theorem
`carryCount_unbounded` uses canonical original digit representations.

Endpoints: `no_bounded_additive_interval`, `uniform_digitSum_escape`,
`carryCount_unbounded`. No all-time palindrome-avoidance invariant is
established.
