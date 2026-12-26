# Saturated decimal centers: exact prefix bounds and bounded-gap returns

## Source and precise domain

This package converts all three mathematical results of `REPORT_219` Section4:
the consecutive-prefix bounds, the bounded-gap return obstruction, and its
fixed-period template consequence. The finite-center endpoint graph in Section5
is a different result and is not claimed here.

The ordinary natural-number map is the existing `Lychrel196.step`, and its
iteration is the existing `Lychrel196.orbit`. Decimal digits are indexed from
the least significant end. `Center d L K c` states that the center is nonempty,
`2*K<L`, and every position from `K` through `L-K-1` has digit `c`.
`Saturated n K c` requires an actual canonical representation of the positive
integer `n` with this property. The saturated digits are exactly0 and9.

No new reverse-and-add dynamics or unverified digit extractor is introduced.
The fixed-width constructor `ExactLengthResidues.paddedDigits`, its evaluation
and bounds, and `X07GuardBridge.paddedReverse` are imported with their existing
proofs. The new general digit bridge is also reusable by the separate endpoint
system conversion.

## Actual low-block accounting

`canonical_unique` derives equality of widths from the existing canonical
decimal-length theorem, then applies fixed-width digit injectivity.
`successor_digits` compares any canonical representation of the true successor
with the existing verified normalization. Its width is exactly

\[
L'=L+c_L,
\]

and every original position contains the computed output digit. The terminal
carry is the actual recursively computed carry, not an independent parameter.
Both its zero and one cases use the original canonical successor theorems.

`prefix_mod` proves that evaluation of the low `K` digits equals the whole
value modulo `10^K`. This includes `K=0` and `K=L`. At each extension the added
high place is a multiple of the modulus. Consequently `canonical_prefix`
identifies every low block with `n % 10^K`, independently of the chosen
canonical digit function.

Let `B` be the input low block, `B'` the output low block, and `R` the value of
the first `K` reflected digits. Summing the actual column equations yields

\[
B+R=B'+10^K c_K.
\]

`low_block_ledger` is this equation with all quantities computed from the
actual input and output. `low_block_carry` also gives

\[
c_K=\left\lfloor\frac{B+R}{10^K}\right\rfloor.
\]

The latter uses the genuine output digit bounds to establish `B'<10^K`.
The input's nonzero leading digit appears at the units position of `R`.
Therefore `reverse_block_bounds` proves `1<=R<10^K` for every positive `K`.
This is what makes the subsequent monotonicity strict.

## Consecutive transitions

If both states have a zero center with the same end width, then the first
central pair coefficient is0 and its output digit is the incoming carry.
The target zero digit forces `c_K=0`. The actual ledger therefore gives
`B'>=B+1`.

For a nine center the first central pair coefficient is18 and the emitted
digit is `8+c_K`. A target nine forces `c_K=1`; because `R<10^K`, the same
ledger gives `B'<=B-1`.

The public numeric lemmas use `low n K=n % 10^K`, so separately chosen
canonical representations at successive times cannot alter the tracked
quantity. Induction over exactly `N` transitions, with `N+1` source/target
states, gives

\[
N+B_0\le B_N \quad\text{for zero centers},
\qquad N+B_N\le B_0 \quad\text{for nine centers}.
\]

Since `0<=B_N<10^K`, the exact source bounds follow:

\[
N\le10^K-1-B_0,\qquad N\le B_0.
\]

These two bounds require only nonempty centers. The stronger union statement
retains the source's condition of at least two central positions. At position
`K+1`, the preceding central column has already reset the carry. Its output is
the old saturated digit under either full overflow choice. That position also
belongs to the target center, so the saturated digit cannot switch.
`prefix_color` propagates this actual equality over the finite prefix, and
`union_prefix_bound` proves `N<=10^K-1`.

The formalization never assumes a favorable carry, an unchanged width, a
monotone prefix recurrence, or a chosen constant color for a union trajectory.
Those conclusions are derived from the actual center conditions.

## Bounded gaps and unrestricted intermediate phases

`center_interior` proves the local propagation statement: every original
position strictly after the first central reset and before the opposite end
block emits the old saturated digit. The exact successor width then gives

\[
T(C_K^d)\subseteq C_{K+1}^d
\]

whenever the enlarged center is nonempty. The target interval is checked
against both possible output widths; no endpoint is silently lost in the
overflow case. `saturated_propagate` iterates this fact, and
`saturated_widen` allows further removal of end digits.

For arbitrary strictly increasing return times `t_j` with
`t_(j+1)-t_j<=G`, `bounded_gap_cover` supplies the actual preceding return for
every time after `t_0`. Its lag is strictly smaller than `G`; the proof uses
ordinary induction on time, not a presumed density of returns.

Put `H=K+G`. The existing canonical width bound implies the explicit estimate

\[
t\ge4(2H+3)\quad\Longrightarrow\quad
\operatorname{decimalLength}(T^t(n))>2H+2
\]

for every positive starting integer. `late_width` derives this estimate from
the actual orbit and canonical widths. Width divergence is not a public
hypothesis.

Choose a time beyond the first return, this width threshold, and an additional
gap allowance. The preceding return is then already beyond the threshold.
Propagate its zero or nine center for the actual lag, at most `G` steps, and
widen the end blocks to `H`. Thus every sufficiently late state belongs to
`C_H^0` or `C_H^9`, with at least two central positions.
`bounded_gap_eventually` proves this conclusion without assumptions about any
intermediate phases. Apply the finite union bound to `10^H` subsequent
transitions to obtain a contradiction.

`no_bounded_gap_returns` is the final source theorem. Its hypotheses are a
positive ordinary orbit, positive fixed `K` and `G`, strictly increasing
return times with the stated gap bound, and saturation only at those return
times. `no_fixed_period_returns` instantiates the times as
`start+period*j`, retaining unrestricted intermediate states and allowing
either saturated digit at each return.

## Endpoint map and verification

| Source obligation | Main endpoints |
| --- | --- |
| Canonical successor and exact low-block carry | `successor_digits`, `low_block_ledger`, `low_block_carry` |
| Actual zero/nine monotonicity | `zero_increment`, `nine_decrement`, `saturated_zero_step`, `saturated_nine_step` |
| Exact consecutive-prefix bounds | `zero_prefix_bound`, `nine_prefix_bound`, `union_prefix_bound` |
| No switch and propagation through unspecified phases | `center_no_switch`, `center_step`, `saturated_propagate` |
| Derived eventual union class | `late_width`, `bounded_gap_eventually` |
| Infinite bounded-gap and periodic return obstruction | `no_bounded_gap_returns`, `no_fixed_period_returns` |

There are5 modules and32 registered endpoints. All four mathematical modules
compile with Lean4.19.0 and Std. `Main.lean` prints every registered endpoint's
axioms. Independent read-only semantic review passed against the complete
source Section4, including the actual leading-block positivity, both widths,
small centers, N-transition counting, late-time covering, and absence of
assumed intermediate saturation. Publication is gated by the official isolated
`tools/verify.py --changed` kernel replay and endpoint axiom audit.

The obstruction concerns one saturated central run with fixed bounded end
blocks. It does not cover several growing bands, other central digits,
unbounded end blocks, or returns with unbounded gaps. It supplies no decimal
Lychrel witness or unrestricted termination result.
