# Exact recurrent bulk arithmetic and the ordinary boundary bridge

**Label: LEAN-VERIFIED.** This package completes REPORT_202 §4 and
REPORT_212 §3. It proves the paper's full base-parametric scalar classification
and connects it to constant intervals in ordinary reverse-and-add orbits.
It does not identify scalar compatibility with a returning finite numeral.

## Actual carry semantics

The package imports `Agent422BaseDigits` and `PaperPureProfiles`.
`Canonical b n d L`, `step b hb n`, `orbit b hb n t`, quotient `carry`,
`output`, `nextWidth`, `nextColumns`, and `iterPairs` retain their existing
definitions. Digits are indexed from the units position. The actual output
width is `L + carry b q L`, including overflow.

Write `B=b-1` and `M=2*B`. `low_column`, `neutral_column`, and `high_column`
prove the complete first-column quotient/remainder equations for incoming
carry at most one. Nonneutral columns reset their outgoing carry in one
position. `saturated_output` then proves the interior digit, using only
the two local equal column sums; neutral columns elsewhere are allowed.

`no_overflow_bulk` assumes exactly `q(i-1)=q(i)=q(i+1)=s` at an interior
index and derives the paired output at `i,L-1-i`.
`overflow_bulk` needs only `q(i-1)=q(i)=s` and derives the paired output at
`i,L-i`. Both use actual quotient carries and the symmetry of the original
column-sum word. The change in reflection partner is part of the proof.

`constant_run_step` also treats neutral runs. A neutral carry remains constant
along each physical run, including the reflected run. Their output digits
therefore yield exactly one of `0,B,M` throughout the retained interval.
For every input run `[lo,hi)` with at least three positions, the actual next
column word is constant on `[lo+1,hi-1)`, and its value satisfies `BulkStep`.
No condition excludes neutral input symbols or assumes a desired scalar output.

## Quantitative ordinary-orbit bridge

`ordinary_run_evolution` starts with an actual canonical positive integer,
its exact column-sum word, and a constant interval satisfying

```
lo + 2*m < hi <= L.
```

At every `t<=m`, the actual `iterPairs` word is constant on
`[lo+t,hi-t)`. Its value is defined from the actual word at `lo+t`, rather
than prescribed by a recurrence. Every consecutive pair of these values
is proved to satisfy `BulkStep`. The interval remains nonempty, and the
original width is a lower bound on every subsequent width.

`ordinary_band_representation` supplies a canonical numeral for the actual
ordinary integer `orbit b hb n t` and identifies all retained column sums.
`ordinary_labeled_band_return` therefore derives the two-part divisibility
and least-order divisibility from an actual return of the retained symbol.
`ordinary_pair_band_return` derives the exact `+1` or `-1` congruence from
an actual return retaining or exchanging the complementary labels.
The initial protected interval and the final equality are geometric return
hypotheses; the intermediate scalar recurrence is a conclusion.

## Complete scalar rule and recurrence

`BulkStep b s t` is a relation on `0<=s<=M`:

| Input | Allowed output |
|---|---|
| `s<B` | `2*s` |
| `s=B` | `0`, `B`, or `M` |
| `B<s<=M` | `2*(s-B)` |

`closed_invariant` proves that `{0,B,M}` is closed under this relation.
`returning_path_interior` proves that a finite path whose final value is
interior and nonneutral has avoided the exceptional set at every earlier
time. This includes paths that might initially have used the neutral branch.
The property is derived from the relation rather than assumed.

On a returning interior path, `path_iff_residue` identifies the exact value
after `m` steps as `(2^m*s)%M`. The complementary identity
`phase(M-s)=M-phase(s)` is also proved. Consequently:

* A labeled return occurs exactly when `M | (2^m-1)*s`.
* A complementary-label swap occurs exactly when `M | (2^m+1)*s`.
* With `d=M/gcd(M,s)`, the respective criteria are exactly
  `2^m % d = 1` and `2^m % d = d-1`.

For `M=2^v*u` with `u` odd, `periodic_iff_two_part` proves the complete iff:
an interior nonneutral symbol lies on a positive-length cycle exactly when
`2^v | s`. Necessity cancels the odd factor `2^m-1`. Sufficiency proves
that doubling is an injective map on `Fin u`, applies the existing finite
permutation theorem, and constructs the scalar path from the resulting
modular residues. The existing finite pigeonhole result is reused.

For a recurrent symbol, `recurrent_denominator` proves `d>1` and `d` odd.
`orderTwo d` is the least positive exponent with residue `+1`;
`pairOrderTwo d` is the least positive exponent with residue `+1` or `-1`.
Their existence and leastness are proved. `primitive_labeled_period` and
`primitive_pair_period` identify these minima with the actual `BulkStep`
path minima. `labeled_return_divisibility` additionally proves that every
possible labeled return time is exactly a multiple of the least period.

## Base classification and exact comparisons

`base_two_part` derives the required odd-part factorization for every
base at least two. `exists_periodic_iff_odd_part` proves that recurrent
interior bulk exists exactly when `u>1`.
`exists_periodic_iff_not_power_two` proves the equivalent condition that
`b-1` is not a power of two, including the exponent-zero case.

| Base | Exact recurrent interior symbols | Least labeled period | Least unordered period |
|---|---|---|---|
| 2 | None | — | — |
| 10 | `2,4,6,8,10,12,14,16` | 2 for multiples of 3; otherwise 6 | 1; otherwise 3 |
| 11 | `4,8,12,16` | 4 | 2 |
| 17 | None | — | — |
| 20 | Every even symbol from 2 to 36 | 18 | 9 |
| 26 | Every even symbol from 2 to 48 | 4 for multiples of 5; otherwise 20 | 2; otherwise 10 |
| `2^a`, `a>=2` | Every interior even symbol | Divides `a` | Exact `±1` order above |

The small denominator orders for 3,5,9,19,25 and the gcd tables are checked
by the Lean kernel over finite index types. These checks prove all smaller
positive exponents fail the required congruence. They are not observations
of a bounded integer orbit. `decimal_all_returns` proves the exact all-time
decimal conditions: labeled returns require multiples of 2 or 6; unordered
returns require multiples of 1 or 3. `decimal_phase_agrees` identifies the
scalar function with the already verified `P196.Agent3.phase` convention.

## Files and validation

Eight modules live under `lean/P196/Periodic/Bulk/BulkArithmetic/`:
`Scalar`, `Local`, `Modular`, `Recurrence`, `Orders`, `Existence`,
`Ordinary`, and root `Examples`. The registry fragment lists 44 fully
qualified endpoints. All compile under Lean 4.19.0 without Mathlib, and
their printed axiom dependencies contain only `propext`, `Classical.choice`,
and `Quot.sound`.

The scope remains scalar bulk compatibility and necessary conditions for
ordinary protected-band returns. No endpoint constructs the interfaces
needed for a full-word return, supplies an ordinary decimal Lychrel
integer, or addresses REPORT_212 §2's separate sixteen-transition
uniform-fixed-time obstruction. The regular-family results in
[`PaperRegularFamily`](../../nondecimal/regular-families/all-base-doubling-reset-formalization.md) and the pure-profile results in `PaperPureProfiles`
remain distinct theorems with their own hypotheses.
