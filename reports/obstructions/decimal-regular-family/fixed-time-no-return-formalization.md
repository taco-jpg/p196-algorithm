# A complete fixed-time obstruction for the decimal regular family

**Label: LEAN-VERIFIED.** This package completes REPORT_212 §2.
The source's original quantitative theorem, its stated sharper variant,
the universal sixteen-step digit and carry identities, and the ordinary
integer interpretation are all included.

## Main theorem and scope

Use the existing `PaperRegularFamily.W 10 r`, whose most-significant-first
digit word is

\[
W_r=10\,9^r\,89\,0^r,
\qquad W_r=11\cdot10^r(10^{r+2}-1),
\qquad |W_r|=2r+4.
\]

`uniform_fixed_time_no_return` proves

\[
\forall m\ge1\;\forall r\ge\max(20,2m-22)\;\forall s\ge2,
\qquad T_{10}^{m}(W_r)\ne W_s.
\]

`sharper_fixed_time_no_return` proves the same statement with the source's
smaller bound `max(20,2*m-23)`. Natural subtraction in these expressions
has the same effect as integer subtraction inside the displayed maximum.

`decimal_uniform_fixed_time_no_return` uses the repository's original
`Lychrel196.orbit`. `explicit_integer_no_return` removes the digit-word
notation altogether and states the original bound for
`11*10^r*(10^(r+2)-1)` and `11*10^s*(10^(s+2)-1)`.
The compatibility with the existing A120 ordinary orbit is proved by
importing the already verified semantic equalities.

`return_parameter_bound` shows that a return at any fixed positive time
forces the source parameter below the explicit bound.
`no_unbounded_fixed_return` consequently excludes a fixed time and fixed
nonnegative gain on an unbounded set of source parameters. These statements
do not exclude a return whose time increases with the initial parameter,
determine the entire orbit of an individual finite seed, exclude another
decimal template, or prove decimal Lychrel existence.

## Universal sixteen-step certificate

`Table.sourceRow` contains all seventeen literal digit rows from the paper,
with units-first fixed blocks and the source's exact variable-run exponents.
`phaseWord t r` evaluates that literal row. The first row is proved equal
to the existing `W 10 r`; there is no replacement seed definition.

The finite data are lifted to every parameter by `Schema.edge_word_step`.
Internally, `Row.balance` moves a known number of repeated digits across
the displayed block boundaries so that the two outside blocks have equal
length. `balance_word` proves that this operation leaves the complete digit
word unchanged. The existing `pairs_band` and `norm_neutral_band` theorems
then compute the actual full paired word and carry normalization.

Each finite edge checks its actual entering and final carries, emitted
fixed blocks, emitted repeated digits, next run decrement, and the optional
overflow digit. The final carry is either zero or one and determines the
change in the row's cut parameter. The edge theorem proves the exact
whole-word update whenever the next run length is nonnegative. All sixteen
source edges satisfy these finite conditions by kernel reduction; their
required cut parameters are at most eight, so the source's `r>=20` domain
is covered uniformly.

This is a theorem about every allowed run length. The verification does
not evaluate selected large values of `r` and infer a symbolic identity.
The proofs reuse the existing normalizer and ordinary numeric step.

`sixteen_step_table` and `sixteen_digit_table` identify every actual ordinary
iterate and canonical digit word through time sixteen. `phase_actual_canonical`
also supplies the existing quotient-carry representation of each row's value.
In particular, for every `r>=20`, the sixteenth word is

\[
18186663\,0^{r-7}\,585455585\,0^{r-7}\,2566927,
\]

and `sixteenth_integer_formula` proves the equivalent identity

\[
T_{10}^{16}(W_r)
=1818666300\,10^{2r}+585455585\,10^r+2566927.
\]

## Complete carries

`Trace` reuses `Paper213.carries`, which contains the entry carry and every
successive outgoing carry of the actual A120 normalizer. Concatenation is
proved to compose the complete carry words through the actual terminal
carry. A neutral run of arbitrary length preserves its incoming bit in
every column.

`phase_complete_carries` gives the complete carry word of each of the
sixteen literal input phases. The finite fixed-block traces are exact
normalizer computations, while the two unbounded carry segments are
explicit replicated entering bits. This is an unmerged presentation of
the same full carry sequence; it retains every boundary carry.
`actual_overflow` identifies the final carry, and `overflow_table` verifies
the source itinerary:

```
0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1.
```

## The zero-band obstruction in ordinary integers

At time sixteen, the low zero-digit interval is `[7,r)`. Its reflected
partner overlaps it on `[8,r)`, giving actual zero column sums there.
`phase16_zero_columns` proves these index bounds directly from the literal
row and its canonical length `2*r+10`.

`late_zero_interval` invokes `PaperBulkArithmetic.ordinary_run_evolution`
and `ordinary_band_representation`. The interval at time `16+h` is
`[8+h,r-h)`, and the scalar value remains zero because an actual zero
column resets its outgoing carry to zero. The proof permits either
overflow case at every step. It returns a canonical numeral for the
actual ordinary orbit, the nondecreasing physical width, and all zero
column sums in the retained interval. It assumes no desired recurrence
or future overflow word.

With `r>=2*h+10`, two adjacent zeros remain. The existing exact pairing
formula for the target family gives

\[
q(W_s)=1,0,9^{s-2},18,17,17,18,9^{s-2},0,1.
\]

`W_zero_positions` locates its only zeros at indices `1` and `2*s+2`,
including `s=2`, when both runs of nines are empty.
`W_no_adjacent_zeros` gives the contradiction. Canonical numeric equality
is proved to imply equal widths and equal column sums, so the contradiction
is between actual integers rather than unrelated symbolic words.

For `1<=m<16`, the exact digit table has a positive units digit; every
target `W_s` ends in zero. This handles all remaining positive times.

The sharper bound retains one zero at `8+h`. The actual width at time
`16+h` is at least `2*r+10`; if it equaled a target, canonical width
uniqueness would force `s>=r+3`. The retained zero is inside the target's
nonzero interior and cannot be either isolated target zero. This proves
the additional bound stated in the source rather than merely noting it.

## Files and validation

The seven modules are `Schema`, `Table`, `Trace`, `Bridge`, `Zeros`,
`Main`, and root `Values`, under `lean/P196/Periodic/UniformFamilies/RegularNoReturn/`.
The registry lists 24 fully qualified endpoints. All compile under
Lean 4.19.0 without Mathlib. The printed axiom dependencies contain only
`propext`, `Classical.choice`, and `Quot.sound`.

The regular all-base construction and first overshoot remain in
`PaperRegularFamily`; generic recurrent bulk arithmetic remains in
`PaperBulkArithmetic`. This package supplies the previously missing
uniform-fixed-time obstruction for the particular decimal source family.
