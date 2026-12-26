# Exact two-ended decimal extension and its singular boundary

Label: LEAN-VERIFIED.

Source: `REPORT_219`, Sections 2–3. The eight modules in
`lean/P196/Dynamics/EndpointTopology/` formalize the complete mathematical
cluster, with 56 public endpoints listed in
`lean/registry.d/dynamics/endpoint-topology/TwoEndedBoundary.json`. The original source is preserved.

## State space and finite arithmetic

A `State` is a pair of natural-number streams, each bounded by nine, whose
high stream begins with a positive digit. Its low stream is read from the
units end; its high stream is read from the leading end. `Prefix s t K`
means equality of both streams at every index below `K`. These cylinders
are the neighborhood basis of the product topology of the two discrete
decimal stream spaces. A common prefix length is sufficient: the maximum
of any two requested lengths refines both cylinders.

`embedWord` embeds canonical finite digits by placing the digits and their
reversal in the two streams and padding both with zeros. `Embedded n s`
records that literal representation. Canonical uniqueness proves uniqueness
of the embedded state, and the existing ordinary decimal representation
theorem supplies an embedded state for every positive integer. No digit
sequence or finite successor is assumed to represent the requested integer.

The column stream is the sum of the low and high streams. The low carry is
the existing decimal forward recurrence. A high carry satisfies the actual
backward recurrence

\[
r_i=\lfloor(q_i+r_{i+1})/10\rfloor.
\]

The Lean indexing has `r 0` as overflow and `r (i+1)` as the carry entering
high column `i`. This shifts the paper's index by one; it does not change
the arithmetic. A column below nine resets the carry to zero, a column
above nine resets it to one, and a nine column transmits it. `highCarry`
finds the first reset at or after each cut, or uses a supplied bit if no
reset exists. The least-reset construction, recurrence, and binary bounds
are proved. `emit` emits the low digits and the high digits, inserting the
new leading one precisely when the computed overflow is one. The high
leading digit is proved positive in both cases.

For finite canonical digits of width `L`, `finiteHigh d L i` is exactly the
physical forward carry at the reflected cut `L-i`. `finiteHigh_valid`,
`embedWord_forward`, and `embedWord_output` prove the corresponding infinite
stream recurrences, including all positions beyond the finite width.
`finite_emit_no_overflow` and `finite_emit_overflow` identify emission with
the embedded ordinary successor at the correct canonical width. Thus
`FiniteStep` is the graph of actual positive-integer reverse-and-add, and
`finite_step_high` extracts its actual high carry. It is not a symbolic
replacement for the original arithmetic operation.

## Literal finite approximation and the closed graph

For a positive prefix length `m` and a chosen bit `tau`, `approxDigits`
constructs the canonical word with the requested high prefix, a center
digit `9*tau`, and the reversed requested low prefix. Its width is
`2*m+1`. The central column sum is zero or eighteen, so its outgoing
physical carry is exactly the chosen bit independently of the incoming
carry. The implementation proves the digit bounds, nonzero leading digit,
input prefix, central reset, and actual carry at the cut.

`finite_approximation` takes any state and any coherent binary high-carry
solution. For every requested prefix length it produces a positive
canonical integer and its actual ordinary successor matching both the
input and emitted-output prefixes. The cut is chosen beyond the requested
window; backward recurrence carries the center's choice outward, while
the low recurrence agrees from the units end. `finite_density` follows
for the input alone. These are constructions and proofs, not assumed
approximation properties.

`ClosedStep s t` requires an actual finite reverse-add pair in every common
input/output prefix cylinder about `(s,t)`. This is exactly the closure of
`FiniteStep` in the product topology, expressed directly through its
cylinder basis. `emit_closed` and `branch_closed` use the finite
construction to place every computed high-carry output in that closure.

The converse is also proved. Away from an eventually-nine tail, a reset
beyond any requested window fixes every relevant high carry. On an
eventually-nine tail, a sufficiently deep finite approximant has one
actual bit at the cut. Propagating that bit outward identifies the whole
requested output window with the corresponding computed branch. If a
purported closed-graph output differs from both branches, finite prefix
witnesses for the two differences give a contradiction. This argument
does not require an external compactness or subsequence theorem.

The resulting all-state theorem is

\[
\operatorname{ClosedStep}(s,t)
\iff t=F_0(s)\ \lor\ t=F_1(s).
\]

Here the two displayed branches may coincide. Their distinction is
settled by the exact domain classification below.

## Exact domain and uniqueness of the continuous extension

`Boundary s` means that the column stream is eventually nine.
`Regular s` means that a non-nine reset occurs beyond every cut. Their
complementarity is proved, and every embedded finite integer is regular
because its column stream is eventually zero.

For a regular state, `regular_modulus` finds a reset beyond the requested
output window and proves that a finite input prefix through that reset
fixes the emitted output prefix. This holds for every coherent high carry
on every neighboring state. It proves both continuity of the regular
extension and continuity when tested against the dense ordinary finite
graph. Finite agreement follows from the physical carry bridge.

`unique_continuous_extension` compares any other function that agrees with
ordinary finite reverse-add and is continuous on the regular subspace.
Finite density at the maximum of the two continuity moduli identifies
their output prefixes, hence their values at each regular state. The
competitor is unrestricted outside the regular subspace. The theorem does
not assume that the regular domain is forward invariant; the map takes
values in the full state space.

On the boundary, the two high-carry solutions have different eventual
high output digits. `branches_distinct` proves they are distinct states.
Any continuous value tested against the dense finite graph would have to
equal every closed-graph limit, which is impossible there.
`continuous_domain_exact` therefore says that existence of such a value
is equivalent to regularity. `unique_graph_domain_exact` separately proves
that existence of exactly one closed-graph output is equivalent to the
same condition. Together these endpoints give the paper's exact
continuous-extension domain, not merely a sufficient domain.

## Boundary dynamics and its finite-integer limitation

Suppose the input column stream is nine from position `J` onward. Its
eventual low carry is the actual forward carry `c_J`. The output tails are

\[
x'_i=9(1-c_J),\qquad y'_i=9(1-\tau),
\]

with the high cutoff shifted by at most one to accommodate overflow.
`boundary_branch_iff` proves that the output is again on the boundary
exactly when `tau = 1-c_J`. `unique_boundary_successor` combines this
calculation with the complete closed-graph classification: exactly one
actual closed-graph successor remains on the boundary.

Recursive selection of this successor gives an infinite trajectory from
every boundary state. `infinite_closed_boundary_trajectory` includes an
actual `ClosedStep` proof for every transition. The explicit state with
constant low stream zero and constant high stream nine supplies the
unconditional existence endpoint `automatic_infinite_closed_boundary`.
Every state on the selected trajectory remains off the diagonal and
outside all embedded finite integers. The diagonal exclusion follows
because twice an integer digit cannot equal nine; finite exclusion follows
because a finite embedding has an eventually-zero column stream.
`embedded_palindrome_iff` separately proves that the diagonal agrees with
ordinary palindromicity on finite embeddings.

The construction gives a closed-graph boundary trajectory and arbitrary
separate finite one-step approximations. It does not produce one finite
integer whose ordinary orbit shadows the entire trajectory, or even a
single seed shadowing every prescribed finite segment. No such
composition inference appears in the proofs. No decimal Lychrel witness
or invariant regular subset containing a finite integer is claimed.

## Module map and verification

| Module | Formalized part |
|---|---|
| `Carry` | Reset/transmission laws, least inward reset, backward and forward prefix agreement |
| `States` | Decimal streams, canonical embedding, high output and regular/boundary definitions |
| `Finite` | Physical finite high carries and both ordinary successor widths |
| `Approximation` | Literal finite center construction, graph approximation and density |
| `Boundary` | Exact tail carries, branch distinction and complementary branch selection |
| `Closure` | Actual finite graph closure, exhaustive branch theorem and regular modulus |
| `Continuity` | Exact continuity/uniqueness domains, finite palindrome bridge and infinite closed-boundary trajectory |
| `Main` | Axiom printout for all 56 registered endpoints |

The package uses Lean 4.19.0 with the repository's existing modules and
Std. It contains no admitted theorem, custom axiom, native decision escape,
or kernel bypass. The complete arithmetic/topological proof and final
selection wrappers received an independent semantic review against the
source. Publication is gated by `python3 tools/verify.py --changed`,
including lean4checker replay and the registered-endpoint axiom audit.
