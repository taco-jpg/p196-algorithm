# Full permutation return phases, guards, and cycle drifts

## Source scope

This package completes REPORT_205 Theorem C.1, including equations (C2)/(C3),
the divergence criterion, and the individual-cycle formula. It also completes
the global-permutation cycle-drift paragraph following equation (34) in
REPORT_215 §6. `PaperAffineRuns` supplies the earlier independent-orthant
classification; `PaperAffineDynamics` supplies the more general graph and
finite-guard theorem with a transient prefix. Those packages are reused.

The new statements quantify over every finite dimension, every integral
offset and starting vector, and arbitrary signed guard rows and thresholds.
They concern the defined affine iteration, not an assumed recurrence that
already contains the conclusion.

## Exact representation and phase formula

`PermutationData r A` supplies a bijection of `Fin r` and its exact matrix
entries: row i has its unique unit entry at the indicated successor. The
matrix action is proved equal to coordinate permutation. A positive common
order is constructed by finite pigeonhole and a product of point periods.
The phase and guard theorems also accept any positive period of the actual
permutation, so they apply in particular to its order.

For a coordinate i, `offset b s i` is the sum of the original offsets along
its first s permutation iterates. The full defined affine orbit is proved
equal to the permuted starting vector plus that sum. For a common period p,
the drift V is this offset sum at p. The proofs then establish `A*V=V`, the
stride identity at every time, and the full formula

\[
F^{pk+s}(x)=P^s x+d_s+kV.
\]

The formula is valid for every natural s and k, hence includes all source
phases `0 <= s < p`. There is no transient prefix for a global permutation.

## Full guard equivalence

For `D = {x : Gx >= h}`, the package proves

\[
\bigl(\forall t\ge0,\ F^t(x)\in D\bigr)
\quad\Longleftrightarrow\quad
\bigl(\forall s<p,\ F^s(x)\in D\bigr)\ \land\ GV\ge0.
\]

Combining this with the exact phase formula gives precisely (C3). Signed
matrix entries and thresholds are permitted. The derived-period endpoint
constructs its own positive p rather than assuming one exists. No future
guard or affine-stride premise is used to prove this equivalence.

## Exact cycle sums and all-time behavior

`CycleLength` means the least positive return time of a coordinate under
the actual permutation. The package proves such a length exists, every
smaller phase visits a distinct vertex, and the length divides every
period of that coordinate. Thus the cycle offset sum counts each vertex
once, rather than traversing a repeated cycle an unspecified number of times.

For an individual cycle of length ell, the actual coordinate gains its
cycle sum after ell steps at every time. For a common period p, this gives

\[
V_i=\frac{p}{\ell}\sum_{j\in C_i}b_j.
\]

The growth statements use the full limit definition: for every integral
threshold, all sufficiently late terms exceed it. A coordinate has that
property exactly when its drift, or equivalently its cycle sum, is positive.
A zero cycle sum gives exact periodicity from time zero. A negative cycle
sum makes all sufficiently late terms lie below any specified threshold;
in particular it eventually violates nonnegativity. These are unbounded
theorems, without finite simulation evidence.

## Ordinary numeric semantics and intermediate steps

The ordinary bridge imports `UniformReturn`, whose exact return identity
is an identity of ordinary decimal reverse-and-add iterates and whose
independent-run widths supplied the earlier matrix classification.
`ordinary_unbounded_guard_iff` derives the actual permutation from the
unbounded independent coordinates, then applies the finite guard theorem.

`ordinary_finite_guard_certificate` starts with a supplied actual permutation
return and a guard region contained in its certified orthant. Finite phase
tests and the signed drift inequalities imply every future guard and the
exact equality between the affine state and the numeric orbit at every
multiple of the return length.

`ordinary_finite_guard_all_steps` retains the source's additional local
obligation: if a property is proved for every intermediate ordinary step
of each guarded block, it holds at every ordinary time. The proof decomposes
the time into quotient and remainder by the actual return length. It does
not supply a local palindrome-avoidance proof or turn an unspecified matrix
into a decimal template.

## Boundaries and verification

Simple sums of the original offsets are scoped to a **global permutation**.
For a general conserved matrix, transient coordinates can feed a cyclic
coordinate, as formalized in `PaperAffineDynamics.TransientControl`; its
general drift must continue to use the actual matrix powers.

This package proves least individual cycle lengths and divisibility, but
does not compute a least global order or a least common multiple. Its
constructed period may be larger. Congruence conditions and the correctness
of a proposed guard remain separate obligations, exactly as in the source.

The five modules compile with Lean 4.19.0 and no Mathlib. The last incremental
build completed in 1.76 seconds with peak child memory 491340 KB. All 24
registered endpoints use only `propext`, `Classical.choice`, and `Quot.sound`
where needed. The repository verifier supplies the separate kernel-replay gate.
