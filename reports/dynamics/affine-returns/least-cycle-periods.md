# Least cycle periods: completion of the affine and permutation proof maps

**LEAN-VERIFIED.** Sources: `reports/boundaries/multiband/global-residues-and-affine-run-growth-paper.md`, Section 6, equations (35)–(36) and the preceding choice of the least common multiple; `reports/boundaries/multiband/interfaces-finite-states-and-run-growth-paper.md`, Theorem C.1, equations (C2)–(C3). The five new modules and 27 endpoints are registered under `PaperLeastCyclePeriods`.

## The exact previously missing statement

[`PaperAffineDynamics`](conserved-graph-and-finite-guards.md) proved the general conserved-matrix graph theorem, genuine matrix periodicity for any positive common cycle period, and the full affine finite-guard criterion. Its automatically chosen period was a product of selected return periods. [`PaperPermutationReturns`](permutation-phases-guards-and-cycle-drifts.md) proved the full zero-transient permutation phase, growth, and ordinary-return results, including least individual cycle lengths, but also used an arbitrary common order when constructing a period automatically.

This package closes that specific gap. It proves the literal least-common-multiple choice in REPORT215 and the genuine global permutation order in REPORT205. The earlier structural, drift, and ordinary-return theorems are imported and reused, rather than replaced by new recurrences.

## Exact lcm of directed cycle lengths

For a self-map of `Fin r`, a vertex is `OnCycle` when it has an actual positive return under the existing iteration. `least_cycle_exists` obtains a least positive return, expressed by the existing `CycleLength` predicate. The selected `cycleLength` therefore has both a positive actual return and exclusion of every smaller positive return. For a transient vertex its value is one.

The definition `globalPeriod` folds Lean's `Nat.lcm` over all vertices. The empty fold is one. Repeating a cycle length for its different vertices does not affect the universal property of the lcm, and transient entries impose no restriction.

The core theorem is

\[
L\mid p\quad\Longleftrightarrow\quad
\text{every cyclic vertex returns after }p\text{ steps}.
\]

An equivalent endpoint quantifies over every vertex and every exact least `CycleLength`: \(L\mid p\) if and only if each such length divides \(p\). This identifies the fold with the least common multiple of the actual directed-cycle lengths, rather than with a product or an unspecified common period.

`globalPeriod_positive` and `globalPeriod_least` give positivity and minimality among positive common periods. Period zero remains allowed in the divisibility equivalences, as every vertex trivially returns at time zero. Dimension zero uses the conventional empty lcm one, which is the least positive period of the empty linear action.

The definitions select least cycle lengths through a proved existence theorem. They are exact mathematical objects; this package does not advertise a new executable cycle-decomposition implementation.

## Conserved matrices: exact necessity and sufficiency

Let \(A\) be any nonnegative integer matrix with a positive conserved weight vector, in the existing `ConservedGraph r` structure. The earlier graph theorem proves that every directed cycle has unique unit outgoing columns and cannot be left. Its derived successor detects exactly those actual graph cycles.

For \(L\) the new cycle lcm, `Conserved.power_period_iff` proves

\[
t\ge r\quad\Longrightarrow\quad
\left(A^{t+p}=A^t\right)\ \Longleftrightarrow\ L\mid p.
\]

The forward direction is new. For a cyclic vertex \(j\), the old `cyclic_power_column` theorem gives the exact column of \(A^t\): it is the unit vector at the actual \(t\)-th successor of \(j\). Equality of powers therefore forces equality of the two successor positions. Iteration is injective on the cyclic part, so cancelling the common prefix gives an actual \(p\)-step return of \(j\). The lcm theorem then gives \(L\mid p\).

This necessity works even if the assumed power equality occurs before time \(r\). Sufficiency uses the earlier proved disappearance of transient rows at time \(r\) and its actual matrix multiplication theorem.

`Conserved.eventual_power_period_iff` consequently proves

\[
\left(\exists u\;\forall t\ge u,\ A^{t+p}=A^t\right)
\quad\Longleftrightarrow\quad L\mid p.
\]

Together with positivity, this makes \(L\) the least positive eventual period of the defined matrix powers. It also divides the earlier constructed product period.

## General affine drift and finite guards at the least period

The general conserved case retains the source cutoff \(u=r\) and its exact matrix-power drift

\[
D=\sum_{j=r}^{r+L-1}A^j b.
\]

`Conserved.least_period_phase_formula` specializes the already proved affine-orbit identity to

\[
x_{r+s+nL}=x_{r+s}+nD.
\]

`Conserved.least_period_guard_iff` proves the source's signed polyhedral test with the derived least period:

\[
\forall t\ge0,\ Gx_t\ge h
\quad\Longleftrightarrow\quad
\left(\forall t<r+L,\ Gx_t\ge h\right)\ \land\ GD\ge0.
\]

No period premise, assumed power periodicity, or supplied affine-stride equation is needed. The full matrix-power drift is preserved because constant transient coordinates can feed cyclic coordinates. Original-offset cycle sums are used only in the global permutation case below.

## Global permutations: true order and zero-transient phases

For `PermutationData r A`, every vertex is cyclic. `Permutation.leastOrder_dvd_iff` proves that the new lcm divides a time exactly when the actual permutation is the identity at that time. `Permutation.least_order` adds positivity and leastness.

`Permutation.linear_return_iff` connects this to the original matrix action, rather than only to an abstract permutation:

\[
\left(\forall x,\ A^p x=x\right)\quad\Longleftrightarrow\quad L\mid p.
\]

The necessity proof tests coordinate basis vectors in the already defined matrix affine iteration with zero offset. The sufficiency follows from the exact permutation formula. Thus \(L\) is the actual order of the original linear matrix action.

The least-order specializations give REPORT205 (C2) and (C3) directly from time zero:

\[
F^{nL+s}(x)=P^sx+d_s+nV,\qquad PV=V,
\]

\[
\forall t\ge0,\ F^t(x)\in D
\quad\Longleftrightarrow\quad
\left(\forall s<L,\ F^s(x)\in D\right)\ \land\ GV\ge0.
\]

For each coordinate, the exact least cycle length \(\ell\) gives

\[
V_i=\frac{L}{\ell}\sum_{j\in C_i}b_j.
\]

The imported `CycleLength` semantics ensure that the cycle sum traverses each vertex exactly once. The earlier positive, zero, and negative cycle-drift classification continues to apply unchanged.

## Ordinary numeric and intermediate-step semantics

The public ordinary endpoints start from the existing `UniformReturn`. That structure supplies a genuine canonical decimal template family on a complete independent orthant, exact fixed-step ordinary reverse-and-add identities, and the width data from which matrix nonnegativity and conservation were proved.

`ordinary_matrix_least_period` derives the least eventual matrix period for that actual return. `ordinary_least_guard_iff` gives the corresponding finite criterion. If the stated guard region lies inside the certified return orthant, `ordinary_least_guard_certificate` obtains every future guard and every equality

\[
\operatorname{seed}(F^t(x))=
\operatorname{orbit}(\operatorname{seed}(x),mt)
\]

from only the finite phase tests and signed drift inequalities.

`ordinary_unbounded_least_guard_iff` derives a global permutation from unbounded independent runs using the frozen width-classification theorem, and then uses its least order with no transient prefix. Separate supplied-permutation endpoints cover any already established exact permutation return.

Both general and permutation all-step theorems preserve the source's local safety obligation. A property must be proved for every intermediate ordinary step of each guarded return block. The theorem then decomposes an arbitrary ordinary time into quotient and remainder by the positive block length and propagates that property to every ordinary time. No future guard or future numeric orbit identity is assumed.

## Boundaries

The proved least period belongs to the matrix powers or the full linear permutation action. A particular vector, a special affine orbit, or an individual guard can have additional symmetry or a shorter effective period. The package makes no claim that the source's finite window is the shortest possible test for every particular guard.

An affine offset may prevent any actual point return even though the linear part has finite order. Congruence guards, a concrete template, its exact return identity, and its intermediate palindrome-avoidance proof remain separate obligations. No decimal Lychrel construction or indefinite repetition of an unspecified template is supplied.

All five modules compile with Lean 4.19.0 and no Mathlib. The printed public proofs use only `propext`, `Classical.choice`, and `Quot.sound`. The package adds no admitted proof, custom axiom, native decision procedure, or executable evaluator. The official publication gate replays the registered modules and audits every registered endpoint.
