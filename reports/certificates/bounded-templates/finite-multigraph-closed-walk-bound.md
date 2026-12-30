# Exact finite-multigraph closed-walk bound

## Source and complete scope

This package formalizes [REPORT_201](decidability-paper.md), Theorem201.4, including its nonnegative-total, some-positive-total, and all-positive-total versions. It also proves the specified-positive-coordinate case used in the source argument and a common theorem preserving any chosen set of strict coordinates.

For a finite directed multigraph with at most `E` distinct edge labels, integer weight coordinates of absolute value at most `D`, and any nonempty closed walk satisfying the selected weight conditions, the package constructs another nonempty closed walk at the same starting vertex with length at most

\[
L=((E+1)\max(1,D))^{E+1}.
\]

The graph is the existing `P196.PaperAdjacentTransferCounts.FiniteGraph V E`. Its `Chain` relation records every actual directed edge and its endpoints. Parallel edges have distinct labels and remain distinct throughout the proof. Repeated traversals remain genuine multiplicities. The new walk has exactly the original walk's edge support; no support or connectivity condition is added to the public hypotheses.

The number of vertices is finite but does not enter the bound. The result permits zero weight coordinates, zero weight bound, self-loops, repeated vertices, and arbitrary finite combinations of directed cycles. For zero coordinates the all-positive condition is vacuous. A graph with no usable edge cannot meet the nonempty-witness premise.

## Public endpoints

| Source claim | Lean endpoint |
| --- | --- |
| Nonnegative total in every coordinate | `closed_walk_nonnegative_bound` |
| Nonnegative totals and a specified positive coordinate | `closed_walk_coordinate_positive_bound` |
| Nonnegative totals and some positive coordinate | `closed_walk_some_positive_bound` |
| Every coordinate strictly positive | `closed_walk_all_positive_bound` |
| Preserve every selected strict coordinate and the complete edge support | `shorten_preserving_strict_weights` |
| Unbounded existence iff existence below the exact bound | `selected_weight_bound_iff` |

All names are in namespace `PaperClosedWalkBound`. The public assumptions are the finite graph, its edge-count bound, the actual integer weight bound, the original nonempty `Chain s s w`, and the stated total-weight conditions. They do not assume a bounded witness, an integer circulation, a connected support certificate, an extreme point, a determinant estimate, or an Euler tour.

## Verified proof chain

### Integer determinant and active-point foundations

`Alternating.lean` defines signed deletion directly on ordered lists. It proves linearity, anticommutation, transpose symmetry, and repeated-row cancellation. `Rows.lean` derives row multilinearity and integer Cramer divisibility from those identities. `Determinant.lean` proves the Laplace expansion bound `p! * M^p`, then `(p*M)^p`, and finally the exact source bound. These results are ordinary kernel proofs.

`Kernel.lean` selects a maximal nonzero minor. If its columns do not cover all variables, explicitly defined cofactor determinants produce a nonzero integer direction annihilating every row. Thus the full-rank-or-kernel alternative is proved rather than assumed.

The source uses a compact real polytope and an extreme point. `Fractions.lean` and `Faces.lean` establish the needed rational statement directly with integer numerators and a positive common denominator. Among positive-margin feasible points, choose one with the greatest number of active constraints. A deficient active set yields a nonzero integer kernel direction; its sign preserves the positive margin. Boundedness supplies a blocking inequality. A finite minimum of slack-to-derivative ratios gives an exact rational boundary step, retaining every active equality and adding a new one. This contradicts maximality and produces a full-rank active point.

`Scaling.lean` applies the proved Cramer divisibility and scales by the nonzero active determinant's absolute value. Every original inequality and the strictly positive margin survives. The resulting integral point has the exact determinant bound; no rational-field, linear-programming, or convexity theorem is introduced as an assumption.

### Exact normalized cone

`Simplex.lean` encodes one variable per supported edge and one common margin. It includes the normalization `sum x=1`, the inequalities `x_e>=t`, all weak or strict homogeneous constraints, and explicit redundant coordinate bounds. The complete equivalence between the indexed inequality matrix and these conditions is proved. Its coefficients have absolute value at most `max(1,D)` and it has exactly `s+1` variables for support size `s`.

`Cone.lean` normalizes the original positive integer multiplicities and chooses initial margin numerator `1`. It then obtains positive integral multiplicities with total `K`, preserving every chosen strict inequality and satisfying `K<=L`. The dimension and bound do not depend on the number of weight coordinates or incidence equations.

### Actual walk, multiplicities, and Euler reconstruction

`Counts.lean` proves the exact support list, the traversal-count identity, indexed multiplicity sums, and the semantics of a literal list of repeated edge copies. Its incidence-flow identity telescopes along the actual `Chain` relation.

`Circulation.lean` encodes both signs of every vertex-incidence equation together with the requested weight inequalities. The original walk supplies every initial equation. The small positive integer solution yields a list of actual graph edges with precisely the original support, exact total length `K`, balanced incoming/outgoing copy counts at every vertex, and the required weak and strict totals.

`Euler.lean` reconstructs an actual closed walk from those copies. Bounded maximal trails close by the proved balance identities. If copies remain, propagation along the original closed walk finds an unused edge whose source lies on the existing closed trail. A new closed subtour is spliced there, increasing the used-copy count. Finite maximality finishes the reconstruction. The conclusion is a list permutation of all edge copies, preserving every parallel label and multiplicity, at the original starting vertex.

`Main.lean` transfers lengths, support, and every weight sum through that permutation and supplies all source variants.

## Validation

- Lean4.19.0 build: all13 package modules passed.
- Independent `lean4checker` replay: all13 modules passed.
- All23 registered endpoint axiom audits contain only `propext`, `Classical.choice`, and `Quot.sound`.
- Local checker replay:4.230 seconds in total,0.559 seconds for the slowest module, peak383396KiB resident memory. Checker plus direct endpoint audit took5.178 seconds.
- The parent independently reviewed all11 foundation/circulation modules and the separate Euler module against the source before final packaging.

The package uses no placeholder proof, native evaluator trust, assumed small-witness lemma, or substitute larger arithmetic-automaton bound.

## Limits

This package completes Theorem201.4. It does not itself enumerate the bounded template graph's walks, synthesize Theorem201.5's stated uniform thresholds, prove Theorem201.6's general affine-template extension, assert a concrete accepted decimal certificate, or conclude that196 has an infinite nonpalindromic orbit. Those are separate statements requiring their own bridges.

Files: `lean/P196/Certificates/Graphs/ClosedWalkBound/`; registry fragment: `lean/registry.d/certificates/graphs/closed-walk-bound/ClosedWalkBound.json`; compact result: [PaperClosedWalkBound](../../../results/certificates/bounded-templates/finite-multigraph-closed-walk-bound.md).
