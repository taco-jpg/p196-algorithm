# Exact finite arithmetic graph: complete source theorem

## Scope and source

This package formalizes **Theorem201.7** in [REPORT_201.md](certificates/bounded-templates/decidability-paper.md), including its equality graph, the derived finite state and solution bounds, the slack-variable reduction, and the extension to arbitrary finite Boolean combinations of integer linear inequalities. It verifies the algorithm already described in that source.

The public matrix has type `Fin m -> Fin d -> Int`, the right-hand side has type `Fin m -> Int`, and a solution has type `Fin d -> Nat`. Every matrix entry and right-hand side may be negative. Either dimension may be zero. There is no supplied coefficient, solution, path-length, or state cutoff.

`finite_arithmetic_graph` combines the exact box, its duplicate-free cardinality, closure under every actual binary edge, the executable equality decision equivalence, and the source solution bound. `solveFormula_spec` is the complete finite Boolean-formula decision theorem. These statements do not formalize the other bounded-template theorems in REPORT201.

## The literal graph

For each row, `absMass` is the sum of the absolute values of its coefficients; `absMass_ofFn` identifies it with that literal finite sum. The bound is exactly

`M_j = max(abs(b_j), sum_l abs(A_jl))`.

`intRange M` enumerates every integer from `-M` through `M`, once. `choices` takes the full finite product of these coordinate lists. `mem_box` proves its exact membership condition, and `box_length` and `box_nodup` give a duplicate-free list of exactly

`R = product_j (2*M_j+1)`

states. The empty product is1, as required when there are no equations.

`binaryWords d` contains every function from `Fin d` to `{0,1}`. `edge A p q` checks all of them and tests the literal integer equations

`p_j = (A*u)_j + 2*q_j`.

`edge_iff` proves that the executable Boolean has exactly this meaning. `step_division_iff` proves the equivalent source description: each coordinate of `p-Au` is divisible by2, and `q=(p-Au)/2`. This includes negative residuals and uses exact integer division; parity is not discarded.

`dot_binary_bounds` proves `-(sum abs A_jl) <= (Au)_j <= sum abs A_jl` for every binary vector. Together with the literal edge equations, it yields `step_stays_in_box`. The initial state `b` is in the box, and the zero state is also in it. Thus no graph edge is removed by an unproved bound.

## Equality solutions and graph paths

`dot_split` is the exact least-significant-bit identity

`A*z = A*(z mod2) + 2*A*(z/2)`.

`solution_path` extracts a common finite binary expansion of all coordinates of any nonnegative solution. Every step is a genuine binary edge, every residual remains in the proved box, and the final state is zero. `maxCoordinate` and its proved coordinate bound supply a finite common expansion length for every finite vector; no maximum is assumed from the caller.

Conversely, `path_solution` decodes a full accepting path. The empty path gives the zero solution. Each nonempty path prepends its actual edge digit and doubles the remaining decoded solution. The theorem proves both the original matrix equation and the bound `z_j < 2^k` for a path of length `k`. Edge digits are recovered from the proved Boolean semantics, rather than supplied as an extra witness premise.

`equation_iff_path` is therefore the complete two-way correspondence between `A*z=b` over nonnegative integers and reachability of zero from `b` inside the exact finite box. When `b=0`, the empty accepting path is retained.

## Derived termination and solution bounds

`chain_simple` removes repeated states from any finite path while preserving its endpoints and every remaining edge. The retained vertex sequence is a sublist of the original sequence and is duplicate-free. `finite_path_bound` compares this list with the finite vertex cover and derives a path with strictly fewer than `R` edges. It does not assume that the input path was shortest.

`equation_iff_short_path` specializes this result to the source arithmetic graph. `bounded_solution` decodes the shortened path and proves every coordinate is less than `2^R`, exactly the source's stated bound. The proof actually retains the stronger path-length inequality `k<R`.

`search` is an explicit Boolean reachability recursion. It accepts an empty path when the endpoints agree, and otherwise checks the finite successor list while decreasing its natural fuel. `search_spec` proves soundness and completeness at each fuel value. `search_exact` uses the independently derived path bound to prove that the vertex-list length suffices. `solveEquations_spec` combines this executable search with the original matrix equation.

The use of `Classical.choice` in loop-removal existence proofs does not occur in the executable graph enumeration or decision definitions. Finite function equality is decided by comparing every finite coordinate.

## Inequalities and every finite Boolean combination

`slackMatrix` is the actual augmented matrix `[A I]`, with `d+m` nonnegative variables. `dot_slack` proves its full row formula. `inequalities_iff_slack` constructs nonnegative integer slacks from `b-Az` in one direction and recovers every original inequality from the augmented solution in the other. `solveInequalities_spec` is consequently a complete Boolean decision theorem for `A*z<=b`. A separate endpoint retains the derived finite solution bound for this augmented graph.

`strict_inequality` converts integer strict inequalities to a bound reduced by1. `negated_inequality` proves the exact sign-reversed row and bound `-b-1`; it does not confuse strict and non-strict complements.

`Formula` contains true, false, linear inequality atoms, conjunction, disjunction, and arbitrary nested negation. `Formula.dnf` computes the positive or negative disjunctive normal form. `dnf_exact` proves its semantics for both polarities. The conjunction operation uses the full Cartesian product of alternatives, and negation applies the proved integer atom complement.

`conjunctionMatrix` and `conjunctionRhs` compile every finite conjunction to its literal matrix. `conjunction_matrix_iff` proves the exact correspondence. `solveConjunction_spec` and `solveFormula_spec` connect the final Boolean tests to the original formula and a single common nonnegative variable vector. Empty conjunctions and disjunctions retain their true and false meanings; zero rows and zero variables are covered by the same proofs.

## Module map and verification

| Module | Complete responsibility |
|---|---|
|`Finite`|Finite coordinate products, exact signed box, duplicate-free counts and loop removal|
|`Linear`|Signed row algebra, all binary digits, original graph integrality and box invariance|
|`Search`|Executable bounded reachability and exact finite-graph semantics|
|`Equations`|Both equality/path directions, derived termination and `2^R` witness bound|
|`Inequalities`|Literal slack matrix, complete inequality equivalence, strict and negated inequalities|
|`Formulas`|Complete Boolean syntax, positive/negative DNF and original-formula decision|
|`Main`|The exact short-path and combined source theorem; all35 endpoint axiom reports|

All seven modules compile in Lean4.19.0 with Std and existing repository modules. The signed list-sum append lemma is imported from the existing registered seam proof. The package adds no assumption about matrix rank, feasibility, coordinate signs, a search cap, or external arithmetic output. The official repository gate performs independent `lean4checker` replay and audits the35 registered endpoint axioms before publication.

Only `propext`, `Classical.choice`, and `Quot.sound` are permitted. No admitted statement, new axiom, native evaluation proof, external arithmetic oracle, or numerical sample is used.

## Remaining separate REPORT201 obligations

This completes Theorem201.7. The original complementary-template graph and its checker correspondence, the closed-walk determinant bound in Theorem201.4, the bounded certificate decision of Theorem201.5, and the uniform affine-word graph generation/infinite-orbit theorem in Theorem201.6 remain separate statements. The arithmetic decision proved here supplies the specific arithmetic component those papers cite; it is not a proof of those larger reductions.

No practical complexity claim, accepting decimal certificate, infinite decimal reverse-and-add orbit, or decimal Lychrel existence conclusion is asserted.
