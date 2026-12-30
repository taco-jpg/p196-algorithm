# Exact finite decision for general uniform-translation templates

## Source and complete scope

This package formalizes the complete mathematical proof of [REPORT_201](decidability-paper.md), Theorem201.6. It extends the previously verified original two-counter certificate theorem to the precisely stated general bounded uniform-translation class. The parameters are arbitrary

\[
r\ge1,\qquad B\ge0,\qquad H\ge1,\qquad D\ge0.
\]

For a template `v`, the literal least-significant-first coefficient word is

\[
P_v(x)=B_{v,0}a_{v,1}^{x_1}B_{v,1}\cdots a_{v,r}^{x_r}B_{v,r},
\qquad Q_v(x)=P_v(x)C_v\operatorname{rev}(P_v(x)).
\]

Every coefficient lies in `0..18`, including9. Every one of the `r+1` fixed half-word blocks and the center has length at most `B`. The center is symmetric and has an even midpoint coefficient when its length is odd. The exterior coefficient is positive. Every independent run counter satisfies `x_j>=H`. Adjacent equal symbols are retained as distinct syntactic run slots; no maximal-run or counter-merging assumption is introduced.

An exact uniform edge `(v,w,delta)` satisfies `|delta_j|<=D` and

\[
\operatorname{stepWord}(Q_v(x))=Q_w(x+\delta)
\quad\text{for every }x_j\ge H+\max(0,-\delta_j).
\]

Every retained vertex also satisfies

\[
\operatorname{normalize}(Q_v(x),0)\ne
\operatorname{rev}(\operatorname{normalize}(Q_v(x),0))
\quad\text{for every }x_j\ge H.
\]

These are the original actual word operations, connected to the original `Lychrel196` ordinary integer semantics. The edge and safety predicates are proved equivalent to executable tests over their entire indicated orthants.

The main `finite_template_decision` theorem states that the explicit finite reset-graph decision returns true if and only if an infinite ordinary positive reverse-and-add orbit exists within this exact uniformly safe translation class. `finite_template_rejection` gives the false direction. `finite_all_band_decision` and its rejection theorem give the corresponding complete decision when every independent counter must tend to infinity. The executable `Decidable` values use the same finite graph rather than classical choice.

## Literal normalization and exact arithmetic tests

`Model.lean` splits each fixed block into its individual columns. The input segment list is exactly the literal word, not an abstract recurrence or an assumed coefficient profile. If `f_v` is the number of fixed columns in the full mirrored word, then

\[
|Q_v(x)|=2\sum_jx_j+f_v,\qquad
f_v\le(2r+3)B.
\]

The list contains exactly `2r+f_v` input segments. All input lengths are positive on the required region.

`Normalize.lean` reuses the verified actual constant-run carry calculation. A positive run of coefficient `a`, inlet carry `e`, and length `n` emits its first digit `(a+e)%10`, followed by `n-1` copies of the stabilized digit `(a+(a+e)/10)%10`; the outgoing carry is `(a+e)/10`. The recursive symbolic scan proves equality with both the actual `Agent8.fixedDigits` and actual `Agent8.terminalCarry`. The final carry is appended exactly when the original normalizer appends it.

The computed carry and output symbols are independent of the positive run lengths. The output is a literal affine segment list with at most

\[
2\bigl(2r+(2r+3)B\bigr)+1
\]

segments. Zero-length tails remain in the list. `SourceLengths.lean` proves that their actual lengths are1,0, or `x_j-1`, and identifies the actual width increase with the computed overflow bit. It also derives the source's scalar pretest, with no extra balance hypothesis:

\[
f_v+\varepsilon=f_w+2\sum_j\delta_j.
\]

`scalar_length_iff` proves that this equation is equivalent to width equality throughout the entire guarded region; `uniform_length_balance` derives it from every genuine uniform edge.

`Affine.lean`, `Segments.lean`, and `Pairing.lean` connect integer affine endpoints to actual list positions. For each candidate mismatching folded column, `tripleFormula` consists of the two interval inequalities for an output segment, two for a reflected output segment, and two for a target segment. The unequal symbol-sum condition is retained. `pair_equals_iff_no_mismatch` proves both directions between literal paired-word equality and absence of any such witness, including empty segments.

For safety, the exact segment equality formula is applied to the normalized list and its reversal. Its negation is universal nonpalindromicity. Thus a satisfying assignment of the palindrome formula is an actual palindrome counterexample, and absence of an assignment is exact uniform safety. Constant outputs and zero-length segments are included.

The tests use the already verified `PaperFiniteArithmetic.solveFormula`, which decides arbitrary finite Boolean combinations of integer affine inequalities over natural assignments. For an edge, the substitutions are

\[
x_j=H+(-\delta_j)^++y_j,\qquad
(x+\delta)_j=H+(\delta_j)^++y_j,\qquad y_j\in\mathbb N.
\]

`translated_base` and `translate_cast` prove these are the exact signed translations. The natural-number representation does not truncate a negative counter. For safety the substitution is simply `x=H+y`. `Template.uniformTest_spec` and `Template.safeTest_spec` are full iff theorems for these actual universal predicates. No finite sample, supplied carry pattern, external arithmetic oracle, or assumed output formula occurs among their hypotheses.

## Finite graph and exact source bounds

Let

\[
S_B=\sum_{a=0}^{B}19^a,\qquad
N=19^rS_B^{r+2},\qquad
E=N^2(2D+1)^r.
\]

`Enumeration.lean` lists every syntactic bounded template exactly once. The list has exactly `N` members, including empty fixed blocks and centers. It filters by the actual center/exterior conditions and the complete safety test. It then enumerates every ordered retained endpoint pair and every signed vector in `[-D,D]^r`, filtering by the exact uniform edge test. The resulting actual finite multigraph has at most `N` vertices and at most `E` edges. Parallel endpoint pairs with different signed translation data remain distinct. `graph_exact` is the complete semantic membership theorem.

The separately verified `PaperClosedWalkBound` theorem supplies exactly

\[
L=((E+1)\max(1,D))^{E+1}.
\]

It applies to actual directed multigraph closed walks and retains the required weight signs. `shorten_growing_walk` covers both a nonnegative vector with at least one positive coordinate and a vector positive in every coordinate. No simple-cycle or disconnected-circulation substitute is used.

`Augmented.lean` constructs the source's literal accumulated-drift state set

\[
(v_0,v,k,z),\qquad
v_0,v\in\mathcal T_{r,B},\quad0\le k\le L,\quad z\in[-DL,DL]^r.
\]

The complete duplicate-free list has exactly

\[
N^2(L+1)(2DL+1)^r
\]

members. An advance edge follows an actual tested template edge, preserves the origin, increments the clock, and adds that edge's actual signed vector. A reset edge exists precisely when the current template equals the origin, the clock is positive, and the accumulated vector satisfies the selected growth mode. Its target has zero clock and zero drift at the same origin. These are exact edge iff statements.

`AugPaths.lean` proves the full cycle correspondence. A nonreset path increases its clock by its length, so every nonempty cycle contains a reset. Starting after a reset, the `Represented` invariant reconstructs an actual original edge list with the current endpoint, length equal to the clock, and displacement equal to every drift coordinate. Additional resets restart this invariant with the empty list. Rotating an arbitrary augmented cycle therefore produces an actual short growing closed walk even when the cycle contains several resets.

Conversely, every short growing original walk has literal augmented prefix states. The derived `D*period` prefix bound keeps them within the `DL` box, and the final state has the reset edge back to its start. The package reuses the already proved generic finite directed cycle search and its vertex-count cutoff. `boundedDecision` is that total executable search on this concrete graph.

## Infinite ordinary orbits and the converse

`Realization.lean` proves that every valid template at every admissible counter vector is the pair word of a canonical positive ordinary integer. It reuses the original constructive mirrored-word realization: a reflected coefficient `a` is split into `a-min(9,a)` and `min(9,a)`, and an odd midpoint is divided by2. Positivity of the exterior gives a positive most-significant digit. The original center condition is converted to the inductive mirrored predicate using the already verified exact palindromic-center decomposition.

`Trace` stores an infinite sequence of template controls and natural counter vectors, their lower guards, and actual graph edges labeled by the exact successive counter differences. `Trace.word_step` derives the actual symbolic update. Its canonical initial realization then determines a genuine ordinary orbit with exactly those pair words at every time. Every next ordinary output is nonpalindromic by the vertex safety theorem. `Trace.first_successor_safe` therefore selects the first ordinary successor as the safe seed; it imposes no palindromicity condition on the initial representative.

For the converse, the actual symbolic value strictly increases at each edge. The proof imports the original normalization/evaluation identity, which adds the positive reversed normalized value. Consequently the same control and the same counter vector cannot recur at two distinct times.

`Dickson.lean` proves the required finite-dimensional increasing-pair theorem. For one coordinate it constructs an infinite nondecreasing subsequence from the already verified attained tail infimum. Induction retains such a subsequence for each additional coordinate. Finite controls are handled by two extra natural coordinates: the index in the explicit vertex list and its complement in the list length. A coordinatewise increasing pair must then have the same control. Applying this to the distinct counter vectors gives a closed actual path with nonnegative, nonzero displacement. No bounded-counter, recurrent-control, or small-witness premise is supplied.

`Repeat.lean` proves the other direction directly. For a nonnegative closed walk of period `p`, define

\[
x_j(t)=H+Dp+\left\lfloor\frac tp\right\rfloor\Delta_j+
\sum_{a<t\bmod p}\delta_{a,j}.
\]

Every prefix sum lies in `[-Dp,Dp]`, so every counter is at least `H`. The exact step equation is proved before conversion from integer expressions to natural counters. Source and target lower guards therefore imply every required uniform edge guard. The control sequence and all edge labels repeat the actual closed walk. `source_cycle_realization` connects the exact common initial counters `H+Dp` and the entire repeated pair-word sequence to an ordinary positive integer and its nonpalindromic first successor.

For the all-band mode, `Growth.lean` uses the explicit limit condition `forall M, exists N, forall t>=N, forall j, x_j(t)>=M`. Positive total displacement in every coordinate makes the repeated trace satisfy this condition. Conversely, such a trace supplies a subsequence where all coordinates strictly increase simultaneously; the finite-control increasing-pair theorem then extracts a closed walk positive in every coordinate. This establishes the complete all-band decision, rather than only one direction or a total-length growth statement.

## Public endpoints and source map

All names below are in namespace `PaperUniformTemplates`.

| Source claim | Principal endpoints |
| --- | --- |
| Literal template, fixed columns and segment bound | `Template.segments_expand`, `Template.word_length`, `Template.fixedColumns_bound`, `Template.normalized_segment_bound` |
| Actual uniform normalization, terminal carry and affine lengths | `uniform_normalization`, `normalizeSegments_width`, `Template.output_length_form`, `Template.overflow_actual` |
| Exact scalar length pretest | `Template.scalar_length_iff`, `Template.uniform_length_balance` |
| Complete six-inequality mismatch and palindrome tests | `tripleFormula_spec`, `pair_equals_iff_no_mismatch`, `pairWordTest_spec`, `safeWordTest_spec` |
| Exact full-orthant template decisions | `Template.uniformTest_spec`, `Template.safeTest_spec` |
| Complete finite templates and edges with source bounds | `mem_templates`, `templates_length`, `templates_nodup`, `edges_bound`, `graph_exact` |
| Canonical positive ordinary realization | `Template.digit_realization`, `Template.ordinary_realization` |
| Exact closed-walk shortening bound | `lengthBound_source`, `shorten_growing_walk` |
| Infinite trace gives an actual growing return | `finite_control_distinct_increasing_pair`, `Trace.growing_return` |
| Actual repeated ordinary realization and first-successor seed | `source_cycle_realization`, `successful_decision_seed` |
| Both directions for all-band growth | `Trace.all_growing_return`, `positive_repeat_diverges`, `all_ordinary_iff_return` |
| Exact augmented graph count and edges | `augmented_graph_count`, `augmented_step_semantics`, `augmented_reset_semantics` |
| Complete augmented cycle correspondence | `augmented_cycle_iff_short_walk`, `boundedDecision_iff` |
| Complete ordinary existence and nonexistence decisions | `finite_template_decision`, `finite_template_rejection` |
| Complete every-band existence and nonexistence decisions | `finite_all_band_decision`, `finite_all_band_rejection` |

## Scope limits

This is a complete decision theorem for the exact supplied finite parameters and the source's full-orthant uniform-translation class. It does not establish that every informally described bounded-run orbit has that representation. Length-comparison guards, disappearing or new runs, unrestricted merging of counters, and unbounded shifts remain outside the class, exactly as stated in the source.

No positive decision instance is asserted, and the enormous searches have not been run. A negative answer concerns the specified class and parameters. The conditional seed theorem is not a decimal Lychrel existence proof and makes no claim about196. There is no practical runtime or complexity claim.

## Validation

All17 package modules compile with Lean4.19.0 and Std. Independent `lean4checker` replay accepted all17 modules, and all59 registered endpoint audits contain only `propext`, `Classical.choice`, and `Quot.sound`. Replay took6.318 seconds; the slowest module took0.672 seconds. Replay plus the direct endpoint audit took9.218 seconds, with peak resident memory506608KiB.

Independent read-only semantic review passed for all17 frozen modules against the exact source, including the five final growth/graph/length wrappers and both ordinary decision equivalences. Publication is subject to the parent's official isolated `tools/verify.py --changed` gate. No placeholder proof, new axiom, trusted native evaluation, external mathematical oracle, or modified original semantics is used.

Files: `lean/P196/Certificates/Returns/UniformTemplates/`; registry fragment: `lean/registry.d/certificates/returns/uniform-templates/UniformTemplates.json`; compact result: [PaperUniformTemplates](../../../results/certificates/bounded-templates/general-uniform-translation-decision.md).
