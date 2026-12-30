# Explicit finite decision for bounded original templates

## Source and complete scope

This package formalizes [REPORT_201](decidability-paper.md), Theorem201.5 and its conditional ordinary-integer consequence. It uses the complete original finite template graph from `PaperBoundedTemplateGraph` and the exact closed-walk shortening theorem from `PaperClosedWalkBound`.

For every natural block cap `b`, including zero, retain the source quantities

\[
S_b=\sum_{a=0}^{b}19^a,\qquad N_b=16S_b^3,\qquad
E_b=N_b(b+3)^4,\qquad D_b=2b+2,
\]

and define exactly

\[
L_b=((E_b+1)D_b)^{E_b+1},\qquad M_b=D_bL_b.
\]

The package proves that a certificate accepted by the unchanged `Agent109.Cert.check`, with every original block `B`, `A`, and `C` of length at most `b` at every phase, exists if and only if the original finite graph has a nonempty closed walk of length at most `L_b` whose two total signed gains are nonnegative. All16 original phases, all literal trim choices, actual raw carry/fold equations, and the original `StepPal` condition are inherited unchanged from the complete graph package.

It then constructs the source's literal accumulated-drift graph, proves its exact size, and defines an executable Boolean finite cycle search. The result of that search is equivalent to the original bounded-certificate existence statement in both directions. It is a total decision procedure, with no assumed closed-walk cutoff, reset-cycle completeness, or finite-search oracle.

## Statement and module mapping

All endpoint names below are in namespace `PaperTemplateDecision`.

| Source claim | Verified endpoint and implementation |
| --- | --- |
| Exact length bound `L_b` | `lengthBound_source`; `lengthBound` reduces the previously proved `max(1,D_b)` form using `D_b>=2` |
| Original indexed walks and actual labelled edge lists agree | `toList_chain`, `toList_totals`, `ofList_closed`, `ofList_totals` in `Walks.lean` |
| Accepted bounded certificate iff nonnegative walk of length at most `L_b` | `bounded_acceptance_iff_short_walk` |
| Every prefix gain lies in `[-M_b,M_b]^2` | `walk_prefix_budget` in `Thresholds.lean` |
| Exact initial thresholds and uniform interval | `uniform_threshold_initial`, `uniform_threshold_bounds`, `source_threshold_certificate` |
| Literal augmented state set and exact count | `mem_augStates`, `augStates_nodup`, `augmented_graph_count` in `Augmented.lean` |
| Exact advance/reset semantics | `augmented_step_semantics`, `augmented_reset_semantics`; edge list is duplicate-free |
| Every augmented cycle contains a reset | `augmented_cycle_has_reset` in `Paths.lean` |
| Augmented cycle iff bounded nonnegative original walk | `augmented_cycle_iff_short_walk` |
| Actual finite directed cycle cutoff and exhaustive search | `vertex_bounded_cycle`, `cycleSearch_iff` in `CycleSearch.lean` |
| Boolean answer iff original checker acceptance exists | `decision_iff_checked`, `decision_false_iff` in `Main.lean` |
| Positive answer supplies the source thresholds | `decision_uniform_certificate` |
| Positive answer implies an ordinary positive integer with no palindromic iterate | `decision_ordinary_consequence`, `augmented_cycle_ordinary_consequence` |

## Exact original-walk and threshold bridges

`Walks.lean` converts the original cyclic indexed walk to a list of its actual arcs. The list has exactly the same period and the same two gain sums. Conversely, any nonempty actual closed edge-list walk determines a cyclic indexed walk; the proof derives adjacent endpoints and the closing endpoint from the genuine graph chain. The out-of-range `getD` default never participates in a valid phase. Applying the separately proved Theorem201.4 therefore produces the exact source bound without changing the edge semantics or replacing a closed walk by a simple-cycle assumption.

For a short walk with prefix gains `s_i`, `Thresholds.lean` defines

\[
\lambda_{i,1}=2+M_b+s_{i,1},\qquad
\lambda_{i,2}=2+M_b+s_{i,2}.
\]

The signed expressions are proved at least two before conversion to natural numbers, so no truncation changes them. Both initial coordinates equal `2+M_b`, and every phase coordinate is between `2` and `2+2M_b`. At the final edge, nonnegative total gain gives the required cyclic inequality back to the initial threshold.

`uniformCertificate` keeps the walk's period, all states, and every literal trim; it replaces only the two lower-bound fields by these exact thresholds. The original `LocalOK` conditions and unchanged Boolean checker are then proved. `checked_iff_uniform_thresholds` shows that imposing this displayed threshold form and the finite period bound loses no accepted bounded instance. No additional realization, positive-head, or symmetric-center hypothesis is added to the certificate-existence equivalence.

## Literal finite graph and complete cycle equivalence

An augmented state is exactly

\[
(v_0,v,k,z_G,z_H),\qquad
v_0,v\in V(\mathcal G_b),\quad 0\le k\le L_b,\quad -M_b\le z_G,z_H\le M_b.
\]

The explicit list is the Cartesian product of the two original vertex lists, the clock range, and the two complete signed integer intervals. It is duplicate-free and has exactly

\[
N_b^2(L_b+1)(2D_bL_b+1)^2
\]

members, hence also satisfies the source's stated upper bound. No reachability or positive-drift filtering is used in this count.

An advance edge keeps `v_0`, follows an actual original arc from `v`, increases `k` by one, and adds the arc's actual two signed gains. It exists precisely when the old clock is below `L_b` and the new drift remains in the displayed box. A reset edge exists precisely when the current vertex equals the origin, the clock is positive, and both drift coordinates are nonnegative; its target is `(v_0,v_0,0,0,0)`.

Along a path containing no reset, the clock increases by exactly the number of edges, so a nonempty closed path must contain a reset. Starting immediately after a reset, the `Represented` invariant reconstructs an actual original edge list with endpoint equal to the current vertex, length equal to the current clock, and gain sums equal to the current drift. A later reset restarts this invariant with the empty list. Rotating an arbitrary augmented cycle after one of its reset edges reaches an accepting reset source and yields the required positive-length original closed walk, even when the cycle contains several resets.

Conversely, every bounded nonnegative original closed walk gives the literal augmented prefix states and advance edges; the prefix bound keeps all of them in the box. Its accepting endpoint has a reset edge back to the initial state. Thus both directions use actual directed paths, rather than only vertex tables or an asserted correspondence.

`CycleSearch.lean` supplies a generic total search on the existing finite directed multigraph type. From any nonempty actual closed walk, it keeps the first edge and shortens the remaining return path by the verified finite simple-path argument. This derives a nonempty closed walk with at most the number of vertices. The Boolean search enumerates all actual closed walks of lengths `1` through that vertex count. `cycleSearch_iff` proves its exact correctness, including loops, repeated vertices, and parallel edge labels. `boundedDecision` applies this executable search to the augmented graph; `boundedCertificateDecidable` also exposes the resulting `Decidable` value for the original existential proposition.

## Ordinary-integer connection and limits

A positive Boolean answer supplies an original accepted certificate. `Agent112.Admissibility.certificate_existence_of_check` supplies an ordinary nonpalindromic orbit from that unchanged checker. The existing `Agent109.Compat` equalities restate the conclusion with the original `Lychrel196.Palindrome` and `Lychrel196.orbit`. Positivity of the initial integer follows from nonpalindromicity at time zero, since zero is a palindrome.

This implication is conditional. The package supplies no accepting instance, does not run the astronomically large graph search at any cap, and makes no conclusion about the particular integer196. A negative decision excludes the bounded original certificate class at that supplied cap; it does not exclude all possible nonpalindromic integer orbits. The source bound is an existence and termination bound, with no practical runtime claim.

Theorem201.5a is already covered separately by `PaperTemplateCaps`. Theorem201.6's extension to general uniform-translation templates is outside this package.

## Validation

An independent read-only semantic review passed against REPORT201.5, including exact original-checker semantics, threshold reconstruction, reset-cycle extraction, finite search completeness and the conditional ordinary-integer conclusion. Publication is gated by the official isolated `python3 tools/verify.py --changed` kernel-replay and endpoint-audit run.

- Lean4.19.0 compilation: all6 package modules passed.
- Independent `lean4checker` replay: all6 package modules passed.
- All32 registered endpoint axiom audits contain only `propext`, `Classical.choice`, and `Quot.sound`.
- Local checker replay took2.192 seconds; the slowest module took0.639 seconds and peak resident memory was413096KiB. Checker replay plus the direct endpoint audit took3.814 seconds.

The package uses no placeholder proof, new axiom, native evaluation trust, assumed bounded witness, or altered original checker.

Files: `lean/P196/Certificates/Returns/TemplateDecision/`; registry fragment: `lean/registry.d/certificates/returns/template-decision/TemplateDecision.json`; compact result: [PaperTemplateDecision](../../../results/certificates/bounded-templates/explicit-finite-decision.md).
