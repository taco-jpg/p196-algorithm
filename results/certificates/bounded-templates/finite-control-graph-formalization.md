# Complete finite graph for bounded original templates

**LEAN-VERIFIED.** Converts [REPORT_201](../../../reports/certificates/bounded-templates/decidability-paper.md) Theorem 201.2 and its exact cyclic-threshold equivalence.
For every b>=0, all 16 phases and all three bounded blocks form a duplicate-free state set of size 16*S_b^3, where S_b=sum(a=0..b,19^a)=(19^(b+1)-1)/18.
Every edge keeps the actual raw carry/fold equations, literal trims, target block cap and original StepPal test.
Actual lengths derive every trim bound; unique targets give a complete duplicate-free edge list of size at most N_b*(b+3)^4.
The exact signed gains have absolute value at most 2b+2, including b=0; the sharper source inequalities are also proved.
The finite safety test is equivalent to normalized-word palindromicity for all legal syntactic states and all band lengths at least 2.
Exact symbolic updates and their conditional ordinary-integer step and safety bridges are proved from the existing normalizer.
An accepted bounded original certificate exists iff the finite graph has a nonempty closed walk with both total gains nonnegative.
Both directions preserve the displayed period; synthesis preserves every state, trim and total gain and uses the unchanged checker.
No bounded-walk cutoff, termination claim from 201.4/5, general 201.6 extension, concrete cycle or decimal Lychrel/196 result is asserted.
Lean: `lean/P196/Certificates/Graphs/BoundedTemplateGraph/`; registry: `lean/registry.d/certificates/graphs/bounded-template-graph/BoundedTemplateGraph.json`; [coverage](../../../reports/certificates/bounded-templates/finite-control-graph-formalization.md).
