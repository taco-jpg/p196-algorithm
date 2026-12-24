# Complete finite binary arithmetic graph

**LEAN-VERIFIED.** Completes REPORT_201 Theorem201.7 for every finite signed integer matrix and right-hand side.
The exact duplicate-free graph has R=product_j(2*max(abs(b_j),sum_l abs(A_jl))+1) states.
Its edges are precisely every integral binary-digit transition p→(p-Au)/2, with proved box invariance.
Nonnegative integer solutions exist iff zero is reachable from b; both directions construct full witnesses.
Loop removal derives a path shorter than R and a solution with every coordinate below2^R.
The executable Boolean search, literal slack matrix, strict/negated inequalities and full Boolean formula decision are sound and complete.
Negative coefficients/right-hand sides, zero dimensions, empty paths and empty conjunctions/disjunctions are included.
No assumed search cutoff, external arithmetic oracle, template-graph theorem, practical complexity claim or decimal Lychrel conclusion.
Lean: `lean/P196/Certificates/Graphs/FiniteArithmetic/` (7 modules,35 registered endpoints).
Registry: `lean/registry.d/certificates/graphs/finite-arithmetic/FiniteArithmetic.json`; root: `P196.PaperFiniteArithmetic.Main`.
Full source mapping: `reports/certificates/finite-arithmetic/linear-inequality-decision-graph.md`; independent kernel replay and endpoint axiom audit precede publication.
