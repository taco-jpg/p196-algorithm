# Exact native closure factoring

Status: source ready, Lean verification pending.

Two exact existential factorizations of the same original native45 closure condition. Input-first preserves fixed rc/x; output-first preserves fixed rc and existentially reconstructs x. The preferred output-first representation has572*N^3+1139*N^2+1 clauses after three singleton aliases. All three source modules and19 endpoints remain uncompiled; P196 remains unresolved.

The original block has `1+1535*N^3+46*N^2` clauses. Input-first sharing gives `1+968*N^3+975*N^2`. Output-first sharing gives `1+572*N^3+1139*N^2`:492 source/output pairs,80 target/input pairs,77 shared collectors 和3 singleton aliases. The205 long finishes share19 output-final predicates in both representations. At29 states the preferred block has14,908,408 clauses, compared with37,475,802 originally.

The supplied Lean sources retain the same DFA, original native bounds, complete transition membership 和 original terminal behavior. The table source includes exact membership, singleton-alias 和 count statements for both orders. Their canonical compilation, official kernel replay 和 axiom audits are still pending. No constructor query or new trajectory has run.

The input-first source has an independent semantic review; its optimized count additionally depends on the explicit singleton aliases checked in the table/encoder. Output-first sources passed independent mathematical source review803ea728f030cf7835fd80034192e9632893d4fb; their Lean gate remains pending. The first canonical attempt requires the exact accepted imported objects, matching ledger keys 和 genuine Lake auxiliary files already present in the visible cache. Its read-only preflight stops before Lean if any required input is missing. New proof receipts are published on the isolated research branch.
