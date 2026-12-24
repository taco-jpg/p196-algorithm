# Exact native closure factoring

Status: uncompiled source; canonical gate pending.

Exact existential factoring of original native45 closure predicates for every DFA state count. Shared edge targets and one-letter final observations preserve NativeClosureRows. Singleton targets reuse their existing X literal. Sources remain uncompiled; P196 remains unresolved.

The872 native transition rows have510 distinct target/output pairs:167 singleton groups 和343 shared groups. The205 long finishes have19 output-final targets. The proposed closure formula is `1+968*N^3+975*N^2`; at29 states this is24,428,528 clauses. These are computational table counts until the supplied Lean finite certificate passes its own gate.

The semantic source constructs both directions of existential equivalence for the SAME original DFA. The table source checks complete group coverage, singleton aliasing 和 counts. No29 query, solver call or arithmetic trajectory runs in this preparation. Any later model retains the original independent closure 和 safety checks. The prior27 timeout remains UNKNOWN.
