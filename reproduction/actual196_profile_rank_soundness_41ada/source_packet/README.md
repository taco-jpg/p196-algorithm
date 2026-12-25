# Ranked native predecessor support

**Status: UNCOMPILED Lean candidate.** No compiler, official checker, imported audit, numeric control, or native query has run for this source.

The existing native-product relation `Reach` records real paths from the unique seed. Local predecessor support alone allows an arbitrary Rc assignment to support itself through a disconnected cycle. This candidate adds a natural-number rank to one selected real predecessor of each true non-seed cell. Induction on that rank gives Rc contained in Reach. The already accepted forward-closure theorem gives the opposite inclusion, yielding pointwise exactness for supplied direct rows 和 quotient rows.

The selected predecessor retains its native row, fixed representative, both DFA transitions 和 a true previous Rc cell. The source imposes no rank condition on every incoming edge. Directed cycles in the full transition graph remain possible when the true cells also have decreasing selected predecessors leading to the seed. Collectors, last-output witnesses 和 all original finish conditions remain unchanged.

This is the converse interface for the separate bounded-depth candidate. It uses only the already accepted ProfileRcLeastWitness module, so it does not depend on that uncompiled candidate. The source does not emit rank clauses, prove numeric CNF equivalence, construct a closed safe DFA, or resolve P196.

Three public endpoints appear in `endpoint_plan.json`; the complete candidate is `ProfileRankSoundness.lean.txt`. Exact accepted source references 和 the bounded duplicate search are retained beside it. No global absence claim is made.
