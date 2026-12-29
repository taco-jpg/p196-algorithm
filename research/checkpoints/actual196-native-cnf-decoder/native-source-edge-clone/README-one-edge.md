# Minimal persistent source-edge clone and generic cofinal tail obstruction

Parent a5182c38d4bd240999cb35dbd9fe23b0d8939e72, native #629.

The compact223 original selected profile transition skeleton splits
all previous aliases but actual [6,13],none shares a state with
[2,17,14,4,7,12],none. Instead of another output-head predicate,
clone ONLY the projected incoming edge from state6 reading coefficient13
to state22. The clone state223 has the same original projection,
and remembers only whether this was the most recent edge. This is a
single-state, persistent (not finite-exception) source-history refinement.

OneEdgeClone.lean: generic edge clone projection is verified on every
word, final labels initially retain exact original base language. A
surjective original projection and a genuinely split fiber require at
least one extra state (finite injection argument); this is minimal in
that sense, not a global DFA state lower bound. The 224-state instance
has Safe(image), accepts seed, and separates the prior alias.

New exact obstruction: actual [7]→[15]→[6,13], then alias [1,5,13],none
→[2,11,7],none, aliases [2,15,2],none→[5,10,5],none (base54 forbidden).
Original checkCounter exact path [.row 12 3,.row 23 22,.row 1 6] true.
Every terminal relabel and greatest repair of the 224-state transition
skeleton fails. Scalar shortest chain length 4 vs old length3 is
diagnostic, not claimed as an exact shortest certificate.

AllOneEdgeClones.lean strengthens this to EVERY single projected
source-edge clone (arbitrary source state and arbitrary Nat coefficient),
not just the displayed 224-state instance. If the edge is not
(state6,13), actual [6,13] stays in projected original state22.
The two physical bad-source prefixes [2,17,14,4,7,12] and
[2,17,14,4,7,12,9] both project to 22 but their last projected edges
are (6,12) and (22,9), respectively. At most one can be redirected by
the chosen clone. At least one remains aliased with actual [6,13],
and its physical image is base54 forbidden. The added variant emits
[5,15,9,9,15,5,0],none; exact checker path for clone(6,12) also checked.
If selected edge is (6,13), use the four-link obstruction above.
Thus every possible one-edge clone and every relabel thereof fails
original checkSparseRepair, proved symbolically, no enumeration.
This does not rule out multiple edge clones or arbitrary state splits.

ActualPrefixSupply.lean proves unbounded actual folded prefix length
from exact strict numeric rank growth and bounded-column width bound,
all actual head coefficients legal and positive when nonempty,
terminal center legal, and every actual word accepted under original
Closed/seed. This is the input supply for the pending concrete cofinal
rank obstruction.

CofinalTrace.lean: exact chronological original row×source DFA×output
DFA paths with both coefficient lists; original Walk backfill and
terminal-extra semantics. Any marked set of reachable joint nodes
with a marked predecessor for each node supplies arbitrary-length
exact physical edges. No SCC exhaustion assumptions.

TailRefinement.lean: a generic rank certificate with cofinal physical
links rules out arbitrarily long accepted words for any Closed,
seed-accepting refinement whose terminal LANGUAGE beyond a finite
length depends only on selected skeleton state and center. This covers
finite exact-prefix exceptions and expiring clone states, as well as
decorated implementations with the same eventual terminal language.
The instantiation for every long compact223 physical word is a
separate sparse rank certificate still under verification; only the
conditional generic theorem is asserted here.

Five exact modules, 56 audited endpoints. Verification is strict Lean 4.19.0 source compilation, same-object
official lean4checker replay, fresh imported type/axiom audit; exact
receipts attached, permitted axioms only. Exact receipt verification-one-edge-summary.log, raw logs include preliminary corrected failures separately. No arbitrary all-N result
or passing original repair. No ref changes.
