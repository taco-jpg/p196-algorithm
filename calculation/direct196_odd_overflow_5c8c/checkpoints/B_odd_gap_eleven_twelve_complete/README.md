# Complete twelve-row local computation

Status: **COMPLETE_COMPUTATION_NOT_LEAN_GRAPH_COVERAGE**. P196 remains undecided.

This completes the lost twelve-row calculation from d648ba831336a64793752afeb15215f53f90d6fc without rebuilding the published nine-row or eleven-row closures. It retains both twelfth growth choices after00011000100. For odd m>=5, the neutral branch has a finite-centre path exactly for m7 or m>=15; the growing branch exactly for m17 or m>=21. The growing branch's m19 gap is genuine in this local model.

The neutral centre-coaccessible projection contains243262 vertices and652422 arcs. Its reachable exact subsets have period2 from m26, checked at m28 andm29. The growing projection contains694784 vertices and1875117 arcs; its exact reachable subsets have period2 from m42, checked at m44 andm45. Every accepted vertex/path count is saved. These are set equalities, not equal-count heuristics. The recurrence is autonomous, so two consecutive parity equalities suffice for the computational classification. Forward and reverse arc totals agree in both coaccessible projections.

## Exact data and reproducibility

All initial states, weights, retained input/state histories, twelfth-row transition tables, terminal path indices, coaccessible bitsets, every finite subset delta, algorithms and per-step counts are saved. The nine-row graph and eleven-row neutral-pair table remain pinned dependencies. Coaccess bitsets are split into contiguous hex chunks with little bit order. Set deltas refer to the same parity two steps earlier and encode difference/run pairs with unsigned base128 varints. The decoder and exact roundtrip checks are included in graph_algorithms.js. Both parity frontiers begin empty before m4/m5. No full nested history array is needed.

The recovered counts differ from the old transient raw sets because this run first removes vertices that cannot reach the twelve-row terminal catalogue. Acceptance counts agree wherever both old and new observations were printed. The previous unsaved-set gap is closed by these complete durable deltas; no lost original values were fabricated.

## Centre semantics and Lean status

For h0 the oldest width is2m+8 and the post-last cutm+4 is its true even midpoint. For h1 the oldest width is2m+7, so the last common input is its odd centre at pre-last cutm+3. The gate is Terminal s(some q) and next.high=s.low. Requiring an empty centre after that transition would falsely force the two pre-last carry ports equal. The saved original Transition/emit choices supply bounded q, the started flag and the carry relation. A separate same-row semantic attachment source is assigned to issue_frontier, reusing accepted full-column and actual_terminal APIs.

The raw six-column multiplicity source/full1 is already preserved in the recovery parent:762 for h0 and816 for h1. That uncompiled source does not prove graph coverage. The whole graph language still needs a Lean certificate/completeness proof; no computational result here is labeled Lean-verified. No ordinary twelve-row witness or original196 ancestry is asserted. All verified source trees and prior accepted objects remain unchanged.
