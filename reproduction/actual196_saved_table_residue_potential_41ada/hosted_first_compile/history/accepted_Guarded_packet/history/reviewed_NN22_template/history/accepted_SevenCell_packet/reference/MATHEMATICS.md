# Seven-cell obstruction

The existing 21-state lower bound is reused, not reproved. The earlier split-only family was obstructed by [10,3,7] -> [1,4,10,16], with [1,1] forbidden. The new proof observes that [10,3] returns to the start state; its final seed symbol may therefore lead anywhere. Seven transition equalities suffice. All remaining transitions and final bits are unrestricted.

This excludes a specific transition pattern in any closed, safe 21-state seed-accepting DFA. It does not exclude every 21-state DFA. The source is awaiting its first strict Lean compilation, kernel replay and endpoint axiom audits. No compiled theorem or P196 resolution is claimed.
