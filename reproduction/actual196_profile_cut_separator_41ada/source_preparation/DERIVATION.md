# Finite separator source

**UNCOMPILED.** Four Lean endpoints.

Form the finite cut of canonical cells that the reference Rc marks true but that are unreachable. Select all false canonical Rc atoms 和 all false transition atoms in the native alphabet. A possible entering edge with none of these atoms would have a reachable outside predecessor 和 two true transitions, contradicting its target's unreachability.

The existing finite-clause theorem supplies a clause valid for any CutSupport witness with the SAME starting state. Every selected literal is false in the reference assignment when its pivot is true. The source separately constrains representative, coordinate 和 alphabet domains. It reuses the accepted carrier-membership 和 output-alphabet declarations.

Reference Rc need not already satisfy forward rows or CutSupport. The list of false atoms is deliberately coarse; compactness is not claimed. The starting-state equality is essential to seed exclusion. Numeric allocation, an executable emitter, a current candidate 和 CNF equivalence remain absent.

Compile after the pending LoopCut, CutExactness 和 FiniteCutClause verification chain; verify the actual resulting object. Do not rebuild accepted dependencies.
