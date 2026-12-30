# Two-step carry-tagged actual transport

Status: NOT_INVOKED. This module defines one finite checker and one actual-row theorem.

The finite checker quantifies three Fin 2 witnesses. It selects the source list by the first witness, computes two successive full partial-prefix outputs, and retains both partialEdgeB premises, both actual target guards, the clock-one boundary condition on the second edge, and the three-row boundary condition on the first edge. The final tree is selected by the third witness. No new tree representation is introduced.

The actual theorem binds the three witnesses to the same consecutive cap rows. Clock zero forces advance s=0, so source and middle prefixes both have depth k. The second ordinary edge is at s+1<=52; its target has depth k-advance(s+1). The final row can be normalized phase53. Its carry bound comes directly from that actual full cap edge and the original norm-carry bound, with no unsupported phase53 call to the old window bridge.

Both phase-offset equalities normalize only the known exterior ports and clock. Unknown rows and inward carries are never identified across offsets. After rewriting the two generated outputs to the exact actual prefixes, the finite checker and original contains_mem give final membership.

Original source/qualification records are preserved. New dependencies 75e11,1623,5da,af730,c8f and this module remain NOT_INVOKED here. Source-level peer receipts do not imply native acceptance. No model, selector, compiler, original payload, cache installation or ref operation was performed.
