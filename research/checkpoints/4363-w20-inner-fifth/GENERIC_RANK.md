# Generic positive-rank descent extraction

UNCOMPILED DRAFT; root owns the only coordinated compiler/replay gate.

DeletionRank.lean extracts the proof of U5ThirdColumn.three_columns_core from
lean/P196/U5Interface/ThirdColumn.lean, retrieved Git blob
63a924b9a9dde680c118545b572a94ca813a36b7. No U5 finite table or interface is imported
or reproved.

API: P196.DeletionRank.rank_zero_of_bidirectional_decrease.
For arbitrary T, next 和 prev with next(prev t)=t, a Nat rank, 和 a Boolean
deletion direction, every positive-rank actual edge must decrease the positive
rank forward if removedOut=true or backward if removedOut=false. Strong induction
on the rank then proves every actual time has rank zero. Finiteness of T, a fixed
period, 和 prev(next t)=t are unnecessary.

The new240 consumer must supply these hypotheses from the SAME actual rows,
including next(prev 0)=0 through the original239->0 edge. This generic lemma
does not establish any sparse table, graph-completeness claim, physical edge,
or cap witness. The finite certificate 和 physical bindings remain separately
required. The proof is an explicit term with no sorry, admit, or custom axiom.
