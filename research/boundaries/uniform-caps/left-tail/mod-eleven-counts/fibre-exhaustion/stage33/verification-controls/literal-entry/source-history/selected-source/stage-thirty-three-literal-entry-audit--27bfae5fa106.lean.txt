import P196.OriginalCountObserver.StageThirtyThreeLiteralEntry

namespace P196.OriginalCountObserver.StageThirtyThreeLiteralEntryAudit

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent107.FoldedTransducer.FirstCountFourModEleven

set_option autoImplicit false
set_option Elab.async false

theorem numeric_stage33 :
    Lychrel196.orbit 196 33 = 17653692772973576 :=
  StageThirtyThreeLiteralEntry.numeric_stage33

theorem canonical_stage33
    (d q : Nat → Nat) (L : Nat)
    (hCan : Canonical 196 d L)
    (hRep : ∀ i, i < L → columnSum d L i = q i) :
    foldPrefix (iterPairs q L 33).1 (iterPairs q L 33).2 =
      StageThirtyThreeWords.targetWord :=
  StageThirtyThreeLiteralEntry.canonical_stage33 d q L hCan hRep

theorem literal196_stage33 :
    foldPrefix (iterPairs seed196Columns 3 33).1
      (iterPairs seed196Columns 3 33).2 =
      StageThirtyThreeWords.targetWord :=
  StageThirtyThreeLiteralEntry.literal196_stage33

#print axioms numeric_stage33
#print axioms canonical_stage33
#print axioms literal196_stage33

end P196.OriginalCountObserver.StageThirtyThreeLiteralEntryAudit
