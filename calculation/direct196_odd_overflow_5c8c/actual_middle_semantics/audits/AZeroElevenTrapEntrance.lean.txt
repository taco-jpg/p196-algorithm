import P196.Direct196Overflow.AZeroElevenTrapEntrance
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroAbsorbingPair
set_option autoImplicit false
set_option Elab.async false

example : ∀ (f0 f1 f2 e0 e1 e2 : State),
    f0.overflow = 1 → e0.overflow = 0 →
    f0.low ≤ 1 → e0.low ≤ 1 →
    Transition f0 5 f1 → Transition f1 9 f2 →
    Transition e0 5 e1 → Transition e1 15 e2 →
    emit f0 5 f1.high = 5 →
    emit f1 9 f2.high = 15 →
    emit e1 15 e2.high = 11 →
    Trapped f2 e2 :=
  Direct196Overflow.AZeroElevenTrapEntrance.five_nine_five_fifteen_enters_trap

#print axioms Direct196Overflow.AZeroElevenTrapEntrance.five_nine_five_fifteen_enters_trap
