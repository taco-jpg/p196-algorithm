import P196.Direct196Nongrowth.ThreeProfileNextColumnBound
set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

theorem audit_three_profile_next_column_bound
    (d u r : Nat → Nat) (L j : Nat)
    (hd : Admissible L d) (hu : Admissible L u) (hr : Admissible L r)
    (hj : j<L)
    (hDNG : carry d L=0) (hUNG : carry u L=0)
    (hDU : nextColumns d L j=u j)
    (hUR : nextColumns u L j=r j)
    (hDLow : carry d j=0) (hULow : carry u j=0)
    (hRLow : carry r j=1) (hDBack : backCarry d L j=1)
    (hNotBoth : ¬(backCarry u L j=1 ∧ backCarry r L j=1)) :
    9≤d j ∧ d j≤17 ∧
    (d j=17 →
      backCarry d L (j+1)=0 ∧ u j=14 ∧
      carry d (j+1)=1 ∧ carry u (j+1)=1 ∧
      backCarry u L j=1 ∧ backCarry r L j=0 ∧
      r j=8+backCarry u L (j+1) ∧
      carry r (j+1)=backCarry u L (j+1) ∧
      backCarry u L (j+1)+backCarry r L (j+1)≤1 ∧
      8≤r j ∧ r j≤9)  := by
  exact P196.Direct196Nongrowth.ThreeProfileNextColumnBound.three_profile_next_column_bound d u r L j hd hu hr hj hDNG hUNG hDU hUR hDLow hULow hRLow hDBack hNotBoth

#print axioms P196.Direct196Nongrowth.ThreeProfileNextColumnBound.three_profile_next_column_bound
