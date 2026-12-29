import P196.Actual196FiveFamilyFinalFZeroQContinuationActual
import P196.Actual196FiveFamilyFinalFZeroLastBlock

/-!
Attach the new Q continuation to the SAME named terminal witness already
retained by FinalFZeroLastBlock. The entire supplied record is returned.
Its existing width bound supplies the continuation's premise; no extra guard
or independent choice of an earlier Q witness is introduced.
-/
namespace Actual196FiveFamilyFinalFZeroQContinuation

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FiveFamilyFinalFZeroHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem final_f_zero_last_block_growing_continuation
    (t H C D J : Nat) (digits e9 : Nat → Nat)
    (h : FinalFZeroLastBlock t H C D J digits e9) :
    FinalFZeroLastBlock t H C D J digits e9 ∧
      ∃ c d E, FinalFZeroQGrowingHistory (t-3) J c d E e9 := by
  have hcopy := h
  rcases hcopy with ⟨_hcanon,_hp,_e7,_e8,_B,_F,E,_a,_b,c,d,
    _hJH,hJ,_hcase7,hE,_ha,_hb,hc,hd,_ha0,_hb1,
    _step7,_step8,_step9,he9,_hp7,_hp8,_hp9,hpFixed,_no7,_no8,_tail9⟩
  have hnext := actual_final_f_zero_q_growing_history
    (t-3) J c d E e9 hJ hc hd hE he9 hpFixed
  exact ⟨h,c,d,E,hnext⟩

end Actual196FiveFamilyFinalFZeroQContinuation

#print axioms Actual196FiveFamilyFinalFZeroQContinuation.final_f_zero_last_block_growing_continuation
