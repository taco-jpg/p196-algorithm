import P196.W20ScalarT240.Terminal31EightTenElevenThirteenCut
import P196.W20ScalarT240.Terminal36EightTwelveFourteenTenEarlier
import P196.W20ScalarT240.Terminal32OneFourSevenFifthBound

/-! Original A36 profile exclusion through its SAME physical predecessor history.
The A36 producer fixes actual33[10,5,11,11,10]; the exact earlier-prefix
theorem then fixes actual31[8,10,11,13,6], contradicting the original31 cut.
Every original caps and independent-offset premise is retained.
No additional width hypothesis, realization or P196 decision is asserted.
SOURCE ONLY: the decisive dependency, compilation, canonical replay and
endpoint axiom audit are pending. -/
namespace W20ScalarT240.Terminal36AImpossible
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Original caps exclude actual36 prefix[13,8,12,14,10].
All three contracts refer to the same width, rows and offset. -/
theorem caps_phase36_prefix_ne_eight_twelve_fourteen_ten
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+36) []).take 5≠[13,8,12,14,10] := by
  intro h36
  have earlier :=
    Terminal36EightTwelveFourteenTenEarlier.caps_phase36_eight_twelve_fourteen_ten_earlier_history
      width rows hc b hb h36
  have h33four : (rows.getD (b+33) []).take 4=[10,5,11,11] := by
    simpa only [List.take_take] using congrArg (List.take 4) earlier.2.2.2.1
  have predecessors :=
    Terminal32OneFourSevenFifthBound.caps_phase33_five_eleven_eleven_predecessors_five
      width rows hc b hb h33four
  have h31four : (rows.getD (b+31) []).take 4=[8,10,11,13] := by
    simpa only [List.take_take] using congrArg (List.take 4) predecessors.2.1
  exact Terminal31EightTenElevenThirteenCut.caps_phase31_prefix_ne_eight_ten_eleven_thirteen
    width rows hc b hb h31four

#print axioms caps_phase36_prefix_ne_eight_twelve_fourteen_ten
end W20ScalarT240.Terminal36AImpossible
