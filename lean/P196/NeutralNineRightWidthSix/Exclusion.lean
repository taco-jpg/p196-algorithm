import P196.NeutralNineRightWidthSix.Coverage
import P196.NeutralNineRightWidthSix.Certificate
import P196.NeutralNineRightWidthFive.Exclusion

namespace NeutralNineRightWidthSix
open NeutralNineCap NeutralNineRightFiniteSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem no_right_width_six (C : Nat → Nat) (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (hw : (Q 0).length=6)
    (hR : ReturningNeutralRightCap C Q) : False := by
  have hm := actual_root_mem C Q hW hw hR
  have hc := actual_closedCheck C Q hW 6 hw (by decide) hR
  have hb : (!(closedCheck 6 (Q 0)))=true :=
    (List.all_eq_true.mp roots_rejected) (Q 0) hm
  rw [hc] at hb
  cases hb

theorem returning_neutral_width_at_least_seven (C : Nat → Nat)
    (Q : Nat → List Nat) (hW : ConstantCapWidth Q)
    (hpos : 0<(Q 0).length) (hR : ReturningNeutralRightCap C Q) :
    7≤(Q 0).length := by
  have hsix := NeutralNineRightWidthFive.returning_neutral_width_at_least_six
    C Q hW hpos hR
  have hnot : (Q 0).length≠6 := by
    intro hw
    exact no_right_width_six C Q hW hw hR
  omega

#print axioms no_right_width_six
#print axioms returning_neutral_width_at_least_seven
end NeutralNineRightWidthSix
