import P196.UniformCapLeftTailDynamics.RootEightClosingSixEighteenPrefixEdges

/-! Finite word controls for the proposed closing-head carry obstruction.
These are explicit local words, not ReturningLeftCap or First228 witnesses.
Each of the three possible root heads allows either opening reverse-tail
exit under the isolated closing-prefix equations. Later actual edges
remain necessary before deriving a cap exclusion. -/
namespace UniformCapLeftTailDynamics.ClosingOpeningHeadControls
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingSixEighteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

def Control (S P A : List Nat) (head port : Nat) : Prop :=
  bounded S ∧ exitCarry S 0=1 ∧ exitCarry S.reverse 1=0 ∧
  P=aligned S 0 1 ∧ P.headD 0=head ∧
  A=openingPrefix P ∧ bounded A ∧ exitCarry A.tail.reverse 1=port

theorem head_eight_both_reverse_ports :
    Control [4,0,10] [8,1,1] [12,9,2,10] 8 0 ∧
    Control [4,0,14] [8,1,9] [12,9,11,8] 8 1 := by
  simp [Control,bounded,openingPrefix,
    N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry]

theorem head_seventeen_both_reverse_ports :
    Control [8,14] [17,9] [12,8,9] 17 0 ∧
    Control [8,10] [17,1] [12,9,10] 17 1 := by
  simp [Control,bounded,openingPrefix,
    N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry]

theorem head_eighteen_both_reverse_ports :
    Control [9,4,10] [18,9,1] [13,8,11,10] 18 0 ∧
    Control [9,0,10] [18,1,1] [13,10,2,10] 18 1 := by
  simp [Control,bounded,openingPrefix,
    N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry]

#print axioms head_eight_both_reverse_ports
#print axioms head_seventeen_both_reverse_ports
#print axioms head_eighteen_both_reverse_ports
end UniformCapLeftTailDynamics.ClosingOpeningHeadControls
