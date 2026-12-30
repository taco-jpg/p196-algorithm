import P196.W20ScalarT240.Terminal69OneZeroNineClosedActual
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightSixtyNineActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoEightClosed
open Terminal56SixSixteenSixteenTwoEightIncoming
open Terminal56SixSixteenSixteenTwoEightTenth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def Residual (r a c z : Nat) : Prop :=
  (r,a,c,z)∈[(1,0,0,6),(1,0,1,7),(7,1,1,6)]

theorem joint_without_eight (r a c z : Nat)
    (prior : Terminal56SixSixteenSixteenTwoJoint.Joint r a c z)
    (notEight : r≠8) : Residual r a c z := by
  simp only [Terminal56SixSixteenSixteenTwoJoint.Joint,
    List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at prior
  simp only [Residual,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  omega

theorem residual_values (r a c z : Nat) (selected : Residual r a c z) :
    (r=1 ∨ r=7) ∧ (z=6 ∨ z=7) := by
  simp only [Residual,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at selected
  omega

theorem caps_profile_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p : Terminal56SixSixteenSixteenTwoEightSixtyNine.OriginalProfile width rows base) :
    False :=
  Terminal69OneZeroNineClosed.caps_phase69_one_zero_nine_excluded
    width rows hc base hb p.q69

theorem caps_phase56_six_sixteen_sixteen_two_eight_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : X rows base 56 4=16) (hSixteen : X rows base 56 5=16)
    (hTwo : X rows base 55 6=2) (hEight : X rows base 61 5=8) : False := by
  have prior :=
    Terminal56SixSixteenSixteenTwoEightSixtyNine.caps_phase56_six_sixteen_sixteen_two_eight_sixty_nine_profile
      width rows hc base hb h56 h16 hSixteen hTwo hEight
  exact caps_profile_excluded width rows hc base hb prior

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixSixteenSixteenTwoJoint.OriginalProfile width rows base
  notEight : X rows base 61 5≠8
  selected : Residual (X rows base 61 5) (H rows base 61 6)
    (H rows base 63 6) (X rows base 65 4)

theorem caps_phase56_six_sixteen_sixteen_two_remaining_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : X rows base 56 4=16) (hSixteen : X rows base 56 5=16)
    (hTwo : X rows base 55 6=2) :
    OriginalProfile width rows base := by
  have prior :=
    Terminal56SixSixteenSixteenTwoJoint.caps_phase56_six_sixteen_sixteen_two_joint_profile
      width rows hc base hb h56 h16 hSixteen hTwo
  have notEight : X rows base 61 5≠8 := by
    intro hEight
    exact caps_phase56_six_sixteen_sixteen_two_eight_excluded
      width rows hc base hb h56 h16 hSixteen hTwo hEight
  have selected := joint_without_eight (X rows base 61 5)
    (H rows base 61 6) (H rows base 63 6) (X rows base 65 4) prior.joint notEight
  exact ⟨prior,notEight,selected⟩

theorem caps_phase56_six_sixteen_sixteen_two_remaining_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : X rows base 56 4=16) (hSixteen : X rows base 56 5=16)
    (hTwo : X rows base 55 6=2) :
    Residual (X rows base 61 5) (H rows base 61 6)
      (H rows base 63 6) (X rows base 65 4) ∧
      (X rows base 61 5=1 ∨ X rows base 61 5=7) ∧
      (X rows base 65 4=6 ∨ X rows base 65 4=7) := by
  have p := caps_phase56_six_sixteen_sixteen_two_remaining_profile
    width rows hc base hb h56 h16 hSixteen hTwo
  exact ⟨p.selected,residual_values _ _ _ _ p.selected⟩

#print axioms joint_without_eight
#print axioms residual_values
#print axioms caps_profile_excluded
#print axioms caps_phase56_six_sixteen_sixteen_two_eight_excluded
#print axioms caps_phase56_six_sixteen_sixteen_two_remaining_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_remaining_values
end W20ScalarT240.Terminal56SixSixteenSixteenTwoEightClosed
