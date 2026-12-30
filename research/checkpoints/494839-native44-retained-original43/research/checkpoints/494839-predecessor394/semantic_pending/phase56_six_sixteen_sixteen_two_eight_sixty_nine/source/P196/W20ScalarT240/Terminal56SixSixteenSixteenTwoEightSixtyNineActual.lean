import P196.W20ScalarT240.Terminal69OneZeroZeroClosedActual
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoNinthFifteenClosedActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoEightSixtyNine
open Terminal56SixSixteenSixteenTwoEightIncoming
open Terminal56SixSixteenSixteenTwoEightTenth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem small65_nine_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p : Terminal56SixSixteenSixteenTwoEightLate.Small65Profile rows base) :
    X rows base 65 5=9 ∧ H rows base 65 6=1 ∧ H rows base 66 6=0 ∧
      H rows base 67 6=1 ∧ X rows base 66 5=9 ∧ X rows base 67 5=8 ∧
      X rows base 68 5=18 ∧ X rows base 69 4=9 := by
  have nonzero : X rows base 69 4≠0 := by
    intro zero
    have entry69 : (Q rows base 69).take 5=[12,10,1,0,0] := by
      simpa only [zero] using p.q69
    exact Terminal69OneZeroZeroClosed.caps_phase69_one_zero_zero_excluded
      width rows hc base hb entry69
  have selected := p.selected
  simp only [Terminal56SixSixteenSixteenTwoEightLate.Small65Port] at selected
  omega

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixSixteenSixteenTwoNinthFifteenClosed.OriginalProfile width rows base
  selected :
    X rows base 65 5=9 ∧ H rows base 65 6=1 ∧ H rows base 66 6=0 ∧
      H rows base 67 6=1 ∧ X rows base 66 5=9 ∧ X rows base 67 5=8 ∧
      X rows base 68 5=18 ∧ X rows base 69 4=9
  future_cuts : H rows base 61 7=0 ∧ H rows base 63 7=1
  q65 : (Q rows base 65).take 6=[5,13,8,10,8,9]
  q66 : (Q rows base 66).take 6=[11,6,18,0,18,9]
  q67 : (Q rows base 67).take 6=[11,8,15,9,9,8]
  q68 : (Q rows base 68).take 6=[3,18,10,9,9,18]
  q69 : (Q rows base 69).take 5=[12,10,1,0,9]

theorem caps_phase56_six_sixteen_sixteen_two_eight_sixty_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : X rows base 56 4=16) (hSixteen : X rows base 56 5=16)
    (hTwo : X rows base 55 6=2) (hEight : X rows base 61 5=8) :
    OriginalProfile width rows base := by
  have prior :=
    Terminal56SixSixteenSixteenTwoNinthFifteenClosed.caps_phase56_six_sixteen_sixteen_two_eight_ninth_fourteen_profile
      width rows hc base hb h56 h16 hSixteen hTwo hEight
  have chosen := small65_nine_ports width rows hc base hb prior.prior.small65
  have future : H rows base 61 7=0 ∧ H rows base 63 7=1 := by
    have old := prior.prior.future_port
    omega
  rcases chosen with ⟨x65,a65,b66,c67,x66,x67,x68,x69⟩
  have q65 : (Q rows base 65).take 6=[5,13,8,10,8,9] := by
    simpa only [x65] using prior.prior.small65.q65
  have q66 : (Q rows base 66).take 6=[11,6,18,0,18,9] := by
    simpa only [x66] using prior.prior.small65.q66
  have q67 : (Q rows base 67).take 6=[11,8,15,9,9,8] := by
    simpa only [x67] using prior.prior.small65.q67
  have q68 : (Q rows base 68).take 6=[3,18,10,9,9,18] := by
    simpa only [x68] using prior.prior.small65.q68
  have q69 : (Q rows base 69).take 5=[12,10,1,0,9] := by
    simpa only [x69] using prior.prior.small65.q69
  exact ⟨prior,⟨x65,a65,b66,c67,x66,x67,x68,x69⟩,future,q65,q66,q67,q68,q69⟩

theorem caps_phase56_six_sixteen_sixteen_two_eight_sixty_nine_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : X rows base 56 4=16) (hSixteen : X rows base 56 5=16)
    (hTwo : X rows base 55 6=2) (hEight : X rows base 61 5=8) :
    (Q rows base 65).take 6=[5,13,8,10,8,9] ∧
      H rows base 65 6=1 ∧ H rows base 66 6=0 ∧ H rows base 67 6=1 ∧
      (Q rows base 69).take 5=[12,10,1,0,9] ∧
      H rows base 61 7=0 ∧ H rows base 63 7=1 := by
  have p := caps_phase56_six_sixteen_sixteen_two_eight_sixty_nine_profile
    width rows hc base hb h56 h16 hSixteen hTwo hEight
  exact ⟨p.q65,p.selected.2.1,p.selected.2.2.1,p.selected.2.2.2.1,
    p.q69,p.future_cuts.1,p.future_cuts.2⟩

#print axioms small65_nine_ports
#print axioms caps_phase56_six_sixteen_sixteen_two_eight_sixty_nine_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_eight_sixty_nine_values
end W20ScalarT240.Terminal56SixSixteenSixteenTwoEightSixtyNine
