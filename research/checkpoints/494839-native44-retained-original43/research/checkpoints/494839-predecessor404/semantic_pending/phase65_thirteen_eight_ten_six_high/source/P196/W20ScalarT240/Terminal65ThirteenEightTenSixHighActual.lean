import Lean
import P196.W20ScalarT240.Terminal65ThirteenEightTenSixHighAlgebra
import P196.W20ScalarT240.Terminal65ThirteenEightTenSixPortsActual
import P196.W20ScalarT240.Terminal69OneZeroSmallActual
import P196.W20ScalarT240.Terminal69OneZeroNineClosedActual
import P196.W20ScalarT240.Terminal73FifteenSelectedClosedActual

namespace W20ScalarT240.Terminal65ThirteenEightTenSixHigh
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p19665SixPortsEdge
private abbrev phase_lt := p19665SixPortsPhase
private abbrev actual_forward := p19665SixPortsForward
private abbrev take_succ_getD := p19665SixPortsExtend
private abbrev take_value := p19665SixPortsValue
private abbrev actual_cut := p19665SixPortsCut

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev X (rows : List (List Nat)) (base s i : Nat) : Nat := (Q rows base s).getD i 0
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

private theorem profile_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal65ThirteenEightTenSixPorts.RefinedProfile width rows base)
    (zero65 : H rows base 65 5=0) : False := by
  have hw6 := Terminal65ThirteenEightTenSixPorts.caps_phase65_fifth_six_width_six
    width rows hc base hb prior.prior.q65
  have one68 : H rows base 68 5=1 := by
    rcases prior.future with low | high
    · exact low.2.1
    · have impossible := high.1
      omega
  have q68five : (Q rows base 68).take 5=[3,18,10,9,9] := by
    simpa only [zero65,prior.cut67_zero,Nat.mul_zero,Nat.zero_add,Nat.add_zero]
      using prior.prior.q68
  have q69four : (Q rows base 69).take 4=[12,10,1,0] := by
    simpa only [zero65,prior.cut67_zero,Nat.mul_zero,Nat.zero_add,Nat.add_zero]
      using prior.prior.q69
  have ports68 := edge_ports width (base+68) _ _
    (actual_edge width rows hc _ (phase_lt base 68 hb (by decide)))
  have q68 : (Q rows base 68).take 6=[3,18,10,9,9,X rows base 68 5] := by
    calc
      _ = (Q rows base 68).take 5 ++ [X rows base 68 5] :=
        take_succ_getD _ 5 (by rw [ports68.1]; omega)
      _ = [3,18,10,9,9,X rows base 68 5] :=
        congrArg (fun q : List Nat => q ++ [X rows base 68 5]) q68five
  obtain ⟨d,dcut,out68⟩ := actual_forward width rows hc base hb
    68 (by decide) 6 (by decide) hw6 5 (by decide)
  have image68 : (Q rows base 69).take 5=
      (step 68 [3,18,10,9,9,X rows base 68 5] d.val).take 5 := by
    simpa only [ActualPrefixForward.forwardPrefix,step,q68] using out68
  have rec68 := actual_cut width rows hc (base+68)
    (phase_lt base 68 hb (by decide)) 5 hw6
    [3,18,10,9,9,X rows base 68 5] q68 d dcut
  have gate68 : (X rows base 68 5+d.val)/10=1 := rec68.symm.trans one68
  have upper69 : X rows base 69 4≤9 := by
    calc
      _ = ((step 68 [3,18,10,9,9,X rows base 68 5] d.val).take 5).getD 4 0 :=
        take_value _ _ 5 4 (by decide) image68
      _ ≤ 9 := fifth69_upper _ _ gate68
  have cases69 : X rows base 69 4≤8 ∨ X rows base 69 4=9 := by omega
  rcases cases69 with small | nine
  · obtain ⟨w,a,b,c,d69,future⟩ :=
      Terminal69OneZeroSmall.caps_phase69_one_zero_small_profile
        width rows hc base hb q69four small
    exact Terminal73FifteenSelectedClosed.caps_phase73_fifteen_selected_excluded
      width rows hc base hb future.head73 future.fourth73
  · have ports69 := edge_ports width (base+69) _ _
      (actual_edge width rows hc _ (phase_lt base 69 hb (by decide)))
    have q69nine : (Q rows base 69).take 5=[12,10,1,0,9] := by
      calc
        _ = (Q rows base 69).take 4 ++ [X rows base 69 4] :=
          take_succ_getD _ 4 (by rw [ports69.1]; omega)
        _ = [12,10,1,0,9] := by
          simpa only [nine] using congrArg (fun q : List Nat => q ++ [X rows base 69 4]) q69four
    exact Terminal69OneZeroNineClosed.caps_phase69_one_zero_nine_excluded
      width rows hc base hb q69nine

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal65ThirteenEightTenSixPorts.RefinedProfile width rows base
  cut65_one : H rows base 65 5=1
  cut67_zero : H rows base 67 5=0
  q66 : (Q rows base 66).take 5=[11,6,18,0,14]
  q67 : (Q rows base 67).take 5=[11,8,15,9,5]
  q68 : (Q rows base 68).take 5=[3,18,10,9,11]
  q69 : (Q rows base 69).take 4=[12,10,1,2]
  third73 : X rows base 73 2∈[13,15,16]

theorem caps_phase65_thirteen_eight_ten_six_high_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 65).take 5=[5,13,8,10,6]) :
    ActualProfile width rows base := by
  have prior := Terminal65ThirteenEightTenSixPorts.caps_phase65_thirteen_eight_ten_six_refined_profile
    width rows hc base hb entry
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc _ (phase_lt base 65 hb (by decide)))
  have bounded : H rows base 65 5≤1 := ports65.2.2.2.2.1 5
  have high65 : H rows base 65 5=1 := by
    by_cases zero : H rows base 65 5=0
    · exact False.elim (profile_zero_excluded width rows hc base hb prior zero)
    · omega
  have future73 : X rows base 73 2∈[13,15,16] := by
    rcases prior.future with low | high
    · have impossible := low.1
      omega
    · exact high.2
  exact {
    prior := prior
    cut65_one := high65
    cut67_zero := prior.cut67_zero
    q66 := by simpa only [high65] using prior.prior.q66
    q67 := by simpa only [high65] using prior.prior.q67
    q68 := by simpa only [high65,prior.cut67_zero] using prior.prior.q68
    q69 := by simpa only [high65,prior.cut67_zero] using prior.prior.q69
    third73 := future73 }

theorem caps_phase65_thirteen_eight_ten_six_cut5_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 65).take 5=[5,13,8,10,6]) :
    H rows base 65 5=1 := by
  exact (caps_phase65_thirteen_eight_ten_six_high_profile
    width rows hc base hb entry).cut65_one

theorem caps_phase65_thirteen_eight_ten_six_future69
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 65).take 5=[5,13,8,10,6]) :
    (Q rows base 69).take 4=[12,10,1,2] := by
  exact (caps_phase65_thirteen_eight_ten_six_high_profile
    width rows hc base hb entry).q69

#print axioms caps_phase65_thirteen_eight_ten_six_high_profile
#print axioms caps_phase65_thirteen_eight_ten_six_cut5_one
#print axioms caps_phase65_thirteen_eight_ten_six_future69
end W20ScalarT240.Terminal65ThirteenEightTenSixHigh
