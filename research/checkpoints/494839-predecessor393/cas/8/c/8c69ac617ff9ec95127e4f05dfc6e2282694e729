import Lean
import P196.W20ScalarT240.Terminal52OneElevenHighExcluded

namespace W20ScalarT240.Terminal52ZeroTenHighExcluded
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196ZeroTenHelper0" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal52OneElevenHighExcluded
    `W20ScalarT240.Terminal52OneElevenHighExcluded.actual_edge)
private abbrev actual_edge := p196ZeroTenHelper0

elab "p196ZeroTenHelper1" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal52OneElevenHighExcluded
    `W20ScalarT240.Terminal52OneElevenHighExcluded.phase_lt)
private abbrev phase_lt := p196ZeroTenHelper1

elab "p196ZeroTenHelper2" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal52OneElevenHighExcluded
    `W20ScalarT240.Terminal52OneElevenHighExcluded.phases)
private abbrev phases := p196ZeroTenHelper2

elab "p196ZeroTenHelper3" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal52OneElevenHighExcluded
    `W20ScalarT240.Terminal52OneElevenHighExcluded.getD_bound)
private abbrev getD_bound := p196ZeroTenHelper3

elab "p196ZeroTenHelper4" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal52OneElevenHighExcluded
    `W20ScalarT240.Terminal52OneElevenHighExcluded.moving_cell)
private abbrev moving_cell := p196ZeroTenHelper4

elab "p196ZeroTenHelper5" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal52OneElevenHighExcluded
    `W20ScalarT240.Terminal52OneElevenHighExcluded.bit_zero)
private abbrev bit_zero := p196ZeroTenHelper5

theorem zero_ten_preimage (r d : Nat) (hr : r≤18) (hd : d≤1)
    (image : r%10+(0+(r+d)/10)%10=10) : r=9 ∧ d=1 := by
  have hq : (r+d)/10≤1 := by omega
  have small : (0+(r+d)/10)%10=(r+d)/10 := by omega
  have lifted : (1+(r+d)/10)%10=1+(r+d)/10 := by omega
  have shifted : r%10+(1+(r+d)/10)%10=11 := by
    rw [small] at image
    rw [lifted]
    omega
  exact Terminal52OneElevenHighExcluded.one_eleven_preimage r d hr hd shifted

private theorem zero_low_zero (c : Nat) (hc : c≤1) : (0+c)/10=0 := by omega

theorem caps_phase52_zero_phase53_ten_high_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (value52 : (rows.getD (base+52) []).getD 6 0=0)
    (value53 : (rows.getD (base+53) []).getD 6 0=10)
    (cut53 : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 7=1) :
    False := by
  obtain ⟨pred,next51,next52,clock51,advance51,clock52,advance52⟩ := phases base hb
  have edge51 : edgeB width (base+51) (rows.getD (base+51) [])
      (rows.getD (base+52) [])=true := by
    simpa only [next51] using
      actual_edge width rows hc (base+51) (phase_lt base 51 hb (by decide))
  have edge52 : edgeB width (base+52) (rows.getD (base+52) [])
      (rows.getD (base+53) [])=true := by
    simpa only [next52] using
      actual_edge width rows hc (base+52) (phase_lt base 52 hb (by decide))
  have edgeA : edgeB width (base+52-1) (rows.getD (base+51) [])
      (rows.getD (base+52) [])=true := by simpa only [pred] using edge51
  have clockA : clock (base+52-1)=0 := by simpa only [pred] using clock51
  have advanceA : advance (base+52-1)≠1 := by simpa only [pred] using advance51
  have ports52 := edge_ports width (base+52) _ _ edge52
  have index6 : 6<(rows.getD (base+52) []).length := by
    rw [ports52.1]
    exact Nat.lt_of_lt_of_le (by decide : 6<8) hw8
  have index7 : 7<(rows.getD (base+52) []).length := by
    rw [ports52.1]
    exact Nat.lt_of_lt_of_le (by decide : 7<8) hw8
  have low7 : lowCarryAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 7=0 := by
    calc
      _=((rows.getD (base+52) []).getD 6 0+
          lowCarryAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 6)/10 :=
        lowCarryAt_succ _ _ 6 index6
      _=(0+lowCarryAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 6)/10 := by
        rw [value52]
      _=0 := zero_low_zero _ (ports52.2.2.2.1 6)
  have image := moving_cell width (base+52) _ _ edge52 clock52 advance52 6
    (Nat.lt_of_lt_of_le (by decide : 6+1<8) hw8)
  have scalarImage := image.symm.trans value53
  rw [lowDigitAt_eq _ _ 7 index7,highDigitAt_eq _ _ 6 index6,
    low7,value52,highCarryAt_eq _ _ 7 index7] at scalarImage
  simp only [Nat.add_zero] at scalarImage
  have selected := zero_ten_preimage
    ((rows.getD (base+52) []).getD 7 0)
    (highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 8)
    (getD_bound _ ports52.2.2.1 7) (ports52.2.2.2.2.1 8) scalarImage
  have low8 : lowCarryAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 8=0 := by
    simpa only [selected.1,low7] using
      lowCarryAt_succ (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 7 index7
  have previous : highDigitAt (rows.getD (base+52) []) (scalarCarry (base+52)) 7=0 := by
    simpa only [selected.1,selected.2] using
      highDigitAt_eq (rows.getD (base+52) []) (scalarCarry (base+52)) 7 index7
  have target : highCarryAt (rows.getD (base+53) []) (scalarCarry ((base+52+1)%240)) 7=1 := by
    simpa only [next52] using cut53
  exact MovingColumnTrap.moving_no_trap width (base+52)
    (rows.getD (base+51) []) (rows.getD (base+52) []) (rows.getD (base+53) [])
    edgeA edge52 clockA advanceA clock52 advance52 8 (by decide) hw8
    low8 selected.2 target previous

theorem caps_phase52_zero_phase53_ten_cut53_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (value52 : (rows.getD (base+52) []).getD 6 0=0)
    (value53 : (rows.getD (base+53) []).getD 6 0=10) :
    highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 7=0 := by
  have ports53 := edge_ports width (base+53) _ _
    (actual_edge width rows hc (base+53) (phase_lt base 53 hb (by decide)))
  exact bit_zero _ (ports53.2.2.2.2.1 7)
    (fun cut53 => caps_phase52_zero_phase53_ten_high_excluded
      width rows hc base hb hw8 value52 value53 cut53)

#print axioms zero_ten_preimage
#print axioms caps_phase52_zero_phase53_ten_high_excluded
#print axioms caps_phase52_zero_phase53_ten_cut53_zero
end W20ScalarT240.Terminal52ZeroTenHighExcluded
