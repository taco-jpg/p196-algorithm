import Lean
import P196.W20ScalarT240.Terminal69OneZeroZeroClosedAlgebra
import P196.W20ScalarT240.Terminal69ThirdActual
import P196.W20ScalarT240.Terminal76EighteenLowTailClosedActual
import P196.W20ScalarT240.WidthFive

elab "p196SixtyNineZeroForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal69ThirdActual
    `W20ScalarT240.Terminal69Third.actual_forward)

elab "p196SixtyNineZeroTakeValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal69ThirdActual
    `W20ScalarT240.Terminal69Third.take_value)

namespace W20ScalarT240.Terminal69OneZeroZeroClosed
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_forward := p196SixtyNineZeroForward
private abbrev take_value := p196SixtyNineZeroTakeValue

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (a b c d : Fin 2) : Prop where
  width_five : 5≤width
  q69 : (rows.getD (base+69) []).take 5=[12,10,1,0,0]
  acut : a.val=highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 5
  bcut : b.val=highCarryAt (rows.getD (base+70) []) (scalarCarry (base+70)) 5
  ccut : c.val=highCarryAt (rows.getD (base+71) []) (scalarCarry (base+71)) 5
  dcut : d.val=highCarryAt (rows.getD (base+72) []) (scalarCarry (base+72)) 5
  image69 : (rows.getD (base+70) []).take 5=
    (step 69 ((rows.getD (base+69) []).take 5) a.val).take 5
  image70 : (rows.getD (base+71) []).take 5=
    (step 70 ((rows.getD (base+70) []).take 5) b.val).take 5
  image71 : (rows.getD (base+72) []).take 5=
    (step 71 ((rows.getD (base+71) []).take 5) c.val).take 5
  image72 : (rows.getD (base+73) []).take 4=
    (step 72 ((rows.getD (base+72) []).take 5) d.val).take 4
  q70 : (rows.getD (base+70) []).take 5=[5,1,3,0,a.val]
  q71 : (rows.getD (base+71) []).take 5=[13,6,4,3,a.val]
  q72 : (rows.getD (base+72) []).take 5=[7,13,8,6,2*a.val+c.val]
  q73 : (rows.getD (base+73) []).take 4=[11,12,14,6+2*a.val+c.val]

theorem caps_phase69_one_zero_zero_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+69) []).take 5=[12,10,1,0,0]) :
    ∃ a b c d : Fin 2, ActualProfile width rows base a b c d := by
  have hw : 5≤width := caps_width_five width rows hc
  obtain ⟨a,acut,out69⟩ := actual_forward width rows hc base hb
    69 (by decide) 5 (by decide) hw 5 (by decide)
  obtain ⟨b,bcut,out70⟩ := actual_forward width rows hc base hb
    70 (by decide) 5 (by decide) hw 5 (by decide)
  obtain ⟨c,ccut,out71⟩ := actual_forward width rows hc base hb
    71 (by decide) 5 (by decide) hw 5 (by decide)
  obtain ⟨d,dcut,out72⟩ := actual_forward width rows hc base hb
    72 (by decide) 5 (by decide) hw 4 (by decide)
  change (rows.getD (base+70) []).take 5=
    (step 69 ((rows.getD (base+69) []).take 5) a.val).take 5 at out69
  change (rows.getD (base+71) []).take 5=
    (step 70 ((rows.getD (base+70) []).take 5) b.val).take 5 at out70
  change (rows.getD (base+72) []).take 5=
    (step 71 ((rows.getD (base+71) []).take 5) c.val).take 5 at out71
  change (rows.getD (base+73) []).take 4=
    (step 72 ((rows.getD (base+72) []).take 5) d.val).take 4 at out72
  have images := four_rows a b c d
  have q70 : (rows.getD (base+70) []).take 5=[5,1,3,0,a.val] := by
    have h := out69
    rw [entry] at h
    exact h.trans images.1
  have q71 : (rows.getD (base+71) []).take 5=[13,6,4,3,a.val] := by
    have h := out70
    rw [q70] at h
    exact h.trans images.2.1
  have q72 : (rows.getD (base+72) []).take 5=[7,13,8,6,2*a.val+c.val] := by
    have h := out71
    rw [q71] at h
    exact h.trans images.2.2.1
  have q73 : (rows.getD (base+73) []).take 4=[11,12,14,6+2*a.val+c.val] := by
    have h := out72
    rw [q72] at h
    exact h.trans images.2.2.2
  exact ⟨a,b,c,d,hw,entry,acut,bcut,ccut,dcut,
    out69,out70,out71,out72,q70,q71,q72,q73⟩

theorem caps_phase69_one_zero_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+69) []).take 5=[12,10,1,0,0]) : False := by
  obtain ⟨a,b,c,d,p⟩ := caps_phase69_one_zero_zero_profile width rows hc base hb entry
  have q73three : (rows.getD (base+73) []).take 3=[11,12,14] := by
    have cropped := congrArg (List.take 3) p.q73
    simpa only [List.take_take] using cropped
  have value := take_value _ _ 4 3 (by decide) p.q73
  change (rows.getD (base+73) []).getD 3 0=6+2*a.val+c.val at value
  have bounds := interval a c
  exact Terminal76EighteenLowTailClosed.caps_phase73_fourteen_fourth_excluded
    width rows hc base hb q73three
    (by rw [value]; exact bounds.1) (by rw [value]; exact bounds.2)

#print axioms caps_phase69_one_zero_zero_profile
#print axioms caps_phase69_one_zero_zero_excluded
end W20ScalarT240.Terminal69OneZeroZeroClosed
