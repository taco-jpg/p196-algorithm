import P196.W20ScalarT240.Terminal56SixSixteenSixteenEightSixAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenEightBackwardActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenEightSix
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
private abbrev actual_edge := p196EightIncomingEdge
private abbrev actual_forward := p196EightIncomingForward
private abbrev actual_cut := p196EightIncomingCut
private abbrev take_value := p196EightIncomingTakeValue
private abbrev take_succ_getD := p196EightIncomingExtend
private abbrev getD_bound := p196EightIncomingGetDBound
private abbrev shifted_cell := p196EightIncomingShifted

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (j a b c d e f g : Fin 2) : Prop where
  prior : ∃ t m : Fin 19, ∃ B A : Fin 2,
    Terminal56SixSixteenSixteenEightBackward.ActualProfile width rows base t m B A
  q55 : (rows.getD (base+55) []).take 9=row55 j
  q56 : (rows.getD (base+56) []).take 9=row56 j a
  q57 : (rows.getD (base+57) []).take 8=row57 j a b
  q58 : (rows.getD (base+58) []).take 8=row58 j a b c
  q59 : (rows.getD (base+59) []).take 8=row59 j a b c d
  q60 : (rows.getD (base+60) []).take 8=row60 j a b c d e
  q61 : (rows.getD (base+61) []).take 7=row61 j a b c d e f
  acut : a.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 9
  bcut : b.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 9
  ccut : c.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 8
  dcut : d.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 8
  ecut : e.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 8
  fcut : f.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 8
  gcut : g.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 7
  ninth55 : (rows.getD (base+55) []).getD 8 0=9+j.val
  nine_forces_one : j.val=0 → a.val=1
  seventh61_bound : (rows.getD (base+61) []).getD 6 0≤8
  cut61_six : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6=0
  cut63_six : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6=1
  q65 : (rows.getD (base+65) []).take 5=[5,13,8,10,6]
  later65 : ∃ A B C D E : Fin 2,
    Terminal61FourteenSixZeroProfile.ActualProfile width rows base A B C D E

theorem caps_phase56_six_sixteen_sixteen_eight_six_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hEight : (rows.getD (base+55) []).getD 6 0=8) :
    ∃ j a b c d e f g : Fin 2, ActualProfile width rows base j a b c d e f g := by
  obtain ⟨t,m,B,A,backward⟩ :=
    Terminal56SixSixteenSixteenEightBackward.caps_phase56_six_sixteen_sixteen_eight_backward_profile
      width rows hc base hb h56 h16 hSixteen hEight
  obtain ⟨a0,b0,c0,d0,e0,f0,prior⟩ := backward.prior
  have incoming := prior.prior
  have hw9 : 9≤width := backward.width_nine
  have hw8 : 8≤width := by omega
  have hw7 : 7≤width := by omega
  have ports54 := edge_ports width (base+54) _ _
    (actual_edge width rows hc (base+54) (by omega))
  have ports55 := edge_ports width (base+55) _ _
    (actual_edge width rows hc (base+55) (by omega))
  have ports56 := edge_ports width (base+56) _ _
    (actual_edge width rows hc (base+56) (by omega))
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc (base+57) (by omega))
  have ports58 := edge_ports width (base+58) _ _
    (actual_edge width rows hc (base+58) (by omega))
  have ports59 := edge_ports width (base+59) _ _
    (actual_edge width rows hc (base+59) (by omega))
  have ports60 := edge_ports width (base+60) _ _
    (actual_edge width rows hc (base+60) (by omega))
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc (base+61) (by omega))
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc (base+65) (by omega))
  let x : Fin 19 := ⟨(rows.getD (base+55) []).getD 8 0,
    Nat.lt_succ_of_le (getD_bound _ 8 ports55.2.2.1)⟩
  have xval : x.val=(rows.getD (base+55) []).getD 8 0 := rfl
  have edge54 := actual_edge width rows hc (base+54) (by omega)
  have next54 : (base+54+1)%240=base+55 := by omega
  rw [next54] at edge54
  have clock54 : clock (base+54)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advance54 : advance (base+54)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have shifted := shifted_cell width (base+54) _ _ edge54 clock54 advance54
    8 (by decide) (by omega)
  have highBound : highDigitAt (rows.getD (base+54) [])
      (scalarCarry (base+54)) 7≤1 := by
    rw [highDigitAt_eq _ _ 7 (by rw [ports54.1]; omega),
      ←backward.mval,←backward.Acut]
    exact source54_high_eighth t.val m.val B.val A.val backward.selected
  have lowBound := lowDigitAt_lt_ten (rows.getD (base+54) [])
    (leftLow (base+54) (cut (base+54))) 8 (by rw [ports54.1]; omega)
  have xUpper : x.val≤10 := by
    have cell := xval.trans shifted
    omega
  obtain ⟨a,acut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 9 (by decide) hw9 9 (by decide)
  change (rows.getD (base+56) []).take 9=
    (step 55 ((rows.getD (base+55) []).take 9) a.val).take 9 at out55
  have old55 : highCarryAt (rows.getD (base+55) [])
      (scalarCarry (base+55)) 8=1 := incoming.acut.symm.trans incoming.aone
  have link55 : 1=(x.val+a.val)/10 := by
    have h := highCarryAt_eq (rows.getD (base+55) [])
      (scalarCarry (base+55)) 8 (by rw [ports55.1]; omega)
    rw [old55,←xval,←acut] at h
    exact h
  have chosen55 := ninth55_choice x.val a.val xUpper
    (Nat.le_of_lt_succ a.isLt) link55
  obtain ⟨j,xj,nineOne⟩ :
      ∃ j : Fin 2, x.val=9+j.val ∧ (j.val=0 → a.val=1) := by
    rcases chosen55 with nine | ten
    · exact ⟨0,by simpa using nine.1,fun _ => nine.2⟩
    · refine ⟨1,by simpa using ten,?_⟩
      intro bad
      have : (1 : Nat)=0 := bad
      omega
  have q55 : (rows.getD (base+55) []).take 9=row55 j := by
    rw [take_succ_getD _ 8 (by rw [ports55.1]; omega),incoming.q55,←xval,xj]
    rfl
  rw [q55] at out55
  have q56 : (rows.getD (base+56) []).take 9=row56 j a := out55
  obtain ⟨b,bcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 9 (by decide) hw9 8 (by decide)
  change (rows.getD (base+57) []).take 8=
    (step 56 ((rows.getD (base+56) []).take 9) b.val).take 8 at out56
  rw [q56] at out56
  have q57 : (rows.getD (base+57) []).take 8=row57 j a b := out56
  obtain ⟨c,ccut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 8 (by decide) hw8 8 (by decide)
  change (rows.getD (base+58) []).take 8=
    (step 57 ((rows.getD (base+57) []).take 8) c.val).take 8 at out57
  rw [q57] at out57
  have q58 : (rows.getD (base+58) []).take 8=row58 j a b c := out57
  obtain ⟨d,dcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 8 (by decide) hw8 8 (by decide)
  change (rows.getD (base+59) []).take 8=
    (step 58 ((rows.getD (base+58) []).take 8) d.val).take 8 at out58
  rw [q58] at out58
  have q59 : (rows.getD (base+59) []).take 8=row59 j a b c d := out58
  obtain ⟨e,ecut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 8 (by decide) hw8 8 (by decide)
  change (rows.getD (base+60) []).take 8=
    (step 59 ((rows.getD (base+59) []).take 8) e.val).take 8 at out59
  rw [q59] at out59
  have q60 : (rows.getD (base+60) []).take 8=row60 j a b c d e := out59
  obtain ⟨f,fcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 8 (by decide) hw8 7 (by decide)
  change (rows.getD (base+61) []).take 7=
    (step 60 ((rows.getD (base+60) []).take 8) f.val).take 7 at out60
  rw [q60] at out60
  have q61 : (rows.getD (base+61) []).take 7=row61 j a b c d e f := out60
  let g : Fin 2 := ⟨highCarryAt (rows.getD (base+61) [])
      (scalarCarry (base+61)) 7,
    Nat.lt_succ_of_le (ports61.2.2.2.2.1 7)⟩
  have gcut : g.val=highCarryAt (rows.getD (base+61) [])
      (scalarCarry (base+61)) 7 := rfl
  have old60 : highCarryAt (rows.getD (base+60) [])
      (scalarCarry (base+60)) 7=1 := incoming.fcut.symm.trans prior.fone
  have rec60 := actual_cut width rows hc (base+60) (by omega) 7 hw8 _ q60 f fcut
  have gate60 : 1=((row60 j a b c d e).getD 7 0+f.val)/10 :=
    old60.symm.trans rec60
  have bound61 := later_seventh_bound j a b c d e f nineOne gate60
  have value61 := take_value _ _ 7 6 (by decide) q61
  have actualBound61 : (rows.getD (base+61) []).getD 6 0≤8 := by
    rw [value61]
    exact bound61
  have rec61 := actual_cut width rows hc (base+61) (by omega) 6 hw7 _ q61 g gcut
  have zero61 : highCarryAt (rows.getD (base+61) [])
      (scalarCarry (base+61)) 6=0 := by
    rw [rec61]
    have gb := g.isLt
    omega
  obtain ⟨A61,B62,C63,D64,E65,later⟩ := prior.later65
  have A61zero : A61.val=0 := later.acut.trans zero61
  have chosen65 := Terminal56SixSixteenSixteenEightNine.zero_selects_six
    A61.val C63.val ((rows.getD (base+65) []).getD 4 0) later.selected A61zero
  have q65 : (rows.getD (base+65) []).take 5=[5,13,8,10,6] := by
    rw [take_succ_getD _ 4 (by rw [ports65.1]; omega),
      take_succ_getD _ 3 (by rw [ports65.1]; omega),
      later.later65.entry,later.fourth65,chosen65.2]
    rfl
  exact ⟨j,a,b,c,d,e,f,g,{
    prior := ⟨t,m,B,A,backward⟩
    q55 := q55
    q56 := q56
    q57 := q57
    q58 := q58
    q59 := q59
    q60 := q60
    q61 := q61
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    fcut := fcut
    gcut := gcut
    ninth55 := xval.symm.trans xj
    nine_forces_one := nineOne
    seventh61_bound := actualBound61
    cut61_six := zero61
    cut63_six := later.ccut.symm.trans chosen65.1
    q65 := q65
    later65 := ⟨A61,B62,C63,D64,E65,later⟩ }⟩

theorem caps_phase56_six_sixteen_sixteen_eight_six_entry
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hEight : (rows.getD (base+55) []).getD 6 0=8) :
    (rows.getD (base+65) []).take 5=[5,13,8,10,6] := by
  obtain ⟨j,a,b,c,d,e,f,g,p⟩ :=
    caps_phase56_six_sixteen_sixteen_eight_six_profile
      width rows hc base hb h56 h16 hSixteen hEight
  exact p.q65

#print axioms caps_phase56_six_sixteen_sixteen_eight_six_profile
#print axioms caps_phase56_six_sixteen_sixteen_eight_six_entry
end W20ScalarT240.Terminal56SixSixteenSixteenEightSix
