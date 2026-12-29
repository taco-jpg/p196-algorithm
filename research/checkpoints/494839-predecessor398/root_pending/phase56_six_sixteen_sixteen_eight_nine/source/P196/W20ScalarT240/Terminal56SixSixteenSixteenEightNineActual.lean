import P196.W20ScalarT240.Terminal56SixSixteenSixteenEightNineAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenEightBackwardActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenEightNine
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
    (u a b c d e f g : Fin 2) : Prop where
  prior : ∃ t m : Fin 19, ∃ B A : Fin 2,
    Terminal56SixSixteenSixteenEightBackward.ActualProfile width rows base t m B A
  ninth54 : (rows.getD (base+54) []).getD 8 0=18
  q55 : (rows.getD (base+55) []).take 9=row55
  q56 : (rows.getD (base+56) []).take 9=row56
  q57 : (rows.getD (base+57) []).take 8=row57 b
  q58 : (rows.getD (base+58) []).take 8=row58 b c
  q59 : (rows.getD (base+59) []).take 8=row59 b c d
  q60 : (rows.getD (base+60) []).take 8=row60 b c d e
  q61 : (rows.getD (base+61) []).take 7=row61 b c d e f
  ucut : u.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 9
  acut : a.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 9
  bcut : b.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 9
  ccut : c.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 8
  dcut : d.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 8
  ecut : e.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 8
  fcut : f.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 8
  gcut : g.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 7
  image55 : (rows.getD (base+55) []).take 9=
    (step 54 ((rows.getD (base+54) []).take 9) u.val).take 9
  aone : a.val=1
  seventh61_bound : (rows.getD (base+61) []).getD 6 0≤4
  cut61_six : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6=0
  cut63_six : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6=1
  fifth65 : (rows.getD (base+65) []).getD 4 0=6
  later65 : ∃ A B C D E : Fin 2,
    Terminal61FourteenSixZeroProfile.ActualProfile width rows base A B C D E

theorem caps_phase56_six_sixteen_sixteen_eight_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hEight : (rows.getD (base+55) []).getD 6 0=8)
    (hNine : (rows.getD (base+54) []).getD 7 0=9) :
    ∃ u a b c d e f g : Fin 2, ActualProfile width rows base u a b c d e f g := by
  obtain ⟨t,m,B,A,backward⟩ :=
    Terminal56SixSixteenSixteenEightBackward.caps_phase56_six_sixteen_sixteen_eight_backward_profile
      width rows hc base hb h56 h16 hSixteen hEight
  have mNine := backward.mval.trans hNine
  have source54 : t.val=14 ∧ B.val=1 ∧ A.val=1 := by
    have selected := backward.selected
    unfold Terminal56SixSixteenSixteenEightBackward.Source54 at selected
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at selected
    omega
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
  let n : Fin 19 := ⟨(rows.getD (base+54) []).getD 8 0,
    Nat.lt_succ_of_le (getD_bound _ 8 ports54.2.2.1)⟩
  let x : Fin 19 := ⟨(rows.getD (base+55) []).getD 8 0,
    Nat.lt_succ_of_le (getD_bound _ 8 ports55.2.2.1)⟩
  have nval : n.val=(rows.getD (base+54) []).getD 8 0 := rfl
  have xval : x.val=(rows.getD (base+55) []).getD 8 0 := rfl
  obtain ⟨u,ucut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 9 (by decide) hw9 9 (by decide)
  change (rows.getD (base+55) []).take 9=
    (step 54 ((rows.getD (base+54) []).take 9) u.val).take 9 at out54
  obtain ⟨a,acut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 9 (by decide) hw9 9 (by decide)
  change (rows.getD (base+56) []).take 9=
    (step 55 ((rows.getD (base+55) []).take 9) a.val).take 9 at out55
  have link54 : 1=(n.val+u.val)/10 := by
    have h := highCarryAt_eq (rows.getD (base+54) [])
      (scalarCarry (base+54)) 8 (by rw [ports54.1]; omega)
    rw [←backward.Acut,source54.2.2,←nval,←ucut] at h
    exact h
  have old55 : highCarryAt (rows.getD (base+55) [])
      (scalarCarry (base+55)) 8=1 := incoming.acut.symm.trans incoming.aone
  have link55 : 1=(x.val+a.val)/10 := by
    have h := highCarryAt_eq (rows.getD (base+55) [])
      (scalarCarry (base+55)) 8 (by rw [ports55.1]; omega)
    rw [old55,←xval,←acut] at h
    exact h
  have low6 := ports54.2.2.2.1 6
  have low7rec := lowCarryAt_succ (rows.getD (base+54) [])
    (leftLow (base+54) (cut (base+54))) 6 (by rw [ports54.1]; omega)
  rw [←backward.tval,source54.1] at low7rec
  have low7 : lowCarryAt (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) 7=1 := by omega
  have low8rec := lowCarryAt_succ (rows.getD (base+54) [])
    (leftLow (base+54) (cut (base+54))) 7 (by rw [ports54.1]; omega)
  rw [←backward.mval,mNine,low7] at low8rec
  have low8 : lowCarryAt (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) 8=1 := by simpa using low8rec
  have edge54 := actual_edge width rows hc (base+54) (by omega)
  have next54 : (base+54+1)%240=base+55 := by omega
  rw [next54] at edge54
  have clock54 : clock (base+54)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advance54 : advance (base+54)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have shifted := shifted_cell width (base+54) _ _ edge54 clock54 advance54
    8 (by decide) (by omega)
  have image : x.val=(n.val+1)%10 := by
    have cell := xval.trans shifted
    rw [lowDigitAt_eq _ _ 8 (by rw [ports54.1]; omega),
      highDigitAt_eq _ _ 7 (by rw [ports54.1]; omega)] at cell
    rw [←nval,low8,←backward.mval,mNine,←backward.Acut,source54.2.2] at cell
    simpa using cell
  have chosen := ninth54 n.val x.val u.val a.val
    (Nat.le_of_lt_succ n.isLt) (Nat.le_of_lt_succ u.isLt)
    (Nat.le_of_lt_succ a.isLt) link54 link55 image
  have q55 : (rows.getD (base+55) []).take 9=row55 := by
    rw [take_succ_getD _ 8 (by rw [ports55.1]; omega),incoming.q55,←xval,chosen.2.1]
    rfl
  rw [q55,chosen.2.2] at out55
  have q56 : (rows.getD (base+56) []).take 9=row56 := out55
  obtain ⟨b,bcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 9 (by decide) hw9 8 (by decide)
  change (rows.getD (base+57) []).take 8=
    (step 56 ((rows.getD (base+56) []).take 9) b.val).take 8 at out56
  rw [q56] at out56
  have q57 : (rows.getD (base+57) []).take 8=row57 b := out56
  obtain ⟨c,ccut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 8 (by decide) hw8 8 (by decide)
  change (rows.getD (base+58) []).take 8=
    (step 57 ((rows.getD (base+57) []).take 8) c.val).take 8 at out57
  rw [q57] at out57
  have q58 : (rows.getD (base+58) []).take 8=row58 b c := out57
  obtain ⟨d,dcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 8 (by decide) hw8 8 (by decide)
  change (rows.getD (base+59) []).take 8=
    (step 58 ((rows.getD (base+58) []).take 8) d.val).take 8 at out58
  rw [q58] at out58
  have q59 : (rows.getD (base+59) []).take 8=row59 b c d := out58
  obtain ⟨e,ecut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 8 (by decide) hw8 8 (by decide)
  change (rows.getD (base+60) []).take 8=
    (step 59 ((rows.getD (base+59) []).take 8) e.val).take 8 at out59
  rw [q59] at out59
  have q60 : (rows.getD (base+60) []).take 8=row60 b c d e := out59
  obtain ⟨f,fcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 8 (by decide) hw8 7 (by decide)
  change (rows.getD (base+61) []).take 7=
    (step 60 ((rows.getD (base+60) []).take 8) f.val).take 7 at out60
  rw [q60] at out60
  have q61 : (rows.getD (base+61) []).take 7=row61 b c d e f := out60
  let g : Fin 2 := ⟨highCarryAt (rows.getD (base+61) [])
      (scalarCarry (base+61)) 7,
    Nat.lt_succ_of_le (ports61.2.2.2.2.1 7)⟩
  have gcut : g.val=highCarryAt (rows.getD (base+61) [])
      (scalarCarry (base+61)) 7 := rfl
  have old60 : highCarryAt (rows.getD (base+60) [])
      (scalarCarry (base+60)) 7=1 := incoming.fcut.symm.trans prior.fone
  have rec60 := actual_cut width rows hc (base+60) (by omega) 7 hw8 _ q60 f fcut
  have gate60 : 1=((row60 b c d e).getD 7 0+f.val)/10 := old60.symm.trans rec60
  have bound61 := later_seventh b c d e f gate60
  have value61 := take_value _ _ 7 6 (by decide) q61
  have actualBound61 : (rows.getD (base+61) []).getD 6 0≤4 := by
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
  have chosen65 := zero_selects_six A61.val C63.val
    ((rows.getD (base+65) []).getD 4 0) later.selected A61zero
  exact ⟨u,a,b,c,d,e,f,g,{
    prior := ⟨t,m,B,A,backward⟩
    ninth54 := nval.symm.trans chosen.1
    q55 := q55
    q56 := q56
    q57 := q57
    q58 := q58
    q59 := q59
    q60 := q60
    q61 := q61
    ucut := ucut
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    fcut := fcut
    gcut := gcut
    image55 := out54
    aone := chosen.2.2
    seventh61_bound := actualBound61
    cut61_six := zero61
    cut63_six := later.ccut.symm.trans chosen65.1
    fifth65 := chosen65.2
    later65 := ⟨A61,B62,C63,D64,E65,later⟩ }⟩

theorem caps_phase56_six_sixteen_sixteen_eight_nine_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hEight : (rows.getD (base+55) []).getD 6 0=8)
    (hNine : (rows.getD (base+54) []).getD 7 0=9) :
    (rows.getD (base+54) []).getD 8 0=18 ∧
    (rows.getD (base+55) []).getD 8 0=9 ∧
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 9=1 ∧
    (rows.getD (base+61) []).getD 6 0≤4 ∧
    highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6=0 ∧
    highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6=1 ∧
    (rows.getD (base+65) []).getD 4 0=6 := by
  obtain ⟨u,a,b,c,d,e,f,g,p⟩ :=
    caps_phase56_six_sixteen_sixteen_eight_nine_profile
      width rows hc base hb h56 h16 hSixteen hEight hNine
  exact ⟨p.ninth54,take_value _ _ 9 8 (by decide) p.q55,
    p.acut.symm.trans p.aone,p.seventh61_bound,p.cut61_six,p.cut63_six,p.fifth65⟩

#print axioms caps_phase56_six_sixteen_sixteen_eight_nine_profile
#print axioms caps_phase56_six_sixteen_sixteen_eight_nine_values
end W20ScalarT240.Terminal56SixSixteenSixteenEightNine
