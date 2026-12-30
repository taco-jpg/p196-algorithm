import P196.W20ScalarT240.Terminal73SixteenResidualAlgebra
import P196.W20ScalarT240.Terminal73SixteenFourthPortsActual

namespace W20ScalarT240.Terminal73SixteenResidual
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
private abbrev take_value := p196SeventyThreeFourteenTakeValue
private abbrev take_succ_getD := p196SeventyThreeFourteenTakeSucc
private abbrev actual_edge := p196LateLowerEdge

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (b c d e f g a5 b5 c5 : Fin 2) : Prop where
  prior : Terminal73SixteenFourthPorts.ActualProfile
    width rows base 18 1 b c d e f g
  width5 : 5≤width
  residual : Residual b c d e f g
  xval : x.val=(Q rows base 73).getD 4 0
  a5cut : a5.val=highCarryAt (Q rows base 73) (scalarCarry (base+73)) 5
  b5cut : b5.val=highCarryAt (Q rows base 74) (scalarCarry (base+74)) 5
  c5cut : c5.val=highCarryAt (Q rows base 75) (scalarCarry (base+75)) 5
  q73five : (Q rows base 73).take 5=[11,12,16,18,x.val]
  q74five : (Q rows base 74).take 5=row74five x a5
  q75five : (Q rows base 75).take 5=row75five x a5 b5
  fifth_selected : FifthSelected x a5 b5 c5
  q75 : (Q rows base 75).take 4=[10,10,11,14]
  q76 : (Q rows base 76).take 4=[1,2,4,9]
  q77 : (Q rows base 77).take 3=[3,6,13+d.val]
  q78 : (Q rows base 78).take 3=[7,13,6+2*d.val]
  q79 : (Q rows base 79).take 3=[8,11,10+2*d.val]
  qnext : (rows.getD ((base+80)%240) []).take 3=[17,3,1+5*d.val]
  cut75 : highCarryAt (Q rows base 75) (scalarCarry (base+75)) 4=0
  cut77 : highCarryAt (Q rows base 77) (scalarCarry (base+77)) 3=0
  cut79 : highCarryAt (Q rows base 79) (scalarCarry (base+79)) 3=d.val

theorem caps_phase73_sixteen_residual_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,16]) :
    ∃ x : Fin 19, ∃ b c d e f g a5 b5 c5 : Fin 2,
      ActualProfile width rows base x b c d e f g a5 b5 c5 := by
  obtain ⟨w,a,b,c,d,e,f,g,p⟩ :=
    Terminal73SixteenFourthPorts.caps_phase73_sixteen_fourth_profile
      width rows hc base hb entry
  have ew : w=(18 : Fin 19) := Fin.ext p.selected.1
  have ea : a=(1 : Fin 2) := Fin.ext p.selected.2
  subst w a
  have gate : Terminal73SixteenFourthPorts.Gate 18 1 b c d e f g :=
    ⟨p.gate75,p.head78,p.next_pair,p.next_third⟩
  have residual := residual_certificate b c d e f g gate
  obtain ⟨c0,e0,gd,r74,r75,r76,r77,r78,r79,rnext⟩ := residual
  have hw5 : 5≤width := caps_width_five width rows hc
  have ports73 := edge_ports width (base+73) _ _
    (actual_edge width rows hc (base+73) (by omega))
  let x0 := (Q rows base 73).getD 4 0
  have raw73 : (Q rows base 73).take 5=[11,12,16,18,x0] := by
    calc
      _ = (Q rows base 73).take 4 ++ [x0] :=
        take_succ_getD _ 4 (by rw [ports73.1]; omega)
      _ = [11,12,16,18,x0] := by rw [p.q73]; rfl
  have xb : x0≤18 := ports73.2.2.1 x0
    (List.mem_of_mem_take (by rw [raw73]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have q73five : (Q rows base 73).take 5=[11,12,16,18,x.val] := raw73
  obtain ⟨a5,a5cut,out73⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 73 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have q74five : (Q rows base 74).take 5=row74five x a5 := by
    simpa only [q73five,row74five] using out73
  obtain ⟨b5,b5cut,out74⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 74 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have q75five : (Q rows base 75).take 5=row75five x a5 b5 := by
    simpa only [q74five,row75five] using out74
  obtain ⟨c5,c5cut,_out75⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 75 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have value73 : (Q rows base 73).getD 4 0=x.val := rfl
  have rec73 := highCarryAt_eq (Q rows base 73) (scalarCarry (base+73)) 4
    (by rw [ports73.1]; omega)
  change highCarryAt (Q rows base 73) (scalarCarry (base+73)) 4=
    ((Q rows base 73).getD 4 0+
      highCarryAt (Q rows base 73) (scalarCarry (base+73)) 5)/10 at rec73
  rw [value73,←a5cut] at rec73
  have gate73 : (x.val+a5.val)/10=1 := rec73.symm.trans p.acut.symm
  have ports75 := edge_ports width (base+75) _ _
    (actual_edge width rows hc (base+75) (by omega))
  have rec75 := highCarryAt_eq (Q rows base 75) (scalarCarry (base+75)) 4
    (by rw [ports75.1]; omega)
  change highCarryAt (Q rows base 75) (scalarCarry (base+75)) 4=
    ((Q rows base 75).getD 4 0+
      highCarryAt (Q rows base 75) (scalarCarry (base+75)) 5)/10 at rec75
  rw [take_value _ (row75five x a5 b5) 5 4 (by decide) q75five,←c5cut] at rec75
  have cut75 : highCarryAt (Q rows base 75) (scalarCarry (base+75)) 4=0 :=
    p.ccut.symm.trans c0
  have gate75 : ((row75five x a5 b5).getD 4 0+c5.val)/10=0 :=
    rec75.symm.trans cut75
  have fifthSelected := fifth_certificate x a5 b5 c5 ⟨gate73,gate75⟩
  exact ⟨x,b,c,d,e,f,g,a5,b5,c5,{
    prior := p
    width5 := hw5
    residual := ⟨c0,e0,gd,r74,r75,r76,r77,r78,r79,rnext⟩
    xval := rfl
    a5cut := a5cut
    b5cut := b5cut
    c5cut := c5cut
    q73five := q73five
    q74five := q74five
    q75five := q75five
    fifth_selected := fifthSelected
    q75 := p.q75.trans r75
    q76 := p.q76.trans r76
    q77 := p.q77.trans r77
    q78 := p.q78.trans r78
    q79 := p.q79.trans r79
    qnext := p.qnext.trans rnext
    cut75 := cut75
    cut77 := p.ecut.symm.trans e0
    cut79 := p.gcut.symm.trans gd }⟩

theorem caps_phase73_sixteen_fifth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,16]) :
    (Q rows base 73).getD 4 0=9 ∨ (Q rows base 73).getD 4 0=14 := by
  obtain ⟨x,b,c,d,e,f,g,a5,b5,c5,p⟩ :=
    caps_phase73_sixteen_residual_profile width rows hc base hb entry
  have values := fifth_values x a5 b5 c5 p.fifth_selected
  simpa only [p.xval] using values

theorem caps_phase73_sixteen_next_one_or_six
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,16]) :
    ∃ d : Fin 2,
      highCarryAt (Q rows base 76) (scalarCarry (base+76)) 4=d.val ∧
      highCarryAt (Q rows base 79) (scalarCarry (base+79)) 3=d.val ∧
      (rows.getD ((base+80)%240) []).take 3=[17,3,1+5*d.val] := by
  obtain ⟨x,b,c,d,e,f,g,a5,b5,c5,p⟩ :=
    caps_phase73_sixteen_residual_profile width rows hc base hb entry
  exact ⟨d,p.prior.dcut.symm,p.cut79,p.qnext⟩

#print axioms caps_phase73_sixteen_residual_profile
#print axioms caps_phase73_sixteen_fifth_values
#print axioms caps_phase73_sixteen_next_one_or_six
end W20ScalarT240.Terminal73SixteenResidual
