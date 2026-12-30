import P196.W20ScalarT240.Terminal2FifteenFifthAlgebra
import P196.W20ScalarT240.Terminal2FifteenPortsActual
import P196.W20ScalarT240.Terminal73ThirteenIncomingClosedActual
import P196.W20ScalarT240.WidthFive

namespace W20ScalarT240.Terminal2FifteenFifth
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
open Terminal2FifteenPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private abbrev take_value := p196SeventyThreeFourteenTakeValue
private abbrev take_succ_getD := p196LateLowerTakeSucc
private abbrev actual_edge := p196LateLowerEdge

/-- Every cut is obtained from the SAME actual source row. The full
sixteen-witness incoming/future profile is retained as the argument. -/
theorem profile_bad_fourth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p : Nat) (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2)
    (prior : ReturnProfile width rows base p b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10)
    (bad : p=3 ∨ p=12 ∨ p=17) : False := by
  have shape := bad_port_shape p B.val C.val D.val bad prior.port
  have hw5 := caps_width_five width rows hc
  have hw4 : 4≤width := by omega
  have ports2 := edge_ports width (base+2) _ _
    (actual_edge width rows hc (base+2) (by omega))
  have len2 : (Q rows base 2).length=width := ports2.1
  let z := (Q rows base 2).getD 4 0
  have raw2 : (Q rows base 2).take 5=[3,9,15,p,z] := by
    calc
      _ = (Q rows base 2).take 4++[z] :=
        take_succ_getD _ 4 (by rw [len2]; omega)
      _ = [3,9,15,p,z] := by rw [prior.incoming.source_four]; rfl
  have zb : z≤18 := ports2.2.2.1 z
    (List.mem_of_mem_take (by rw [raw2]; simp))
  obtain ⟨A2,A2cut,out2⟩ := caps_forward_prefix width rows hc base hb
    2 (by decide) 5 (by decide) hw5 5 (by decide)
  change A2.val=highCarryAt (Q rows base 2) (scalarCarry (base+2)) 5 at A2cut
  change (Q rows base 3).take 5=(step 2 ((Q rows base 2).take 5) A2.val).take 5 at out2
  have A2b : A2.val≤1 := Nat.le_of_lt_succ A2.isLt
  have rec2 := highCarryAt_eq (Q rows base 2) (scalarCarry (base+2)) 4
    (by rw [len2]; omega)
  change highCarryAt (Q rows base 2) (scalarCarry (base+2)) 4=
    ((Q rows base 2).getD 4 0+highCarryAt (Q rows base 2) (scalarCarry (base+2)) 5)/10 at rec2
  rw [←prior.incoming.Bcut,←A2cut] at rec2
  have link2 : B.val=(z+A2.val)/10 := rec2
  let v := v3 p B.val
  let x := x3 p z A2.val
  have q3 : (Q rows base 3).take 5=[9,13,5,v,x] := by
    simpa only [raw2,image2_five p z A2.val prior.incoming.p_bound zb A2b,←link2]
      using out2
  have xb : x≤17 := source_last_bound p z A2.val bad zb A2b
  have vb : v≤15 := prior.incoming.phase3_fourth_bound
  obtain ⟨A3,A3cut,out3⟩ := caps_forward_prefix width rows hc base hb
    3 (by decide) 5 (by decide) hw5 5 (by decide)
  change A3.val=highCarryAt (Q rows base 3) (scalarCarry (base+3)) 5 at A3cut
  change (Q rows base 4).take 5=(step 3 ((Q rows base 3).take 5) A3.val).take 5 at out3
  have A3b : A3.val≤1 := Nat.le_of_lt_succ A3.isLt
  have len3 : (Q rows base 3).length=width :=
    (caps_head_data width rows hc (base+3) (by omega)).source_length
  have rec3 := highCarryAt_eq (Q rows base 3) (scalarCarry (base+3)) 4
    (by rw [len3]; omega)
  change highCarryAt (Q rows base 3) (scalarCarry (base+3)) 4=
    ((Q rows base 3).getD 4 0+highCarryAt (Q rows base 3) (scalarCarry (base+3)) 5)/10 at rec3
  rw [←prior.incoming.Ccut,shape.1,take_value _ _ 5 4 (by decide) q3,←A3cut] at rec3
  have gate3four : (x+A3.val)/10=1 := rec3.symm
  have gate3three : (v+1)/10=1 := by
    simpa only [shape.1] using prior.incoming.phase3_gate
  have w9 : w4 v 1=9 := by
    simpa only [shape.1] using shape.2.2.1
  let y := y4 v x A3.val
  have q4 : (Q rows base 4).take 5=[0,7,12,9,y] := by
    simpa only [q3,image3_five v x A3.val gate3four gate3three,w9] using out3
  have yb : y≤16 := middle_last_bound v x A3.val vb xb A3b gate3four
  obtain ⟨A4,A4cut,out4⟩ := caps_forward_prefix width rows hc base hb
    4 (by decide) 5 (by decide) hw5 4 (by decide)
  change A4.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 5 at A4cut
  change (Q rows base 5).take 4=(step 4 ((Q rows base 4).take 5) A4.val).take 4 at out4
  have A4b : A4.val≤1 := Nat.le_of_lt_succ A4.isLt
  have len4 : (Q rows base 4).length=width :=
    (caps_head_data width rows hc (base+4) (by omega)).source_length
  have rec4 := highCarryAt_eq (Q rows base 4) (scalarCarry (base+4)) 4
    (by rw [len4]; omega)
  change highCarryAt (Q rows base 4) (scalarCarry (base+4)) 4=
    ((Q rows base 4).getD 4 0+highCarryAt (Q rows base 4) (scalarCarry (base+4)) 5)/10 at rec4
  rw [←prior.incoming.Dcut,shape.2.1,take_value _ _ 5 4 (by decide) q4,←A4cut] at rec4
  have gate4 : (y+A4.val)/10=1 := rec4.symm
  have q5 : (Q rows base 5).take 4=[7,10,3,(y+1)%10] := by
    simpa only [q4,image4_five y A4.val gate4] using out4
  have fourthBound : (y+1)%10≤7 := final_last_bound y A4.val yb A4b gate4
  obtain ⟨A5,A5cut,_out5⟩ := caps_forward_prefix width rows hc base hb
    5 (by decide) 4 (by decide) hw4 4 (by decide)
  change A5.val=highCarryAt (Q rows base 5) (scalarCarry (base+5)) 4 at A5cut
  have A5b : A5.val≤1 := Nat.le_of_lt_succ A5.isLt
  have threePort : Terminal5TenThird.Selection 3 a5.val c7.val := by
    simpa only [shape.2.2.2] using prior.future.selected
  have a5one := selected_three_inlet a5.val c7.val threePort
  have len5 : (Q rows base 5).length=width :=
    (caps_head_data width rows hc (base+5) (by omega)).source_length
  have rec5 := highCarryAt_eq (Q rows base 5) (scalarCarry (base+5)) 3
    (by rw [len5]; omega)
  change highCarryAt (Q rows base 5) (scalarCarry (base+5)) 3=
    ((Q rows base 5).getD 3 0+highCarryAt (Q rows base 5) (scalarCarry (base+5)) 4)/10 at rec5
  rw [←prior.future.acut,a5one,take_value _ _ 4 3 (by decide) q5,←A5cut] at rec5
  change 1=((y+1)%10+A5.val)/10 at rec5
  omega

/-- The original caller remains unchanged; every width and new inlet
used in the fifth-column contradiction is derived inside the proof. -/
theorem caps_phase2_fifteen_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+2) []).take 3=[3,9,15]) :
    ∃ b c d : Fin 2, ∃ p : Nat, ∃ B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2,
      ReturnProfile width rows base p b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 ∧
      p∈[4,5,6,8,13,14,15] := by
  obtain ⟨b,c,d,p,B,C,D,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,prior⟩ :=
    caps_phase2_fifteen_return_profile width rows hc base hb entry
  have notThree : p≠3 := by
    intro eq
    exact profile_bad_fourth_excluded width rows hc base hb p
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 prior (Or.inl eq)
  have notTwelve : p≠12 := by
    intro eq
    exact profile_bad_fourth_excluded width rows hc base hb p
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 prior (Or.inr (Or.inl eq))
  have notSeventeen : p≠17 := by
    intro eq
    exact profile_bad_fourth_excluded width rows hc base hb p
      b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 prior (Or.inr (Or.inr eq))
  have values : p∈[4,5,6,8,13,14,15] := by
    have old := prior.source_values
    simp only [List.mem_cons,List.not_mem_nil,or_false] at old ⊢
    omega
  exact ⟨b,c,d,p,B,C,D,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,prior,values⟩

theorem caps_phase2_fifteen_fourth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+2) []).take 3=[3,9,15]) :
    (rows.getD (base+2) []).getD 3 0∈[4,5,6,8,13,14,15] := by
  obtain ⟨b,c,d,p,B,C,D,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,prior,values⟩ :=
    caps_phase2_fifteen_refined_profile width rows hc base hb entry
  have source : (Q rows base 2).getD 3 0=p :=
    take_value _ _ 4 3 (by decide) prior.incoming.source_four
  change (Q rows base 2).getD 3 0∈[4,5,6,8,13,14,15]
  rw [source]
  exact values

#print axioms profile_bad_fourth_excluded
#print axioms caps_phase2_fifteen_refined_profile
#print axioms caps_phase2_fifteen_fourth_values
end W20ScalarT240.Terminal2FifteenFifth
