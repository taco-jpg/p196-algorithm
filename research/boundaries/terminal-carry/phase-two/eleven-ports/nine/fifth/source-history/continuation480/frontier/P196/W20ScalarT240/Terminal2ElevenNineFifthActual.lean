import P196.W20ScalarT240.Terminal2ElevenNineFifthAlgebra
import P196.W20ScalarT240.Terminal2ElevenNineActual
import P196.W20ScalarT240.Terminal5TenSixFourthActual
import P196.W20ScalarT240.Terminal69ThirdActual

namespace W20ScalarT240.Terminal2ElevenNineFifth
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
open Terminal2ElevenPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

elab "p196TwoElevenNineFifthTakeValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal69ThirdActual
    `W20ScalarT240.Terminal69Third.take_value)
elab "p196TwoElevenNineFifthTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal69ThirdActual
    `W20ScalarT240.Terminal69Third.take_succ_getD)
private abbrev take_value := p196TwoElevenNineFifthTakeValue
private abbrev take_succ_getD := p196TwoElevenNineFifthTakeSucc
private abbrev actual_edge := p196FiveFourteenEdge

/-- The complete refined Nine history and its same ten TenThird witnesses
remain. Fresh A2/A3/A4 are actual cut5s; A5..A10 are the six distinct
witnesses returned by the phase5 fourth-column supplier. -/
structure FifthProfile (width : Nat) (rows : List (List Nat)) (base z : Nat)
    (b c d B C D p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
      A2 A3 A4 A5 A6 A7 A8 A9 A10 : Fin 2) : Prop where
  prior : Terminal2ElevenNine.RefinedProfile width rows base 9 b c d B C D
  width_five : 5≤width
  source_six : t5 (w4 (v3 9 B.val) C.val) D.val=6
  ten : Terminal5TenThird.ActualProfile width rows base
    (t5 (w4 (v3 9 B.val) C.val) D.val) p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
  zval : z=(Q rows base 2).getD 4 0
  z_bound : z≤18
  source_five : (Q rows base 2).take 5=[3,9,11,9,z]
  A2cut : A2.val=highCarryAt (Q rows base 2) (scalarCarry (base+2)) 5
  A3cut : A3.val=highCarryAt (Q rows base 3) (scalarCarry (base+3)) 5
  A4cut : A4.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 5
  old2_link : B.val=(z+A2.val)/10
  old3_link : C.val=(x3 z+A3.val)/10
  old4_link : D.val=(y4 (x3 z) A3.val+A4.val)/10
  B_zero : B.val=0
  C_one : C.val=1
  phase2_cut4_zero : highCarryAt (Q rows base 2) (scalarCarry (base+2)) 4=0
  phase3_cut4_one : highCarryAt (Q rows base 3) (scalarCarry (base+3)) 4=1
  gate2 : (z+A2.val)/10=0
  gate3 : (x3 z+A3.val)/10=1
  image2 : (Q rows base 3).take 5=(step 2 ((Q rows base 2).take 5) A2.val).take 5
  image3 : (Q rows base 4).take 5=(step 3 ((Q rows base 3).take 5) A3.val).take 5
  image4 : (Q rows base 5).take 4=(step 4 ((Q rows base 4).take 5) A4.val).take 4
  q3 : (Q rows base 3).take 5=[9,13,1,1,x3 z]
  q4 : (Q rows base 4).take 5=[0,7,3,3,y4 (x3 z) A3.val]
  q5 : (Q rows base 5).take 4=[7,10,6,u5 (y4 (x3 z) A3.val) A4.val]
  six : Terminal5TenSixFourth.ActualProfile width rows base
    (u5 (y4 (x3 z) A3.val) A4.val)
    p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10
  six_cover : u5 (y4 (x3 z) A3.val) A4.val∈[0,1,5,6]
  selected : Port z A3.val (y4 (x3 z) A3.val)
    (u5 (y4 (x3 z) A3.val) A4.val) D.val
  source_values : z∈[1,5,6]
  D_zero_iff : D.val=0 ↔ z=1
  fourth5_values : u5 (y4 (x3 z) A3.val) A4.val∈[5,6]

theorem profile_nine_fifth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (b c d B C D : Fin 2)
    (prior : Terminal2ElevenPorts.ActualProfile width rows base 9 b c d B C D) :
    ∃ z : Nat, ∃ p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
      A2 A3 A4 A5 A6 A7 A8 A9 A10 : Fin 2,
      FifthProfile width rows base z b c d B C D
        p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 := by
  have zero := Terminal2ElevenNine.profile_nine_cut_zero width rows hc base hb b c d B C D prior
  have nineZero : (9 : Nat)=9 → B.val=0 := fun _ => zero
  have refined : Terminal2ElevenNine.RefinedProfile width rows base 9 b c d B C D :=
    ⟨prior,nineZero,Terminal2ElevenNine.refined_port 9 B.val C.val
      (w4 (v3 9 B.val) C.val) (t5 (w4 (v3 9 B.val) C.val) D.val)
      prior.selected nineZero⟩
  have shape := Terminal2ElevenNine.nine_six B.val C.val
    (w4 (v3 9 B.val) C.val) (t5 (w4 (v3 9 B.val) C.val) D.val) refined.selected
  have hw5 := prior.prior.width_five
  obtain ⟨p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,ten⟩ := prior.fifth_history
  have tenSix : Terminal5TenThird.ActualProfile width rows base 6
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 := by
    simpa only [shape.2.2.2] using ten
  have ports2 := edge_ports width (base+2) _ _
    (actual_edge width rows hc (base+2) (by omega))
  have len2 : (Q rows base 2).length=width := ports2.1
  let z := (Q rows base 2).getD 4 0
  have raw2 : (Q rows base 2).take 5=[3,9,11,9,z] := by
    calc
      _ = (Q rows base 2).take 4++[z] :=
        take_succ_getD _ 4 (by rw [len2]; omega)
      _ = [3,9,11,9,z] := by rw [prior.source_four]; rfl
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
  rw [←prior.Bcut,←A2cut] at rec2
  have link2 : B.val=(z+A2.val)/10 := rec2
  have gate2 : (z+A2.val)/10=0 := link2.symm.trans shape.1
  let x := x3 z
  have q3 : (Q rows base 3).take 5=[9,13,1,1,x] := by
    simpa only [raw2,image2_five z A2.val gate2] using out2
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
  rw [←prior.Ccut,take_value _ _ 5 4 (by decide) q3,←A3cut] at rec3
  have link3 : C.val=(x+A3.val)/10 := rec3
  have gate3 : (x+A3.val)/10=1 := link3.symm.trans shape.2.1
  let y := y4 x A3.val
  have yb : y≤18 := Terminal5FourteenThird.mod_sum_bound x (x+A3.val)
  have q4 : (Q rows base 4).take 5=[0,7,3,3,y] := by
    simpa only [q3,image3_five x A3.val gate3] using out3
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
  rw [←prior.Dcut,take_value _ _ 5 4 (by decide) q4,←A4cut] at rec4
  have link4 : D.val=(y+A4.val)/10 := rec4
  let u := u5 y A4.val
  have q5 : (Q rows base 5).take 4=[7,10,6,u] := by
    simpa only [q4,image4_five y A4.val yb A4b] using out4
  obtain ⟨A5,A6,A7,A8,A9,A10,six⟩ :=
    Terminal5TenSixFourth.profile_fourth width rows hc base hb
      u p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 tenSix q5
  have notFour : u≠4 := by
    intro four
    have atFour : Terminal5TenSixFourth.ActualProfile width rows base 4
        p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 := by
      simpa only [four] using six
    exact Terminal5TenSixFourth.profile_four_excluded width rows hc base hb
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 atFour
  have values5 : u∈[0,1,5,6] := by
    have cover := Terminal5TenSixFourth.selected_values
      u A5.val A6.val A7.val six.selected
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at cover ⊢
    omega
  have picked := fifth_port z A2.val A3.val A4.val A2b A3b A4b gate2 gate3 values5
  have selected : Port z A3.val y u D.val := by
    simpa only [link4] using picked
  have values := fifth_values z A3.val y u D.val A3b selected
  refine ⟨z,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,?_⟩
  exact {
    prior := refined
    width_five := hw5
    source_six := shape.2.2.2
    ten := ten
    zval := rfl
    z_bound := zb
    source_five := raw2
    A2cut := A2cut
    A3cut := A3cut
    A4cut := A4cut
    old2_link := link2
    old3_link := link3
    old4_link := link4
    B_zero := shape.1
    C_one := shape.2.1
    phase2_cut4_zero := prior.Bcut.symm.trans shape.1
    phase3_cut4_one := prior.Ccut.symm.trans shape.2.1
    gate2 := gate2
    gate3 := gate3
    image2 := out2
    image3 := out3
    image4 := out4
    q3 := q3
    q4 := q4
    q5 := q5
    six := six
    six_cover := values5
    selected := selected
    source_values := values.1
    D_zero_iff := values.2.1
    fourth5_values := values.2.2 }

theorem caps_phase2_eleven_nine_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+2) []).take 4=[3,9,11,9]) :
    ∃ b c d B C D : Fin 2, ∃ z : Nat,
    ∃ p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 : Fin 2,
      FifthProfile width rows base z b c d B C D
        p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A2 A3 A4 A5 A6 A7 A8 A9 A10 := by
  have entry3 : (rows.getD (base+2) []).take 3=[3,9,11] := by
    simpa only [List.take_take] using congrArg (fun q : List Nat => q.take 3) entry
  obtain ⟨b,c,d,p0,B,C,D,prior⟩ :=
    Terminal2ElevenPorts.caps_phase2_eleven_profile width rows hc base hb entry3
  have wanted : (Q rows base 2).getD 3 0=9 :=
    take_value _ _ 4 3 (by decide) entry
  have eq : p0=9 := prior.pval.trans wanted
  subst p0
  obtain ⟨z,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A2,A3,A4,A5,A6,A7,A8,A9,A10,profile⟩ :=
    profile_nine_fifth width rows hc base hb b c d B C D prior
  exact ⟨b,c,d,B,C,D,z,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,
    A2,A3,A4,A5,A6,A7,A8,A9,A10,profile⟩

theorem caps_phase2_eleven_nine_fifth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+2) []).take 4=[3,9,11,9]) :
    (rows.getD (base+2) []).getD 4 0∈[1,5,6] ∧
    (highCarryAt (rows.getD (base+4) []) (scalarCarry (base+4)) 4=0 ↔
      (rows.getD (base+2) []).getD 4 0=1) ∧
    (rows.getD (base+5) []).getD 3 0∈[5,6] ∧
    Port ((rows.getD (base+2) []).getD 4 0)
      (highCarryAt (rows.getD (base+3) []) (scalarCarry (base+3)) 5)
      ((rows.getD (base+4) []).getD 4 0)
      ((rows.getD (base+5) []).getD 3 0)
      (highCarryAt (rows.getD (base+4) []) (scalarCarry (base+4)) 4) := by
  obtain ⟨b,c,d,B,C,D,z,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,
    A2,A3,A4,A5,A6,A7,A8,A9,A10,profile⟩ :=
    caps_phase2_eleven_nine_fifth_profile width rows hc base hb entry
  have value4 : (Q rows base 4).getD 4 0=y4 (x3 z) A3.val :=
    take_value _ _ 5 4 (by decide) profile.q4
  have value5 : (Q rows base 5).getD 3 0=u5 (y4 (x3 z) A3.val) A4.val :=
    take_value _ _ 4 3 (by decide) profile.q5
  change (Q rows base 2).getD 4 0∈[1,5,6] ∧
    (highCarryAt (Q rows base 4) (scalarCarry (base+4)) 4=0 ↔
      (Q rows base 2).getD 4 0=1) ∧
    (Q rows base 5).getD 3 0∈[5,6] ∧
    Port ((Q rows base 2).getD 4 0)
      (highCarryAt (Q rows base 3) (scalarCarry (base+3)) 5)
      ((Q rows base 4).getD 4 0) ((Q rows base 5).getD 3 0)
      (highCarryAt (Q rows base 4) (scalarCarry (base+4)) 4)
  rw [←profile.zval,value4,value5,←profile.A3cut,←profile.prior.prior.Dcut]
  exact ⟨profile.source_values,profile.D_zero_iff,profile.fourth5_values,profile.selected⟩

#print axioms profile_nine_fifth
#print axioms caps_phase2_eleven_nine_fifth_profile
#print axioms caps_phase2_eleven_nine_fifth_values
end W20ScalarT240.Terminal2ElevenNineFifth
