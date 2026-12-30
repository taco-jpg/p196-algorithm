import P196.W20ScalarT240.Terminal2ElevenZeroAlgebra
import P196.W20ScalarT240.Terminal2ElevenNineActual
import P196.W20ScalarT240.ShiftedColumnTrap

namespace W20ScalarT240.Terminal2ElevenZero
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
open Terminal2ElevenPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private abbrev take_value := p196SeventyThreeFourteenTakeValue
private abbrev take_succ_getD := p196LateLowerTakeSucc
private abbrev actual_edge := p196FiveFourteenEdge

structure FifthProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (b c d B C D : Fin 2) : Prop where
  prior : ActualProfile width rows base 0 b c d B C D
  source_five : (Q rows base 2).take 5=[3,9,11,0,9]
  q3 : (Q rows base 3).take 5=[9,13,1,2,10]
  q4 : (Q rows base 4).take 5=[0,7,3,5,0]
  q5 : (Q rows base 5).take 4=[7,10,8,5]
  B_one : B.val=1
  C_one : C.val=1
  D_zero : D.val=0
  phase2_cut5_one : highCarryAt (Q rows base 2) (scalarCarry (base+2)) 5=1
  phase3_cut5_zero : highCarryAt (Q rows base 3) (scalarCarry (base+3)) 5=0

/-- The zero fourth entry is retained, with an exact next-column history.
All earlier incoming and future witnesses remain in prior. -/
theorem profile_zero_fifth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (b c d B C D : Fin 2)
    (prior : ActualProfile width rows base 0 b c d B C D) :
    FifthProfile width rows base b c d B C D := by
  have shape := zero_shape B.val C.val _ _ prior.selected
  have hw5 := prior.prior.width_five
  have hw4 : 4≤width := by omega
  have ports2 := edge_ports width (base+2) _ _
    (actual_edge width rows hc (base+2) (by omega))
  have len2 : (Q rows base 2).length=width := ports2.1
  let z := (Q rows base 2).getD 4 0
  have raw2 : (Q rows base 2).take 5=[3,9,11,0,z] := by
    calc
      _ = (Q rows base 2).take 4++[z] :=
        take_succ_getD _ 4 (by rw [len2]; omega)
      _ = [3,9,11,0,z] := by rw [prior.source_four]; rfl
  have zb : z≤18 := ports2.2.2.1 z
    (List.mem_of_mem_take (by rw [raw2]; simp))
  obtain ⟨A2,A2cut,out2⟩ := caps_forward_prefix width rows hc base hb
    2 (by decide) 5 (by decide) hw5 5 (by decide)
  change A2.val=highCarryAt (Q rows base 2) (scalarCarry (base+2)) 5 at A2cut
  change (Q rows base 3).take 5=(step 2 ((Q rows base 2).take 5) A2.val).take 5 at out2
  have A2b : A2.val≤1 := Nat.le_of_lt_succ A2.isLt
  let x := x3 z A2.val
  have q3 : (Q rows base 3).take 5=[9,13,1,2,x] := by
    simpa only [raw2,image2_zero z A2.val zb A2b] using out2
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
  rw [←prior.Ccut,shape.1,take_value _ _ 5 4 (by decide) q3,←A3cut] at rec3
  have gate3 : (x+A3.val)/10=1 := rec3.symm
  have xb : x≤10 := x3_upper z A2.val zb A2b
  obtain ⟨A4,A4cut,out4⟩ := caps_forward_prefix width rows hc base hb
    4 (by decide) 5 (by decide) hw5 4 (by decide)
  change A4.val=highCarryAt (Q rows base 4) (scalarCarry (base+4)) 5 at A4cut
  change (Q rows base 5).take 4=(step 4 ((Q rows base 4).take 5) A4.val).take 4 at out4
  have A4b : A4.val≤1 := Nat.le_of_lt_succ A4.isLt
  obtain ⟨A5,A5cut,_out5⟩ := caps_forward_prefix width rows hc base hb
    5 (by decide) 4 (by decide) hw4 4 (by decide)
  change A5.val=highCarryAt (Q rows base 5) (scalarCarry (base+5)) 4 at A5cut
  have len5 : (Q rows base 5).length=width :=
    (caps_head_data width rows hc (base+5) (by omega)).source_length
  have notNine : x≠9 := by
    intro nine
    have one : A3.val=1 := by omega
    have q4nine : (Q rows base 4).take 5=[0,7,3,5,9] := by
      simpa only [q3,nine,one,Terminal2ElevenNine.image3_nine] using out3
    have q5nine : (Q rows base 5).take 4=[7,10,8,14+A4.val] := by
      simpa only [q4nine,Terminal2ElevenNine.image4_nine A4.val A4b] using out4
    have rec5 := highCarryAt_eq (Q rows base 5) (scalarCarry (base+5)) 3
      (by rw [len5]; omega)
    change highCarryAt (Q rows base 5) (scalarCarry (base+5)) 3=
      ((Q rows base 5).getD 3 0+highCarryAt (Q rows base 5) (scalarCarry (base+5)) 4)/10 at rec5
    rw [prior.phase5_cut3_zero,take_value _ _ 4 3 (by decide) q5nine,←A5cut] at rec5
    change 0=(14+A4.val+A5.val)/10 at rec5
    omega
  have ten : x=10 := by omega
  have picked := ten_forces z A2.val zb A2b ten
  have q2exact : (Q rows base 2).take 5=[3,9,11,0,9] := by
    simpa only [picked.1] using raw2
  have q3exact : (Q rows base 3).take 5=[9,13,1,2,10] := by
    simpa only [ten] using q3
  have high2 : highCarryAt (Q rows base 2) (scalarCarry (base+2)) 5=1 :=
    A2cut.symm.trans picked.2
  have notOne : A3.val≠1 := by
    intro one
    have high3 : highCarryAt (Q rows base 3) (scalarCarry (base+3)) 5=1 :=
      A3cut.symm.trans one
    have low2 : lowCarryAt (Q rows base 2)
        (leftLow (base+2) (cut (base+2))) 5=0 := by
      unfold lowCarryAt
      rw [q2exact]
      rcases hb with rfl | rfl | rfl <;> decide
    have value2 : (Q rows base 2).getD 4 0=9 :=
      take_value _ _ 5 4 (by decide) q2exact
    have previous : highDigitAt (Q rows base 2) (scalarCarry (base+2)) (5-1)=0 := by
      change highDigitAt (Q rows base 2) (scalarCarry (base+2)) 4=0
      rw [highDigitAt_eq _ _ 4 (by rw [len2]; omega),value2,high2]
    have prev : base+2-1=base+1 := by omega
    have next1 : (base+1+1)%240=base+2 := by omega
    have next2 : (base+2+1)%240=base+3 := by omega
    have edge1 : edgeB width (base+2-1) (Q rows base 1) (Q rows base 2)=true := by
      simpa only [Q,prev,next1] using
        actual_edge width rows hc (base+1) (by omega)
    have edge2 : edgeB width (base+2) (Q rows base 2) (Q rows base 3)=true := by
      simpa only [Q,next2] using
        actual_edge width rows hc (base+2) (by omega)
    exact ShiftedColumnTrap.shifted_no_trap width (base+2)
      (Q rows base 1) (Q rows base 2) (Q rows base 3) edge1 edge2
      (by rcases hb with rfl | rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl | rfl <;> decide)
      5 (by decide) hw5 low2 high2
      (by simpa only [next2] using high3) previous
  have A3zero : A3.val=0 := by omega
  have high3zero : highCarryAt (Q rows base 3) (scalarCarry (base+3)) 5=0 :=
    A3cut.symm.trans A3zero
  have q4 : (Q rows base 4).take 5=[0,7,3,5,0] := by
    simpa only [q3exact,A3zero,image3_ten 0 (by decide)] using out3
  have q5 : (Q rows base 5).take 4=[7,10,8,5] := by
    simpa only [q4,image4_zero A4.val A4b] using out4
  have rec2 := highCarryAt_eq (Q rows base 2) (scalarCarry (base+2)) 4
    (by rw [len2]; omega)
  change highCarryAt (Q rows base 2) (scalarCarry (base+2)) 4=
    ((Q rows base 2).getD 4 0+highCarryAt (Q rows base 2) (scalarCarry (base+2)) 5)/10 at rec2
  rw [←prior.Bcut,take_value _ _ 5 4 (by decide) q2exact,high2] at rec2
  have Bone : B.val=1 := rec2
  have len4 : (Q rows base 4).length=width :=
    (caps_head_data width rows hc (base+4) (by omega)).source_length
  have rec4 := highCarryAt_eq (Q rows base 4) (scalarCarry (base+4)) 4
    (by rw [len4]; omega)
  change highCarryAt (Q rows base 4) (scalarCarry (base+4)) 4=
    ((Q rows base 4).getD 4 0+highCarryAt (Q rows base 4) (scalarCarry (base+4)) 5)/10 at rec4
  rw [←prior.Dcut,take_value _ _ 5 4 (by decide) q4,←A4cut] at rec4
  change D.val=(0+A4.val)/10 at rec4
  simp only [Nat.zero_add] at rec4
  have Dzero : D.val=0 := by omega
  exact ⟨prior,q2exact,q3exact,q4,q5,Bone,shape.1,Dzero,high2,high3zero⟩

theorem caps_phase2_eleven_zero_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+2) []).take 4=[3,9,11,0]) :
    ∃ b c d B C D : Fin 2, FifthProfile width rows base b c d B C D := by
  have entry3 : (rows.getD (base+2) []).take 3=[3,9,11] := by
    simpa only [List.take_take] using congrArg (fun q : List Nat => q.take 3) entry
  obtain ⟨b,c,d,p,B,C,D,prior⟩ :=
    caps_phase2_eleven_profile width rows hc base hb entry3
  have source : (Q rows base 2).getD 3 0=p :=
    take_value _ _ 4 3 (by decide) prior.source_four
  have zero : (Q rows base 2).getD 3 0=0 :=
    take_value _ _ 4 3 (by decide) entry
  have eq : p=0 := source.symm.trans zero
  have priorZero : ActualProfile width rows base 0 b c d B C D := by
    simpa only [eq] using prior
  exact ⟨b,c,d,B,C,D,profile_zero_fifth width rows hc base hb b c d B C D priorZero⟩

theorem caps_phase2_eleven_zero_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+2) []).take 4=[3,9,11,0]) :
    (rows.getD (base+2) []).take 5=[3,9,11,0,9] ∧
      (rows.getD (base+3) []).take 5=[9,13,1,2,10] ∧
      (rows.getD (base+4) []).take 5=[0,7,3,5,0] ∧
      (rows.getD (base+5) []).take 4=[7,10,8,5] := by
  obtain ⟨b,c,d,B,C,D,p⟩ := caps_phase2_eleven_zero_profile width rows hc base hb entry
  exact ⟨p.source_five,p.q3,p.q4,p.q5⟩

#print axioms profile_zero_fifth
#print axioms caps_phase2_eleven_zero_profile
#print axioms caps_phase2_eleven_zero_values
end W20ScalarT240.Terminal2ElevenZero
