import P196.W20ScalarT240.Terminal2ElevenNineAlgebra
import P196.W20ScalarT240.Terminal2ElevenPortsActual
import P196.W20ScalarT240.Terminal73ThirteenIncomingClosedActual

namespace W20ScalarT240.Terminal2ElevenNine
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
open Terminal2ElevenPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private abbrev take_value := p196SeventyThreeFourteenTakeValue
private abbrev take_succ_getD := p196LateLowerTakeSucc
private abbrev actual_edge := p196FiveFourteenEdge

/-- The generic phase2 caller suffices. No phase1 incoming history or
extra actual-width assumption is needed. -/
theorem profile_nine_one_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (b c d B C D : Fin 2)
    (prior : ActualProfile width rows base 9 b c d B C D)
    (one : B.val=1) : False := by
  have shape := nine_one_shape B.val C.val _ _ prior.selected one
  have hw5 := prior.prior.width_five
  have hw4 : 4≤width := by omega
  have ports2 := edge_ports width (base+2) _ _
    (actual_edge width rows hc (base+2) (by omega))
  have len2 : (Q rows base 2).length=width := ports2.1
  let z := (Q rows base 2).getD 4 0
  have raw2 : (Q rows base 2).take 5=[3,9,11,9,z] := by
    calc
      _ = (Q rows base 2).take 4++[z] :=
        take_succ_getD _ 4 (by rw [len2]; omega)
      _ = [3,9,11,9,z] := by rw [prior.source_four]; rfl
  obtain ⟨A2,A2cut,out2⟩ := caps_forward_prefix width rows hc base hb
    2 (by decide) 5 (by decide) hw5 5 (by decide)
  change A2.val=highCarryAt (Q rows base 2) (scalarCarry (base+2)) 5 at A2cut
  change (Q rows base 3).take 5=(step 2 ((Q rows base 2).take 5) A2.val).take 5 at out2
  have rec2 := highCarryAt_eq (Q rows base 2) (scalarCarry (base+2)) 4
    (by rw [len2]; omega)
  change highCarryAt (Q rows base 2) (scalarCarry (base+2)) 4=
    ((Q rows base 2).getD 4 0+highCarryAt (Q rows base 2) (scalarCarry (base+2)) 5)/10 at rec2
  rw [←prior.Bcut,one,←A2cut] at rec2
  have gate2 : (z+A2.val)/10=1 := rec2.symm
  let x := (z+1)%10
  have q3 : (Q rows base 3).take 5=[9,13,1,2,x] := by
    simpa only [raw2,image2_nine z A2.val gate2] using out2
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
  have xb : x≤9 := Nat.le_of_lt_succ (Nat.mod_lt (z+1) (by decide))
  have picked := small_carry_one x A3.val xb A3b gate3
  have q4 : (Q rows base 4).take 5=[0,7,3,5,9] := by
    simpa only [q3,picked.1,picked.2,image3_nine] using out3
  obtain ⟨A4,A4cut,out4⟩ := caps_forward_prefix width rows hc base hb
    4 (by decide) 5 (by decide) hw5 4 (by decide)
  change (Q rows base 5).take 4=(step 4 ((Q rows base 4).take 5) A4.val).take 4 at out4
  have A4b : A4.val≤1 := Nat.le_of_lt_succ A4.isLt
  have q5 : (Q rows base 5).take 4=[7,10,8,14+A4.val] := by
    simpa only [q4,image4_nine A4.val A4b] using out4
  obtain ⟨A5,A5cut,_out5⟩ := caps_forward_prefix width rows hc base hb
    5 (by decide) 4 (by decide) hw4 4 (by decide)
  change A5.val=highCarryAt (Q rows base 5) (scalarCarry (base+5)) 4 at A5cut
  have len5 : (Q rows base 5).length=width :=
    (caps_head_data width rows hc (base+5) (by omega)).source_length
  have rec5 := highCarryAt_eq (Q rows base 5) (scalarCarry (base+5)) 3
    (by rw [len5]; omega)
  change highCarryAt (Q rows base 5) (scalarCarry (base+5)) 3=
    ((Q rows base 5).getD 3 0+highCarryAt (Q rows base 5) (scalarCarry (base+5)) 4)/10 at rec5
  rw [prior.phase5_cut3_zero,take_value _ _ 4 3 (by decide) q5,←A5cut] at rec5
  change 0=(14+A4.val+A5.val)/10 at rec5
  omega

theorem profile_nine_cut_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (b c d B C D : Fin 2)
    (prior : ActualProfile width rows base 9 b c d B C D) : B.val=0 := by
  have Bb : B.val≤1 := Nat.le_of_lt_succ B.isLt
  by_cases zero : B.val=0
  · exact zero
  · have one : B.val=1 := by omega
    exact False.elim (profile_nine_one_excluded width rows hc base hb b c d B C D prior one)

/-- The entire earlier generic profile, including all ten existential
future witnesses, stays nested under prior. -/
structure RefinedProfile (width : Nat) (rows : List (List Nat)) (base p : Nat)
    (b c d B C D : Fin 2) : Prop where
  prior : ActualProfile width rows base p b c d B C D
  nine_zero : p=9 → B.val=0
  selected : RefinedPort p B.val C.val (w4 (v3 p B.val) C.val)
    (t5 (w4 (v3 p B.val) C.val) D.val)

theorem caps_phase2_eleven_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+2) []).take 3=[3,9,11]) :
    ∃ b c d : Fin 2, ∃ p : Nat, ∃ B C D : Fin 2,
      RefinedProfile width rows base p b c d B C D := by
  obtain ⟨b,c,d,p,B,C,D,prior⟩ :=
    caps_phase2_eleven_profile width rows hc base hb entry
  have zero : p=9 → B.val=0 := by
    intro eq
    subst p
    exact profile_nine_cut_zero width rows hc base hb b c d B C D prior
  exact ⟨b,c,d,p,B,C,D,⟨prior,zero,refined_port _ _ _ _ _ prior.selected zero⟩⟩

theorem caps_phase2_eleven_nine_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+2) []).take 4=[3,9,11,9]) :
    highCarryAt (rows.getD (base+2) []) (scalarCarry (base+2)) 4=0 ∧
      (rows.getD (base+5) []).take 3=[7,10,6] := by
  have entry3 : (rows.getD (base+2) []).take 3=[3,9,11] := by
    have cropped : ((rows.getD (base+2) []).take 4).take 3=
        ([3,9,11,9] : List Nat).take 3 :=
      congrArg (fun q : List Nat => q.take 3) entry
    simpa only [List.take_take] using cropped
  obtain ⟨b,c,d,p,B,C,D,refined⟩ :=
    caps_phase2_eleven_refined_profile width rows hc base hb entry3
  have source : (Q rows base 2).getD 3 0=p :=
    take_value _ _ 4 3 (by decide) refined.prior.source_four
  have nine : (Q rows base 2).getD 3 0=9 :=
    take_value _ _ 4 3 (by decide) entry
  have eq : p=9 := source.symm.trans nine
  have nineProfile : RefinedPort 9 B.val C.val (w4 (v3 9 B.val) C.val)
      (t5 (w4 (v3 9 B.val) C.val) D.val) := by
    simpa only [eq] using refined.selected
  have selected := nine_six B.val C.val _ _ nineProfile
  exact ⟨refined.prior.Bcut.symm.trans selected.1,
    by simpa only [eq,selected.2.2.2] using refined.prior.q5⟩

#print axioms profile_nine_one_excluded
#print axioms profile_nine_cut_zero
#print axioms caps_phase2_eleven_refined_profile
#print axioms caps_phase2_eleven_nine_values
end W20ScalarT240.Terminal2ElevenNine
