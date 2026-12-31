import P196.W20ScalarT240.Terminal73ElevenShiftedRefinedAlgebra
import P196.W20ScalarT240.Terminal73ElevenIncomingActual
import P196.W20ScalarT240.ShiftedColumnTrap

namespace W20ScalarT240.Terminal73ElevenShiftedRefined
open ExceptionalPrefix ColumnNormalization Terminal76Boundary Terminal73ElevenIncoming
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev take_value := p196SeventyThreeFourteenTakeValue
private abbrev take_succ_getD := p196LateLowerTakeSucc
private abbrev actual_edge := p196LateLowerEdge

/-- The depth4 obstruction is at shifted74; the depth3 obstruction is at
shifted78. Every high carry is the corresponding field of the SAME parent
profile, rather than a fresh existential inlet. -/
theorem profile_safe
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w : Fin 19) (a b c d e f g : Fin 2)
    (p : Terminal73ElevenIncoming.ActualProfile width rows base w a b c d e f g) :
    Safe w a b c d e f g := by
  have hw5 := p.width_five
  constructor
  · intro hw
    have hw3 : w.val≠3 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      omega
    have ha : a.val=0 := p.selected.2.2.1 hw3
    have hbval : b.val=1 := by
      apply p.selected.2.2.2.1
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using hw
    have q74 : (Q rows base 74).take 4=[4,6,3,9] :=
      p.q74.trans (early_image w a hw ha)
    apply Classical.byContradiction
    intro hzero
    have hcval : c.val=1 := by have h := c.isLt; omega
    have low74 : lowCarryAt (Q rows base 74)
        (leftLow (base+74) (cut (base+74))) 4=0 := by
      unfold lowCarryAt
      rw [q74]
      rcases hb with rfl | rfl | rfl <;> decide
    have cut74 : highCarryAt (Q rows base 74) (scalarCarry (base+74)) 4=1 :=
      p.bcut.symm.trans hbval
    have cut75 : highCarryAt (Q rows base 75) (scalarCarry (base+75)) 4=1 :=
      p.ccut.symm.trans hcval
    have ports74 := edge_ports width (base+74) _ _
      (actual_edge width rows hc (base+74) (by omega))
    have value74 : (Q rows base 74).getD 3 0=9 :=
      take_value _ _ 4 3 (by decide) q74
    have previous : highDigitAt (Q rows base 74) (scalarCarry (base+74)) 3=0 := by
      rw [highDigitAt_eq _ _ 3 (by rw [ports74.1]; omega),value74,cut74]
    have edge73 := actual_edge width rows hc (base+73) (by omega)
    have edge74 := actual_edge width rows hc (base+74) (by omega)
    have next73 : (base+73+1)%240=base+74 := by omega
    have next74 : (base+74+1)%240=base+75 := by omega
    have before : base+74-1=base+73 := by omega
    rw [next73] at edge73
    rw [next74] at edge74
    have edgeA : edgeB width (base+74-1) (Q rows base 73) (Q rows base 74)=true := by
      simpa only [before] using edge73
    have clockA : clock (base+74-1)=0 := by
      rcases hb with rfl | rfl | rfl <;> rfl
    have advanceA : advance (base+74-1)≠1 := by
      rcases hb with rfl | rfl | rfl <;> decide
    have clockB : clock (base+74)=1 := by
      rcases hb with rfl | rfl | rfl <;> rfl
    have advanceB : advance (base+74)≠1 := by
      rcases hb with rfl | rfl | rfl <;> decide
    have highC : highCarryAt (Q rows base 75)
        (scalarCarry ((base+74+1)%240)) 4=1 := by
      simpa only [next74] using cut75
    exact ShiftedColumnTrap.shifted_no_trap width (base+74)
      (Q rows base 73) (Q rows base 74) (Q rows base 75)
      edgeA edge74 clockA advanceA clockB advanceB 4 (by decide) (by omega)
      low74 cut74 highC previous
  · rintro ⟨h9,hf,hg⟩
    have ports78 := edge_ports width (base+78) _ _
      (actual_edge width rows hc (base+78) (by omega))
    have pair78 : (Q rows base 78).take 2=[7,4] := by
      have h := congrArg (List.take 2) p.q78
      have selectedPair := p.selected.2.2.2.2.2.2.1
      simpa only [List.take_take,Nat.min_eq_left (by decide : 2≤3),selectedPair] using h
    have third78 : (Q rows base 78).getD 2 0=9 :=
      (take_value _ _ 3 2 (by decide) p.q78).trans h9
    have q78 : (Q rows base 78).take 3=[7,4,9] := by
      calc
        _ = (Q rows base 78).take 2++[(Q rows base 78).getD 2 0] :=
          take_succ_getD _ 2 (by rw [ports78.1]; omega)
        _ = [7,4,9] := by
          rw [pair78,third78]
          rfl
    have low78 : lowCarryAt (Q rows base 78)
        (leftLow (base+78) (cut (base+78))) 3=0 := by
      unfold lowCarryAt
      rw [q78]
      rcases hb with rfl | rfl | rfl <;> decide
    have cut78 : highCarryAt (Q rows base 78) (scalarCarry (base+78)) 3=1 :=
      p.fcut.symm.trans hf
    have cut79 : highCarryAt (Q rows base 79) (scalarCarry (base+79)) 3=1 :=
      p.gcut.symm.trans hg
    have previous : highDigitAt (Q rows base 78) (scalarCarry (base+78)) 2=0 := by
      rw [highDigitAt_eq _ _ 2 (by rw [ports78.1]; omega),third78,cut78]
    have edge77 := actual_edge width rows hc (base+77) (by omega)
    have edge78 := actual_edge width rows hc (base+78) (by omega)
    have next77 : (base+77+1)%240=base+78 := by omega
    have next78 : (base+78+1)%240=base+79 := by omega
    have before : base+78-1=base+77 := by omega
    rw [next77] at edge77
    rw [next78] at edge78
    have edgeA : edgeB width (base+78-1) (Q rows base 77) (Q rows base 78)=true := by
      simpa only [before] using edge77
    have clockA : clock (base+78-1)=0 := by
      rcases hb with rfl | rfl | rfl <;> rfl
    have advanceA : advance (base+78-1)≠1 := by
      rcases hb with rfl | rfl | rfl <;> decide
    have clockB : clock (base+78)=1 := by
      rcases hb with rfl | rfl | rfl <;> rfl
    have advanceB : advance (base+78)≠1 := by
      rcases hb with rfl | rfl | rfl <;> decide
    have highC : highCarryAt (Q rows base 79)
        (scalarCarry ((base+78+1)%240)) 3=1 := by
      simpa only [next78] using cut79
    exact ShiftedColumnTrap.shifted_no_trap width (base+78)
      (Q rows base 77) (Q rows base 78) (Q rows base 79)
      edgeA edge78 clockA advanceA clockB advanceB 3 (by decide) (by omega)
      low78 cut78 highC previous

/-- Full original incoming/late history is retained. Refined is a necessary
restriction; it asserts neither a realizable cap nor a global P196 solution. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (a b c d e f g : Fin 2) : Prop where
  prior : Terminal73ElevenIncoming.ActualProfile width rows base w a b c d e f g
  safe : Safe w a b c d e f g
  refined : Refined w a b c d e f g

theorem caps_phase73_eleven_shifted_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,11]) :
    ∃ w : Fin 19, ∃ a b c d e f g : Fin 2,
      ActualProfile width rows base w a b c d e f g := by
  obtain ⟨w,a,b,c,d,e,f,g,p⟩ :=
    caps_phase73_eleven_profile width rows hc base hb entry
  have safe := profile_safe width rows hc base hb w a b c d e f g p
  exact ⟨w,a,b,c,d,e,f,g,⟨p,safe,
    safe_refinement w a b c d e f g p.bounds.1 p.bounds.2 p.gate safe⟩⟩

theorem caps_phase73_eleven_next_third_one_six
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,11]) :
    (rows.getD ((base+80)%240) []).take 2=[17,3] ∧
      ((rows.getD ((base+80)%240) []).getD 2 0=1 ∨
        (rows.getD ((base+80)%240) []).getD 2 0=6) := by
  obtain ⟨w,a,b,c,d,e,f,g,p⟩ :=
    caps_phase73_eleven_shifted_profile width rows hc base hb entry
  have pair := (caps_phase73_eleven_next_pair_third width rows hc base hb entry).1
  have third := take_value _ _ 3 2 (by decide) p.prior.qnext
  refine ⟨pair,?_⟩
  rw [third]
  rcases p.refined with ⟨_,_,one⟩ | ⟨_,_,_,_,six⟩
  · exact Or.inl one
  · exact Or.inr six

theorem caps_phase73_eleven_four_nine_next_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,11])
    (fourth : (Q rows base 73).getD 3 0∈[4,9]) :
    highCarryAt (Q rows base 75) (scalarCarry (base+75)) 4=0 ∧
      (rows.getD ((base+80)%240) []).getD 2 0=1 := by
  obtain ⟨w,a,b,c,d,e,f,g,p⟩ :=
    caps_phase73_eleven_shifted_profile width rows hc base hb entry
  have hw : w.val∈[4,9] := by simpa only [p.prior.wval] using fourth
  have c0 : c.val=0 := p.safe.1 hw
  have cut75 := p.prior.ccut.symm.trans c0
  have third := take_value _ _ 3 2 (by decide) p.prior.qnext
  refine ⟨cut75,?_⟩
  rw [third]
  rcases p.refined with ⟨_,_,one⟩ | ⟨c1,_,_,_,_⟩
  · exact one
  · omega

#print axioms profile_safe
#print axioms caps_phase73_eleven_shifted_profile
#print axioms caps_phase73_eleven_next_third_one_six
#print axioms caps_phase73_eleven_four_nine_next_one
end W20ScalarT240.Terminal73ElevenShiftedRefined
