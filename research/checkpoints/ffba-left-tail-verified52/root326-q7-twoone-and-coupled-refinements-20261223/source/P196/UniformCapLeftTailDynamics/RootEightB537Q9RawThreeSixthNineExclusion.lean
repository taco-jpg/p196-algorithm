import P196.UniformCapLeftTailDynamics.RootEightB537Q9FourCellRigidity
import P196.UniformCapLeftTailDynamics.RootEightBackwardResidualCarryCompatibility

/-! Remove the raw3 sixth-source9 alternative with complete phase10 tails.
The proof uses the next target17,12,11 and the original [16,16] terminal border.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B537Q9FourCellScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537Q9RawThreeSixthNineExclusion

private theorem terminal_five_seventeen_twelve_eleven_impossible
    (X R : List Nat) (hR : R≠[])
    (hState : AlignedPaddedState X (17::12::11::R) 1 1 1 9 4 0)
    (hTerminal : Terminal16State (X++[16,16]) 5) : False := by
  obtain ⟨a,A,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X (12::11::R) 1 1 1 9 4 0 8
      hState (by intro hz; cases hz) (by decide) (by decide)
  have hLower : 5≤a+1 := by
    have hBound := (terminal16_head_bounds (X++[16,16]) 5 hTerminal).1
    simpa only [hShape,List.cons_append,List.headD_cons] using hBound
  have ha8 : a=8 := by omega
  have hs0 : s=0 := by omega
  have hAState : AlignedPaddedState A (12::11::R) 0 1 1 8 4 0 := by
    simpa only [hs0] using hAfter
  have hEight : Terminal16State (8::(A++[16,16])) 5 := by
    simpa only [hShape,ha8,List.cons_append] using hTerminal
  have hATerminal : Terminal16State (A++[16,16]) 3 :=
    terminal16_normal_step (A++[16,16]) 5 8 hEight (by decide) (by decide)
  obtain ⟨b,U,s2,k2,hShape2,_,hs2,hk2,hCell2,hAfter2⟩ :=
    aligned_padded_normal_step A (11::R) 0 1 1 8 4 0 4
      hAState (by intro hz; cases hz) (by decide) (by decide)
  have hCases : (b=2 ∧ s2=0) ∨ (b=6 ∧ s2=1) := by omega
  rcases hCases with ⟨hb2,hs2Zero⟩ | ⟨hb6,hs2One⟩
  · have hTwo : Terminal16State (2::(U++[16,16])) 3 := by
      simpa only [hShape2,hb2,List.cons_append] using hATerminal
    have hUr : exitCarry U.reverse 1=0 := by
      simpa only [hs2Zero] using hAfter2.source_reverse
    have hPadReverse : exitCarry (U++[16,16]).reverse 1=0 := by
      rw [BackwardResidualCarryCompatibility.terminal_sixteen_sixteen_reverse_one]
      exact hUr
    exact terminal16_deficit_reverse_zero_impossible
      (U++[16,16]) 3 (by decide) hTwo hPadReverse
  · have hSix : Terminal16State (6::(U++[16,16])) 3 := by
      simpa only [hShape2,hb6,List.cons_append] using hATerminal
    have hUTerminal : Terminal16State (U++[16,16]) 3 :=
      terminal16_normal_step (U++[16,16]) 3 6 hSix (by decide) (by decide)
    have hUState : AlignedPaddedState U (11::R) 0 1 1 4 4 1 := by
      simpa only [hs2One] using hAfter2
    obtain ⟨c,V,s3,k3,hShape3,_,hs3,hk3,hCell3,hAfter3⟩ :=
      aligned_padded_normal_step U R 0 1 1 4 4 1 7
        hUState hR (by decide) (by decide)
    have hc13 : c≤13 := by
      have hBound := (terminal16_head_bounds (U++[16,16]) 3 hUTerminal).2
      simpa only [hShape3,List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
    have hcEq : c=13 := by omega
    have hs3One : s3=1 := by omega
    have hExcess : Terminal16State (13::(V++[16,16])) 3 := by
      simpa only [hShape3,hcEq,List.cons_append] using hUTerminal
    have hVReverse : exitCarry V.reverse 1=1 := by
      simpa only [hs3One] using hAfter3.source_reverse
    have hPadReverse : exitCarry (V++[16,16]).reverse 1=1 := by
      rw [BackwardResidualCarryCompatibility.terminal_sixteen_sixteen_reverse_one]
      exact hVReverse
    have hPadBound : bounded (V++[16,16]) := by
      intro v hv
      rcases List.mem_append.mp hv with hOld | hPad
      · exact hAfter3.source_bounded v hOld
      · have hv16 : v=16 := by simpa using hPad
        subst v
        decide
    exact terminal16_excess_reverse_impossible
      (V++[16,16]) 3 hExcess hPadBound hPadReverse

theorem complete_raw_three_sixth_ne_nine
    (X R : List Nat) (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hTerminal : Terminal16State (X++[16,16]) 4)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 0 1
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 1) 4=
      10::17::12::11::(R++[10])) :
    X.headD 0≠9 := by
  intro hHead
  cases X with
  | nil =>
    simp only [List.headD_nil] at hHead
    omega
  | cons x A =>
    have hx9 : x=9 := by simpa only [List.headD_cons] using hHead
    subst x
    have hA : bounded A := fun a ha => hX a (List.mem_cons_of_mem 9 ha)
    have hs : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
      (fun a ha => hA a (List.mem_reverse.mp ha))
    have hSource : (9+exitCarry A.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hReverse
    have hAr : exitCarry A.reverse 1=0 := by omega
    let G := N152CarrySeparation.NeutralRunInverse.aligned A 1 1
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (9::A) 1 1=9::G := by
      simp only [aligned_cons,hAr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hG : bounded G := fun a ha => hImage a
      (by rw [hAlign]; exact List.mem_cons_of_mem 9 ha)
    have hu : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hFirst : 9+(1+(9+exitCarry G.reverse 1)/10)=10 := by
      have hEq := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
        List.headD_cons,Nat.reduceAdd,Nat.reduceMod] using hEq
    have hGr : exitCarry G.reverse 1=0 := by omega
    have hCut : 10::paddedScan G 0 1 9 4=10::17::12::11::(R++[10]) := by
      simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
        hGr,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    have hATerminal : Terminal16State (A++[16,16]) 5 :=
      terminal16_normal_step (A++[16,16]) 4 9
        (by simpa only [List.cons_append] using hTerminal) (by decide) (by decide)
    have hAState : AlignedPaddedState A (17::12::11::(R++[10])) 1 1 1 9 4 0 :=
      { source_bounded := hA
        image_bounded := hG
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hAr
        source_reverse_bit := by decide
        scan := ⟨0,9,by decide,by
          change 9+0=9+exitCarry G.reverse 1
          rw [hGr],(List.cons.inj hCut).2⟩ }
    have hRne : R++[10]≠[] := by
      intro hz
      have hLength := congrArg List.length hz
      simp only [List.length_append,List.length_cons,List.length_nil] at hLength
      omega
    exact terminal_five_seventeen_twelve_eleven_impossible
      A (R++[10]) hRne hAState hATerminal

#print axioms terminal_five_seventeen_twelve_eleven_impossible
#print axioms complete_raw_three_sixth_ne_nine
end B537Q9RawThreeSixthNineExclusion
end UniformCapLeftTailDynamics
