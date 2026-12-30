import P196.UniformCapLeftTailDynamics.RootEightB537Q9RawTwentySixSeven

/-! Extend the exact raw26 phase10 next-source alternatives by one cell.
The thirteen excess and seven deficit markers remain literal.
No signed state is silently replaced by a natural state.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates B537Q9RawTwentySixSeven
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537Q9RawTwentySixSevenPairs

def SevenPairCases (X R : List Nat) : Prop :=
  ∃ A, bounded A ∧
    ((X=9::13::A ∧
        bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) ∧
        exitCarry A.reverse 1=0 ∧
        Terminal16State (13::(A++[16,16])) 3 ∧
        paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 1
          (7+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1) 4=
          12::R) ∨
      (X=14::7::A ∧
        bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) ∧
        exitCarry A.reverse 1=1 ∧
        Terminal16State (7::(A++[16,16])) 8 ∧
        paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 1 1
          (6+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4=
          12::R))

theorem phase10_raw_twenty_six_seven_pairs
    (X R : List Nat) (hCases : SevenCases X R) :
    SevenPairCases X R := by
  obtain ⟨T,hT,hTImage,hBranches⟩ := hCases
  rcases hBranches with ⟨hX,hTr,hTTerminal,hMap⟩ |
    ⟨hX,hTr,hTTerminal,hTImageReverse,hMap⟩
  · have hState : AlignedPaddedState T (7::12::R) 1 1 1 0 4 1 :=
      { source_bounded := hT
        image_bounded := hTImage
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hTr
        source_reverse_bit := by decide
        scan := ⟨0,exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1,
          by decide,by omega,hMap⟩ }
    obtain ⟨a,A,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
      aligned_padded_normal_step T (12::R) 1 1 1 0 4 1 7
        hState (by intro he; cases he) (by decide) (by decide)
    have ha13 : a≤13 := by
      have hBound := (terminal16_head_bounds (T++[16,16]) 3 hTTerminal).2
      simpa only [hShape,List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
    have haEq : a=13 := by omega
    have hsZero : s=0 := by omega
    have hAr : exitCarry A.reverse 1=0 := by
      simpa only [hsZero] using hAfter.source_reverse
    have hMarked : Terminal16State (13::(A++[16,16])) 3 := by
      simpa only [hShape,haEq,List.cons_append] using hTTerminal
    let G := N152CarrySeparation.NeutralRunInverse.aligned A 1 1
    have hG : bounded G := hAfter.image_bounded
    have hAlign : N152CarrySeparation.NeutralRunInverse.aligned T 1 1=7::G := by
      simp only [hShape,haEq,aligned_cons,hAr,G,Nat.reduceAdd,
        Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
      (fun y hy => hG y (List.mem_reverse.mp hy))
    have hPort : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
    have hFull : 7::paddedScan G 0 1 (7+exitCarry G.reverse 1) 4=7::12::R := by
      rcases hPort with hPort | hPort
      all_goals
        simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,
          exitCarry,hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    have hWord : X=9::13::A := by rw [hX,hShape,haEq]
    exact ⟨A,hAfter.source_bounded,
      Or.inl ⟨hWord,hG,hAr,hMarked,(List.cons.inj hFull).2⟩⟩
  · cases T with
    | nil =>
      simp only [List.reverse_nil,exitCarry] at hTr
    | cons x A =>
      have hx : x≤18 := hT x List.mem_cons_self
      have hA : bounded A := fun a ha => hT a (List.mem_cons_of_mem x ha)
      let s := exitCarry A.reverse 1
      have hs : s≤1 := exit_bound A.reverse 1 (by decide)
        (fun a ha => hA a (List.mem_reverse.mp ha))
      have hSource : (x+s)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,s] using hTr
      let g := (x+1)%10+(x+s)%10
      let G := N152CarrySeparation.NeutralRunInverse.aligned A ((x+1)/10) 1
      have hAlign :
          N152CarrySeparation.NeutralRunInverse.aligned (x::A) 1 1=g::G := by
        simp only [aligned_cons,g,G,s]
      have hg : g≤18 := hTImage g
        (by rw [hAlign]; exact List.mem_cons_self)
      have hG : bounded G := fun a ha => hTImage a
        (by rw [hAlign]; exact List.mem_cons_of_mem g ha)
      let u := exitCarry G.reverse 1
      have hu : u≤1 := exit_bound G.reverse 1 (by decide)
        (fun a ha => hG a (List.mem_reverse.mp ha))
      have hImagePort : (g+u)/10=1 := by
        simpa only [hAlign,List.reverse_cons,exit_append,exitCarry,u]
          using hTImageReverse
      have hHead : (g+1)%10=7 := by
        have hEq := congrArg (fun xs : List Nat => xs.headD 0) hMap
        simpa only [hAlign,padded_scan_cons,Nat.add_zero,List.headD_cons] using hEq
      have hg16 : g=16 := by omega
      have hx7 : x=7 := by dsimp [g] at hg16; omega
      have hsOne : s=1 := by dsimp [g] at hg16; omega
      have hAr : exitCarry A.reverse 1=1 := hsOne
      have hGWord : G=N152CarrySeparation.NeutralRunInverse.aligned A 0 1 := by
        dsimp [G]
        rw [hx7]
        rfl
      have hAImage : bounded
          (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) := by
        simpa only [hGWord] using hG
      have hMarked : Terminal16State (7::(A++[16,16])) 8 := by
        simpa only [hx7,List.cons_append] using hTTerminal
      have hPeel :
          ((g+1)%10)::paddedScan G ((g+1)/10) 1 ((g+u)%10) 4=7::12::R := by
        simpa only [hAlign,padded_scan_cons,Nat.add_zero,u] using hMap
      have hPad : (16+u)%10=6+u := by omega
      have hCutG : paddedScan G 1 1 (6+u) 4=12::R := by
        simpa only [hg16,Nat.reduceAdd,Nat.reduceDiv,hPad]
          using (List.cons.inj hPeel).2
      have hCut : paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 1 1
          (6+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4=
          12::R := by
        simpa only [u,hGWord] using hCutG
      have hWord : X=14::7::A := by simpa only [hx7] using hX
      exact ⟨A,hA,Or.inr ⟨hWord,hAImage,hAr,hMarked,hCut⟩⟩

#print axioms phase10_raw_twenty_six_seven_pairs
end B537Q9RawTwentySixSevenPairs
end UniformCapLeftTailDynamics
