import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The retained phase8 y14 residual cannot emit the SAME next pair12,11.
Its source state keeps [10], and the output keeps [16].
The positive source and zero image reverse ports are independent.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseEightNineTwelveElevenExclusion

theorem phase8_state_nine_zero_image_twelve_eleven_impossible
    (X R : List Nat) (hX : bounded X)
    (hImage : bounded (aligned X 1 0))
    (hReverse : exitCarry X.reverse 0=1)
    (hImageReverse : exitCarry (aligned X 1 0).reverse 0=0)
    (hTerminal : Terminal16State (X++[10]) 9)
    (hMap : paddedScan (aligned X 1 0) 1 0 9 8=12::11::(R++[16])) :
    False := by
  have hStart : AlignedPaddedState X (12::11::(R++[16])) 1 0 0 10 8 1 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,9,by decide,by rw [hImageReverse],hMap⟩ }
  obtain ⟨x,T,s,k,hXWord,hx,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X (11::(R++[16])) 1 0 0 10 8 1 2
      hStart (by simp) (by decide) (by decide)
  have hCases : (x=10 ∧ s=1) ∨ (x=15 ∧ s=0) := by omega
  have hLow : (x+1)/10=1 := by omega
  have hT : bounded T := hAfter.source_bounded
  have hTReverseRaw : exitCarry T.reverse 0=s := hAfter.source_reverse
  let g := (x+1)%10+(x+s)%10
  let G := aligned T 1 0
  have hG : bounded G := hAfter.image_bounded
  have hAlign : aligned X 1 0=g::G := by
    simp only [hXWord,aligned_cons,hTReverseRaw,hLow,g,G]
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hImageCarry : (g+u)/10=0 := by
    simpa only [hAlign,List.reverse_cons,exit_append,exitCarry,u] using hImageReverse
  have hGValue : g=(x+1)%10+(x+s)%10 := rfl
  have hx10 : x=10 := by omega
  have hs1 : s=1 := by omega
  have hg2 : g=2 := by omega
  have hX10 : X=10::T := by simpa only [hx10] using hXWord
  have hTReverse : exitCarry T.reverse 0=1 := by
    simpa only [hs1] using hTReverseRaw
  have hTenState : Terminal16State (10::(T++[10])) 9 := by
    simpa only [hX10,List.cons_append] using hTerminal
  have hTState : Terminal16State (T++[10]) 1 :=
    terminal16_normal_step (T++[10]) 9 10 hTenState (by decide) (by decide)
  have hAlign2 : aligned X 1 0=2::G := by simpa only [hg2] using hAlign
  have hMod : (2+u)%10=2+u := by omega
  have hFull : 12::paddedScan G 0 0 (2+u) 8=12::11::(R++[16]) := by
    have hh := hMap
    rw [hAlign2] at hh
    simpa only [padded_scan_cons,u,hMod,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
  have hCut : paddedScan G 0 0 (2+u) 8=11::(R++[16]) :=
    (List.cons.inj hFull).2
  cases hTWord : T with
  | nil =>
      have hBad : (0 : Nat)=1 := by
        simpa only [hTWord,List.reverse_nil,exitCarry] using hTReverse
      omega
  | cons t A =>
      have ht : t≤11 := by
        have hh := (terminal16_head_bounds (T++[10]) 1 hTState).2
        simpa only [hTWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
      have hA : bounded A := fun z hz => hT z
        (by rw [hTWord]; exact List.mem_cons_of_mem t hz)
      let v := exitCarry A.reverse 0
      have hv : v≤1 := exit_bound A.reverse 0 (by decide)
        (fun z hz => hA z (List.mem_reverse.mp hz))
      have hSource : (t+v)/10=1 := by
        simpa only [hTWord,List.reverse_cons,exit_append,exitCarry,v] using hTReverse
      let a := (t+1)%10+(t+v)%10
      let B := aligned A ((t+1)/10) 0
      have hAlignT : G=a::B := by
        simp only [G,hTWord,aligned_cons,a,B,v]
      have hB : bounded B := fun z hz => hG z
        (by rw [hAlignT]; exact List.mem_cons_of_mem a hz)
      let w := exitCarry B.reverse 0
      have hw : w≤1 := exit_bound B.reverse 0 (by decide)
        (fun z hz => hB z (List.mem_reverse.mp hz))
      have hCons : paddedScan (a::B) 0 0
          (2+exitCarry (a::B).reverse 0) 8=11::(R++[16]) := by
        simpa only [u,hAlignT] using hCut
      have hHead : a%10+(2+(a+w)/10)=11 := by
        simpa only [padded_scan_cons,List.headD_cons,List.reverse_cons,
          exit_append,exitCarry,Nat.add_zero,w] using
          congrArg (fun S : List Nat => S.headD 0) hCons
      have hAValue : a=(t+1)%10+(t+v)%10 := rfl
      have haFour : a≤4 := by omega
      omega

#print axioms phase8_state_nine_zero_image_twelve_eleven_impossible
end B537PhaseEightNineTwelveElevenExclusion
end UniformCapLeftTailDynamics
