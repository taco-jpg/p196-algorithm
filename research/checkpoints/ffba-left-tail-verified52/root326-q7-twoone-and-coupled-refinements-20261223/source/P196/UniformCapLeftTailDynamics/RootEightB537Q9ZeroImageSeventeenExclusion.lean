import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The complete phase10 image-reverse port excludes raw3 source sixth4.
The SAME source suffix, terminal [16,16], and complete output remain.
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
namespace B537Q9ZeroImageSeventeenExclusion

theorem terminal_zero_zero_image_seventeen_impossible
    (X R : List Nat) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hImageReverse : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 1=0)
    (hTerminal : Terminal16State (X++[16,16]) 0)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 0 1 9 4=
      17::12::11::R) : False := by
  cases X with
  | nil =>
    have hHead := congrArg (fun xs : List Nat => xs.headD 0) hMap
    simp [N152CarrySeparation.NeutralRunInverse.aligned,paddedScan,digits,exitCarry]
      at hHead
  | cons x A =>
    have hA : bounded A := fun a ha => hX a (List.mem_cons_of_mem x ha)
    let s := exitCarry A.reverse 1
    have hs : s≤1 := exit_bound A.reverse 1 (by decide)
      (fun a ha => hA a (List.mem_reverse.mp ha))
    have hSource : (x+s)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    have hx9 : x≤9 := by omega
    have hLow : (x+0)/10=0 := by omega
    have hmLow : (x+0)%10=x := by omega
    have hmReverse : (x+s)%10=x+s := by omega
    let g := 2*x+s
    let G := N152CarrySeparation.NeutralRunInverse.aligned A 0 1
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (x::A) 0 1=g::G := by
      rw [aligned_cons]
      change ((x+0)%10+(x+s)%10)::
        N152CarrySeparation.NeutralRunInverse.aligned A ((x+0)/10) 1=g::G
      rw [hLow,hmLow,hmReverse]
      congr 1
      dsimp [g]
      omega
    have hG : bounded G := fun a ha => hImage a
      (by rw [hAlign]; exact List.mem_cons_of_mem g ha)
    let u := exitCarry G.reverse 1
    have hu : u≤1 := exit_bound G.reverse 1 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hImagePort : (g+u)/10=0 := by
      simpa only [hAlign,List.reverse_cons,exit_append,exitCarry,u]
        using hImageReverse
    have hHead : g%10+9=17 := by
      have hEq := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,List.headD_cons,Nat.add_zero] using hEq
    have hg8 : g=8 := by omega
    have hx4 : x=4 := by dsimp [g] at hg8; omega
    have hs0 : s=0 := by dsimp [g] at hg8; omega
    have hAr : exitCarry A.reverse 1=0 := hs0
    have hMod : (8+exitCarry G.reverse 1)%10=8+exitCarry G.reverse 1 := by
      change (8+u)%10=8+u
      omega
    have hCut :
        17::paddedScan G 0 1 (8+exitCarry G.reverse 1) 4=17::12::11::R := by
      simpa only [hAlign,hg8,padded_scan_cons,hMod,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    have hFour : Terminal16State (4::(A++[16,16])) 0 := by
      simpa only [hx4,List.cons_append] using hTerminal
    have hATerminal : Terminal16State (A++[16,16]) 4 :=
      terminal16_normal_step (A++[16,16]) 0 4 hFour (by decide) (by decide)
    have hAState : AlignedPaddedState A (12::11::R) 0 1 1 8 4 0 :=
      { source_bounded := hA
        image_bounded := hG
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hAr
        source_reverse_bit := by decide
        scan := ⟨0,8+exitCarry G.reverse 1,by decide,by omega,
          (List.cons.inj hCut).2⟩ }
    obtain ⟨b,U,s2,k2,hShape2,_,hs2,hk2,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step A (11::R) 0 1 1 8 4 0 4
        hAState (by intro hz; cases hz) (by decide) (by decide)
    have hLower : 4≤b+1 := by
      have hBound := (terminal16_head_bounds (A++[16,16]) 4 hATerminal).1
      simpa only [hShape2,List.cons_append,List.headD_cons] using hBound
    have hb6 : b=6 := by omega
    have hs2One : s2=1 := by omega
    have hSix : Terminal16State (6::(U++[16,16])) 4 := by
      simpa only [hShape2,hb6,List.cons_append] using hATerminal
    have hUTerminal : Terminal16State (U++[16,16]) 2 :=
      terminal16_normal_step (U++[16,16]) 4 6 hSix (by decide) (by decide)
    have hUState : AlignedPaddedState U (11::R) 0 1 1 4 4 1 := by
      simpa only [hs2One] using hAfter2
    obtain ⟨c,V,s3,k3,hShape3,_,hs3,_,hCell3,_⟩ :=
      aligned_padded_normal_step U R 0 1 1 4 4 1 7
        hUState hR (by decide) (by decide)
    have hc12 : c≤12 := by
      have hBound := (terminal16_head_bounds (U++[16,16]) 2 hUTerminal).2
      simpa only [hShape3,List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
    omega

#print axioms terminal_zero_zero_image_seventeen_impossible
end B537Q9ZeroImageSeventeenExclusion
end UniformCapLeftTailDynamics
