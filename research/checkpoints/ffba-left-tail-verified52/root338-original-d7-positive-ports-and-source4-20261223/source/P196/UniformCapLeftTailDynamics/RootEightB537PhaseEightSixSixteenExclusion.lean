import P196.UniformCapLeftTailDynamics.RootEightLowZeroPositiveOuterTenExclusion

/-! The exact phase8 positive-image/zero-source low1 map cannot have
target prefix[6,16] with a further literal target. The first source
is7 with a positive following reverse0 port; the generic low0
outer1 obstruction then applies with high0 and terminal8.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates LowZeroPositiveOuterTenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseEightSixSixteenExclusion

theorem phase8_low_one_positive_image_six_sixteen_impossible
    (X R : List Nat) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 0))
    (hReverse : exitCarry X.reverse 0=0)
    (hImageReverse : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 0).reverse 0=1)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 0) 0 0 0 8=6::16::R) :
    False := by
  cases X with
  | nil =>
    simp [N152CarrySeparation.NeutralRunInverse.aligned,exitCarry]
      at hImageReverse
  | cons x A =>
    have hA : bounded A := fun a ha => hX a (List.mem_cons_of_mem x ha)
    let s := exitCarry A.reverse 0
    have hs : s≤1 := exit_bound A.reverse 0 (by decide)
      (fun a ha => hA a (List.mem_reverse.mp ha))
    have hSource : (x+s)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    let g := (x+1)%10+(x+s)%10
    let G := N152CarrySeparation.NeutralRunInverse.aligned A ((x+1)/10) 0
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (x::A) 1 0=g::G := by
      simp only [aligned_cons,g,G,s]
    have hg : g≤18 := hImage g
      (by rw [hAlign]; exact List.mem_cons_self)
    have hG : bounded G := fun a ha => hImage a
      (by rw [hAlign]; exact List.mem_cons_of_mem g ha)
    let u := exitCarry G.reverse 0
    have hu : u≤1 := exit_bound G.reverse 0 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hImagePort : (g+u)/10=1 := by
      simpa only [hAlign,List.reverse_cons,exit_append,exitCarry,u]
        using hImageReverse
    have hHead : g%10=6 := by
      have hEq := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,Nat.add_zero,List.headD_cons] using hEq
    have hg16 : g=16 := by omega
    have hx7 : x=7 := by dsimp [g] at hg16; omega
    have hsOne : s=1 := by dsimp [g] at hg16; omega
    have hAr : exitCarry A.reverse 0=1 := hsOne
    have hGWord : G=N152CarrySeparation.NeutralRunInverse.aligned A 0 0 := by
      dsimp [G]
      rw [hx7]
      rfl
    have hAImage : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 0) := by
      simpa only [hGWord] using hG
    have hPeel :
        (g%10)::paddedScan G (g/10) 0 ((g+u)%10) 8=6::16::R := by
      simpa only [hAlign,padded_scan_cons,Nat.add_zero,u] using hMap
    have hPad : (16+u)%10=6+u := by omega
    have hCut : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 0) 1 0
        (6+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 0 0).reverse 0) 8=
        16::R := by
      simpa only [hg16,Nat.reduceDiv,hPad,u,hGWord]
        using (List.cons.inj hPeel).2
    exact low_zero_positive_source_outer_one_ten_impossible
      A R 0 0 6 8 (by decide) (by decide) hR hA hAImage hAr hCut

#print axioms phase8_low_one_positive_image_six_sixteen_impossible
end B537PhaseEightSixSixteenExclusion
end UniformCapLeftTailDynamics
