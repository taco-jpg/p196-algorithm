import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The complete low1/source-zero/image-positive map at a target1..8.
Its exceptional balance is handled directly: aligned head is y+10,
the source head is at most8, and the next complete map has low0,
outer1 and pad y plus its own reflected-zero carry.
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
namespace LowOneZeroSourcePositiveImageStep

theorem low_one_zero_source_positive_image_step
    (X R : List Nat) (h t y : Nat) (hh : h≤1) (hy1 : 1≤y) (hy8 : y≤8)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 h))
    (hReverse : exitCarry X.reverse h=0)
    (hImageReverse : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 h).reverse 0=1)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 h) 0 0 0 t=y::R) :
    ∃ x A s, X=x::A ∧ x≤8 ∧ s≤1 ∧ bounded A ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 h) ∧
      exitCarry A.reverse h=s ∧ 2*x+s=y+9 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 0 h) 1 0
        (y+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 0 h).reverse 0) t=R := by
  cases X with
  | nil =>
    simp [N152CarrySeparation.NeutralRunInverse.aligned,exitCarry]
      at hImageReverse
  | cons x A =>
    have hA : bounded A := fun a ha => hX a (List.mem_cons_of_mem x ha)
    let s := exitCarry A.reverse h
    have hs : s≤1 := exit_bound A.reverse h hh
      (fun a ha => hA a (List.mem_reverse.mp ha))
    have hSource : (x+s)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    let g := (x+1)%10+(x+s)%10
    let G := N152CarrySeparation.NeutralRunInverse.aligned A ((x+1)/10) h
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (x::A) 1 h=g::G := by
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
    have hHead : g%10=y := by
      have hEq := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,Nat.add_zero,List.headD_cons] using hEq
    have hgValue : g=y+10 := by omega
    have hx8 : x≤8 := by dsimp [g] at hgValue; omega
    have hCell : 2*x+s=y+9 := by dsimp [g] at hgValue; omega
    have hLow : (x+1)/10=0 := by omega
    have hGWord : G=N152CarrySeparation.NeutralRunInverse.aligned A 0 h := by
      dsimp [G]
      rw [hLow]
    have hAImage : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 h) := by
      simpa only [hGWord] using hG
    have hPeel :
        (g%10)::paddedScan G (g/10) 0 ((g+u)%10) t=y::R := by
      simpa only [hAlign,padded_scan_cons,Nat.add_zero,u] using hMap
    have hInlet : g/10=1 := by omega
    have hPad : (g+u)%10=y+u := by omega
    have hCut : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 h) 1 0
        (y+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 0 h).reverse 0) t=R := by
      simpa only [hInlet,hPad,u,hGWord] using (List.cons.inj hPeel).2
    exact ⟨x,A,s,rfl,hx8,hs,hA,hAImage,rfl,hCell,hCut⟩

#print axioms low_one_zero_source_positive_image_step
end LowOneZeroSourcePositiveImageStep
end UniformCapLeftTailDynamics
