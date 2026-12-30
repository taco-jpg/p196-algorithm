import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! A positive source and image reverse port in terminal balance at
most3 restrict a nonempty low0 source to aligned head9. The exact
outer inlet1/pad0 therefore emits0. Arbitrary terminal suffixes and
either image reflected inlet are retained.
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
namespace TerminalSmallPositiveImageHead

theorem terminal_small_low_zero_positive_image_head
    (X P R : List Nat) (b j t y : Nat)
    (hXne : X≠[]) (hb : b≤3) (hj : j≤1)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hReverse : exitCarry X.reverse 1=1)
    (hImageReverse : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse j=1)
    (hTerminal : Terminal16State (X++P) b)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 1 j 0 t=y::R) :
    y=0 := by
  cases X with
  | nil => exact False.elim (hXne rfl)
  | cons x A =>
    have hUpper : x≤13 := by
      have hBound := (terminal16_head_bounds ((x::A)++P) b hTerminal).2
      have hBound' : x≤b+10 := by
        simpa only [List.cons_append,List.headD_cons] using hBound
      omega
    have hA : bounded A := fun a ha => hX a (List.mem_cons_of_mem x ha)
    let s := exitCarry A.reverse 1
    have hs : s≤1 := exit_bound A.reverse 1 (by decide)
      (fun a ha => hA a (List.mem_reverse.mp ha))
    have hSource : (x+s)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    let g := x%10+(x+s)%10
    let G := N152CarrySeparation.NeutralRunInverse.aligned A (x/10) 1
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (x::A) 0 1=g::G := by
      simp only [aligned_cons,Nat.add_zero,g,G,s]
    have hG : bounded G := fun a ha => hImage a
      (by rw [hAlign]; exact List.mem_cons_of_mem g ha)
    let u := exitCarry G.reverse j
    have hu : u≤1 := exit_bound G.reverse j hj
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hImagePort : (g+u)/10=1 := by
      simpa only [hAlign,List.reverse_cons,exit_append,exitCarry,u]
        using hImageReverse
    have hg9 : g=9 := by dsimp [g] at hImagePort ⊢; omega
    have hHead : (g+1)%10=y := by
      have hEq := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,Nat.add_zero,List.headD_cons] using hEq
    omega

#print axioms terminal_small_low_zero_positive_image_head
end TerminalSmallPositiveImageHead
end UniformCapLeftTailDynamics
