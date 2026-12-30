import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Exact low0/high0/reflected0 positive-carry head bound for the
original outer1/pad0 scan. The complete source and image stay fixed.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace AlignedLowZeroPositiveScanHead

theorem aligned_low_zero_double_positive_scan_head_le_eight
    (X : List Nat) (t : Nat)
    (hX : bounded X) (hImage : bounded (aligned X 0 0))
    (hSourceReverse : exitCarry X.reverse 0=1)
    (hImageReverse : exitCarry (aligned X 0 0).reverse 0=1) :
    (paddedScan (aligned X 0 0) 1 0 0 t).headD 0≤8 := by
  cases X with
  | nil =>
    have hBad : (0:Nat)=1 := by
      simpa only [List.reverse_nil,exitCarry] using hSourceReverse
    omega
  | cons x F =>
    have hx : x≤18 := hX x List.mem_cons_self
    have hF : bounded F := fun a ha => hX a (List.mem_cons_of_mem x ha)
    let s := exitCarry F.reverse 0
    have hs : s≤1 := exit_bound F.reverse 0 (by decide)
      (fun a ha => hF a (List.mem_reverse.mp ha))
    have hSource : (x+s)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hSourceReverse
    let g := x%10+(x+s)%10
    let G := aligned F (x/10) 0
    have hForm : aligned (x::F) 0 0=g::G := by
      simp only [aligned_cons,Nat.add_zero,g,G,s]
    have hG : bounded G := fun a ha => hImage a
      (by rw [hForm]; exact List.mem_cons_of_mem g ha)
    let u := exitCarry G.reverse 0
    have hu : u≤1 := exit_bound G.reverse 0 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hImageCell : (g+u)/10=1 := by
      simpa only [hForm,List.reverse_cons,exit_append,exitCarry,u]
        using hImageReverse
    have hGDef : g=x%10+(x+s)%10 := rfl
    have hHead : (g+1)%10≤8 := by omega
    simpa only [hForm,padded_scan_cons,List.headD_cons,Nat.add_zero] using hHead

#print axioms aligned_low_zero_double_positive_scan_head_le_eight
end AlignedLowZeroPositiveScanHead
end UniformCapLeftTailDynamics
