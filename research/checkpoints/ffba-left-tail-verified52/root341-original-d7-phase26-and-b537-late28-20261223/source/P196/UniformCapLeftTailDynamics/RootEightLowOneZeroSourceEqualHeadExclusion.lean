import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Exact equal-head obstruction used by both remaining raw26 maps.
The source low inlet is1, its reverse exit is0, and the outer scan
inlet is0. Source and image reflected inlets remain independent.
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
namespace LowOneZeroSourceEqualHeadExclusion

theorem low_one_zero_source_equal_head_impossible
    (X R : List Nat) (high reflected base terminal : Nat)
    (hHigh : high≤1) (hReflected : reflected≤1)
    (hEnd : 0<terminal+reflected)
    (hX : bounded X)
    (hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 high))
    (hReverse : exitCarry X.reverse high=0)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 high) 0 reflected
      (base+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 high).reverse reflected)
      terminal=base::R) : False := by
  cases X with
  | nil =>
    have hHead := congrArg (fun xs : List Nat => xs.headD 0) hMap
    simp [N152CarrySeparation.NeutralRunInverse.aligned,paddedScan,digits,exitCarry]
      at hHead
    omega
  | cons x A =>
    have hA : bounded A := fun a ha => hX a (List.mem_cons_of_mem x ha)
    let s := exitCarry A.reverse high
    have hs : s≤1 := exit_bound A.reverse high hHigh
      (fun a ha => hA a (List.mem_reverse.mp ha))
    have hSource : (x+s)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    let g := (x+1)%10+(x+s)%10
    let G := N152CarrySeparation.NeutralRunInverse.aligned A ((x+1)/10) high
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (x::A) 1 high=g::G := by
      simp only [aligned_cons,g,G,s]
    have hg : g≤18 := hImage g
      (by rw [hAlign]; exact List.mem_cons_self)
    have hG : bounded G := fun a ha => hImage a
      (by rw [hAlign]; exact List.mem_cons_of_mem g ha)
    let u := exitCarry G.reverse reflected
    have hu : u≤1 := exit_bound G.reverse reflected hReflected
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hHead : g%10+(base+(g+u)/10)=base := by
      have hEq := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
        List.headD_cons,Nat.add_zero,u] using hEq
    have hgZero : g=0 := by omega
    dsimp [g] at hgZero
    omega

#print axioms low_one_zero_source_equal_head_impossible
end LowOneZeroSourceEqualHeadExclusion
end UniformCapLeftTailDynamics
