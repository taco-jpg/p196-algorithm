import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Exact full-map obstruction with low inlet0, positive source reverse
carry and outer inlet1. A target b+10 would require aligned head18,
which is incompatible with the bounded positive-reverse source.
Both high/reflected inlets and the terminal coefficient remain explicit.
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
namespace LowZeroPositiveOuterTenExclusion

theorem low_zero_positive_source_outer_one_ten_impossible
    (X R : List Nat) (h j b t : Nat)
    (hh : h≤1) (hj : j≤1) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 h))
    (hReverse : exitCarry X.reverse h=1)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 h) 1 j
      (b+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 h).reverse j) t=
      (b+10)::R) : False := by
  cases X with
  | nil =>
    have hLength := congrArg List.length hMap
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hLength
    simp only [List.length_nil,List.length_cons] at hLength
    have hRLength : R.length=0 := by omega
    exact hR (List.length_eq_zero.mp hRLength)
  | cons x A =>
    have hx : x≤18 := hX x List.mem_cons_self
    have hA : bounded A := fun a ha => hX a (List.mem_cons_of_mem x ha)
    let s := exitCarry A.reverse h
    have hs : s≤1 := exit_bound A.reverse h hh
      (fun a ha => hA a (List.mem_reverse.mp ha))
    have hSource : (x+s)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    let g := x%10+(x+s)%10
    let G := N152CarrySeparation.NeutralRunInverse.aligned A (x/10) h
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (x::A) 0 h=g::G := by
      simp only [aligned_cons,Nat.add_zero,g,G,s]
    have hg : g≤18 := hImage g
      (by rw [hAlign]; exact List.mem_cons_self)
    have hG : bounded G := fun a ha => hImage a
      (by rw [hAlign]; exact List.mem_cons_of_mem g ha)
    let u := exitCarry G.reverse j
    have hu : u≤1 := exit_bound G.reverse j hj
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hHead : (g+1)%10+(b+(g+u)/10)=b+10 := by
      have hEq := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
        List.headD_cons,u] using hEq
    have hg18 : g=18 := by
      have cell (v w base : Nat) (hv : v≤18) (hw : w≤1)
          (hCell : (v+1)%10+(base+(v+w)/10)=base+10) : v=18 := by
        have hForward : (v+1)/10≤1 := by omega
        have hReflected : (v+w)/10≤1 := by omega
        omega
      exact cell g u b hg hu hHead
    dsimp only [g] at hg18
    have impossible (v w : Nat) (hv : v≤18) (hw : w≤1)
        (hCarry : (v+w)/10=1) (hCell : v%10+(v+w)%10=18) : False := by
      omega
    exact impossible x s hx hs hSource hg18

#print axioms low_zero_positive_source_outer_one_ten_impossible
end LowZeroPositiveOuterTenExclusion
end UniformCapLeftTailDynamics
