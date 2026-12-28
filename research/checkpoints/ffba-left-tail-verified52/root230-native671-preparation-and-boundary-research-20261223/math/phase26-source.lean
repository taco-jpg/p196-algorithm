import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse

/-! A four-cell obstruction for the complete phase26-shaped map.
The source and its aligned image are bounded, and the source has reverse
exit0 at inlet0. The literal terminal16 is retained, so the selected prefix
lies entirely inside the source length. This excludes the one particular
phase28 predecessor used by the augmented high-c3 compatibility witness;
it does not exclude other phase28 predecessors or a whole physical branch.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentySixOneOneElevenZeroObstruction

theorem phase26_one_one_eleven_zero_prefix_empty
    (s : Nat) (hs : s≤1) :
    prefixPreimages [1,1,11,0] [] 0 0 0 s 0=[] := by
  have hCases : s=0 ∨ s=1 := by omega
  rcases hCases with rfl | rfl <;> decide

theorem phase26_one_one_eleven_zero_impossible
    (X R : List Nat)
    (hX : bounded X)
    (hG : bounded (aligned X 0 0))
    (hXr : exitCarry X.reverse 0=0)
    (hMap : paddedScan (aligned X 0 0) 0 0 0 8=
      (1::1::11::0::R)++[16]) : False := by
  have hLength : ([1,1,11,0] : List Nat).length≤X.length := by
    have hEq := congrArg List.length hMap
    rw [padded_scan_length,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hEq
    simp only [List.length_append,List.length_cons,List.length_nil] at hEq
    simp only [List.length_cons,List.length_nil]
    omega
  have hReverse :
      exitCarry (aligned X 0 0).reverse 0≤1 :=
    exit_bound (aligned X 0 0).reverse 0 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
  have hCover := prefix_preimages_cover
    X [] [1,1,11,0] (R++[16]) 0 0 0 0 0 8
    hX hG (by decide) (by decide) (by decide) (by decide)
    hLength ⟨X,by simp only [List.nil_append]⟩
    (by simpa only [List.cons_append,List.nil_append] using hMap)
  have hEmpty := phase26_one_one_eleven_zero_prefix_empty
    (exitCarry (aligned X 0 0).reverse 0) hReverse
  simpa only [hXr,hEmpty,List.not_mem_nil] using hCover

/-- Only this exact selected phase28 predecessor is excluded from the
preceding complete phase26 map. Its other phase28 preimages are not covered
by this concrete corollary. -/
theorem augmented_high_three_selected_predecessor_impossible
    (X : List Nat)
    (hX : bounded X)
    (hG : bounded (aligned X 0 0))
    (hXr : exitCarry X.reverse 0=0)
    (hMap : paddedScan (aligned X 0 0) 0 0 0 8=
      ([1,1,11,0,11,11,1,9,6,4,12,16,16] : List Nat)++[16]) :
    False := by
  exact phase26_one_one_eleven_zero_impossible X
    [11,11,1,9,6,4,12,16,16] hX hG hXr hMap

#print axioms phase26_one_one_eleven_zero_prefix_empty
#print axioms phase26_one_one_eleven_zero_impossible
#print axioms augmented_high_three_selected_predecessor_impossible
end PhaseTwentySixOneOneElevenZeroObstruction
end UniformCapLeftTailDynamics
