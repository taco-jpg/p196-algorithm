import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse

/-! Shared complete-prefix membership declarations, moved verbatim.
Both declarations retain their existing namespaces and public names.
No finite classification is imported here.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixteenTwentyFourHighSevenLateClassification

def inv (ys seed : List Nat) (l r p : Nat) : List (List Nat) :=
  prefixPreimages ys seed l 0 r 0 p ++
  prefixPreimages ys seed l 0 r 1 (p+1)

end PhaseSixteenTwentyFourHighSevenLateClassification
namespace PhaseSixteenTwentyFourBadSevenActualExclusion
open PhaseSixteenTwentyFourHighSevenLateClassification

theorem full_padded_prefix_mem
    (X seed ys Z : List Nat) (l h j r p t : Nat)
    (hX : bounded X)
    (hG : bounded (N152CarrySeparation.NeutralRunInverse.aligned X l h))
    (hl : l≤1) (hh : h≤1) (hj : j≤1)
    (hr : exitCarry X.reverse h=r) (hlen : ys.length≤X.length)
    (hseed : ∃ T, X=seed++T)
    (hmap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X l h) 0 j
      (p+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X l h).reverse j) t=
      ys++Z) :
    X.take ys.length∈inv ys seed l r p := by
  have hcover := prefix_preimages_cover X seed ys Z l h 0 j
    (p+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X l h).reverse j) t
    hX hG hl hh (by decide) hj hlen hseed hmap
  have hb : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X l h).reverse j≤1 :=
    exit_bound _ j hj (fun a ha => hG a (List.mem_reverse.mp ha))
  have hc : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X l h).reverse j=0 ∨
      exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X l h).reverse j=1 := by omega
  rcases hc with h0 | h1
  · apply List.mem_append_left
    simpa only [hr,h0,Nat.add_zero] using hcover
  · apply List.mem_append_right
    simpa only [hr,h1] using hcover

#print axioms full_padded_prefix_mem
end PhaseSixteenTwentyFourBadSevenActualExclusion
end UniformCapLeftTailDynamics
