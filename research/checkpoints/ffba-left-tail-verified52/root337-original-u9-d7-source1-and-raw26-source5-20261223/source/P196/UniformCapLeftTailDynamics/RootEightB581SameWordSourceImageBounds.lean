import P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenB581SameWordEntrance
import Init.Data.List.Nat.TakeDrop

/-! Export the bounds already carried by the SAME original phase16/18 traces.
The nine-cell image suffix is a suffix of the SAME Q16 row. The original
B581 guard is unchanged, with no new length or physical-realization premise.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor
open PhaseSixteenEighteenB581ForwardSources PhaseFifteenB581SameWordEntrance
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581SameWordSourceImageBounds

structure B581WholeSourceImageBounds (Q : Nat → List Nat) (B : List Nat) : Prop where
  source_bounded : bounded B
  image_bounded : bounded (aligned B 1 1)
  row16 : Q 16=aligned B 1 1++[14]
  row16_bounded : bounded (Q 16)
  row16_factorization :
    Q 16=(aligned b581Prefix 1 (exitCarry (B.drop 9).reverse 1)++
      aligned (B.drop 9) 1 1)++[14]
  suffix_bounded : bounded (B.drop 9)
  image_suffix_bounded : bounded (aligned (B.drop 9) 1 1)
  row17_bounded : bounded (Q 17)
  row19_bounded : bounded (Q 19)

theorem closing_b581_whole_source_image_bounds
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix) :
    ClosingOpeningWholeState Q B n ∧ B581WholeSourceImageBounds Q B := by
  have hTrace : PhaseFifteenNineteenHeadTrace Q (Q 13) B :=
    (closing_b581_phase16_phase18_sources Q B n hWhole hB9).2.1
  have h16Trace : PhaseSixteenEighteenTrace Q B := hTrace.2.1
  have h18Trace := hTrace.2.2.1.1
  have hQ19 : bounded (Q 19) := h18Trace.2.2.1
  rcases h16Trace with ⟨hB,_,_,_,_,hImage,h16,h17,hE,_⟩
  have hQ17 : bounded (Q 17) := by
    simpa only [h17] using hE
  have hQ16 : bounded (Q 16) := by
    intro x hx
    rw [h16] at hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hImage x hx
    · have hx14 : x=14 := by
        simpa only [List.mem_cons,List.not_mem_nil,or_false] using hx
      omega
  have hBWord : B=b581Prefix++B.drop 9 :=
    (List.take_append_drop 9 B).symm.trans
      (congrArg (fun P : List Nat => P++B.drop 9) hB9)
  have hForward : exitCarry b581Prefix 1=1 := by rfl
  have hImageSplit :
      aligned B 1 1=
        aligned b581Prefix 1 (exitCarry (B.drop 9).reverse 1)++
          aligned (B.drop 9) 1 1 :=
    (congrArg (fun P : List Nat => aligned P 1 1) hBWord).trans
      (by simpa only [hForward] using aligned_append b581Prefix (B.drop 9) 1 1)
  have h16Split :
      Q 16=(aligned b581Prefix 1 (exitCarry (B.drop 9).reverse 1)++
        aligned (B.drop 9) 1 1)++[14] :=
    h16.trans (congrArg (fun P : List Nat => P++[14]) hImageSplit)
  have hSuffix : bounded (B.drop 9) := by
    intro x hx
    apply hB x
    rw [←List.take_append_drop 9 B]
    exact List.mem_append.mpr (Or.inr hx)
  have hImageSuffix : bounded (aligned (B.drop 9) 1 1) := by
    intro x hx
    apply hQ16 x
    rw [h16Split]
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hx)))
  exact ⟨hWhole,
    { source_bounded := hB
      image_bounded := hImage
      row16 := h16
      row16_bounded := hQ16
      row16_factorization := h16Split
      suffix_bounded := hSuffix
      image_suffix_bounded := hImageSuffix
      row17_bounded := hQ17
      row19_bounded := hQ19 }⟩

#print axioms closing_b581_whole_source_image_bounds
end B581SameWordSourceImageBounds
end UniformCapLeftTailDynamics
