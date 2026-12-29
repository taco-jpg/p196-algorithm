import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixRows
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourPrefix
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightPrefix

/-! The actual phase26 image-reverse guard sharpens the raw twenty-two
prefixes to seventeen. The four complete phase25--28 frame assumptions,
both terminal-bearing maps and all selected source words are retained.
The final theorem is an attachment for these four exact frames; it does
not manufacture a complete ReturningLeftCap orbit. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyFourPrefix PhaseTwentyEightPrefix
open PhaseTwentySixTwentyEightHighThreePrefixRows
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentySixTwentyEightHighThreeActualRows

def highThreePredecessorsHighAtPhase26One : List (List Nat) := [
  [5,11,10,10,11,5,16,8],
  [5,11,10,15,1,1,16,8],
  [5,11,10,15,1,6,6,9],
  [5,11,10,15,5,11,11,9],
  [5,11,10,15,5,11,11,8],
  [5,11,15,5,6,6,6,9]]

theorem phase26_one_high_three_high_rows_check :
    (highThreePredecessorsHigh.filter
      (fun ys => decide (prefixPreimages ys [] 0 0 0 1 0≠[]))).all
        (fun ys => decide (ys∈highThreePredecessorsHighAtPhase26One))=true := by
  decide

theorem complete_phase26_one_phase28_high_three_prefix_rows
    (X T R : List Nat)
    (hX : bounded X) (hT : bounded T)
    (hGX : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 0))
    (hGT : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1))
    (hXr : exitCarry X.reverse 0=0)
    (hTr : exitCarry T.reverse 1=0)
    (hGXr : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0=1)
    (h26 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0) 0 0 0 8=
      T++[16])
    (h28 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 1
        (7+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1) 4=
      (highThreeTargetPrefix++R)++[10]) :
    (paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0) 0 0 0 8=
      T++[16]) ∧
    (paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 1
        (7+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1) 4=
      (highThreeTargetPrefix++R)++[10]) ∧
    ((exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1=0 ∧
      T.take 8∈highThreePredecessorsLow) ∨
     (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1=1 ∧
      T.take 8∈highThreePredecessorsHighAtPhase26One)) := by
  obtain ⟨_,_,hRows⟩ := complete_phase26_phase28_high_three_prefix_rows
    X T R hX hT hGX hGT hXr hTr h26 h28
  refine ⟨h26,h28,?_⟩
  rcases hRows with hLow | hHigh
  · exact Or.inl hLow
  · refine Or.inr ⟨hHigh.1,?_⟩
    have hLengths : X.length=T.length := by
      have he := congrArg List.length h26
      rw [padded_scan_length,
        PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at he
      simp only [List.length_append,List.length_cons,List.length_nil] at he
      omega
    have hTakeLength : (T.take 8).length≤X.length := by
      have he := congrArg List.length (List.take_append_drop 8 T)
      simp only [List.length_append] at he
      omega
    have hCut : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 0) 0 0 0 8=
        T.take 8++(T.drop 8++[16]) := by
      rw [h26,←List.append_assoc,List.take_append_drop]
    have hCover := prefix_preimages_cover
      X [] (T.take 8) (T.drop 8++[16]) 0 0 0 0 0 8
      hX hGX (by decide) (by decide) (by decide) (by decide)
      hTakeLength ⟨X,by simp only [List.nil_append]⟩ hCut
    have hNonempty : prefixPreimages (T.take 8) [] 0 0 0 1 0≠[] := by
      intro he
      simpa only [hXr,hGXr,he,List.not_mem_nil] using hCover
    have hFilter :
        T.take 8∈highThreePredecessorsHigh.filter
          (fun ys => decide (prefixPreimages ys [] 0 0 0 1 0≠[])) :=
      List.mem_filter.mpr ⟨hHigh.2,decide_eq_true hNonempty⟩
    exact of_decide_eq_true
      ((List.all_eq_true.mp phase26_one_high_three_high_rows_check) _ hFilter)

/-- All four original Accept propositions remain first. The frame25 and
frame27 source ports, actual frame26 image guard and full26/28 maps are
selected from the same X,U,T,V before the seventeen-row restriction. -/
theorem phase25_to28_frames_high_three_prefix_rows
    (X U T V R : List Nat)
    (h25 : Accept (leftFrame (tableFrame 25) 0 4 8)
      (X++[4,4]) (U++[8,8]))
    (h26 : Accept (leftFrame (tableFrame 26) 0 8 16)
      (U++[8,8]) (T++[16,16]))
    (h27 : Accept (leftFrame (tableFrame 27) 1 7 14)
      (T++[16,16]) (V++[14,14]))
    (h28 : Accept (leftFrame (tableFrame 28) 1 5 10)
      (V++[14,14]) ((highThreeTargetPrefix++R)++[10,10])) :
    Accept (leftFrame (tableFrame 25) 0 4 8)
      (X++[4,4]) (U++[8,8]) ∧
    Accept (leftFrame (tableFrame 26) 0 8 16)
      (U++[8,8]) (T++[16,16]) ∧
    Accept (leftFrame (tableFrame 27) 1 7 14)
      (T++[16,16]) (V++[14,14]) ∧
    Accept (leftFrame (tableFrame 28) 1 5 10)
      (V++[14,14]) ((highThreeTargetPrefix++R)++[10,10]) ∧
    U=N152CarrySeparation.NeutralRunInverse.aligned X 0 0 ∧
    exitCarry X 0=0 ∧ exitCarry X.reverse 0=0 ∧
    phase26Prefix U=T++[16] ∧ exitCarry U.reverse 0=1 ∧
    V=N152CarrySeparation.NeutralRunInverse.aligned T 1 1 ∧
    exitCarry T 1=1 ∧ exitCarry T.reverse 1=0 ∧
    phase28Prefix V=(highThreeTargetPrefix++R)++[10] ∧
    ((exitCarry V.reverse 1=0 ∧ T.take 8∈highThreePredecessorsLow) ∨
     (exitCarry V.reverse 1=1 ∧
       T.take 8∈highThreePredecessorsHighAtPhase26One)) := by
  have hX : bounded X := fun a ha => h25.1 a (List.mem_append_left _ ha)
  have hU : bounded U := fun a ha => h26.1 a (List.mem_append_left _ ha)
  have hT : bounded T := fun a ha => h27.1 a (List.mem_append_left _ ha)
  have hV : bounded V := fun a ha => h28.1 a (List.mem_append_left _ ha)
  obtain ⟨hUword,hXf,hXr⟩ := phase25_four_prefix X U h25
  obtain ⟨h26map,hUr⟩ := phase26_eight_prefix U T h26
  obtain ⟨hVword,hTf,hTr⟩ := phase27_sixteen_prefix T V h27
  have h28map := phase28_fourteen_prefix V (highThreeTargetPrefix++R) h28
  have hGX : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 0) := by
    simpa only [hUword] using hU
  have hGT : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) := by
    simpa only [hVword] using hV
  have hGXr : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0=1 := by
    simpa only [hUword] using hUr
  have h26raw : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0) 0 0 0 8=
      T++[16] := by
    simpa only [phase26Prefix,paddedScan,hUword] using h26map
  have h28raw : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 1
        (7+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1) 4=
      (highThreeTargetPrefix++R)++[10] := by
    simpa only [phase28Prefix,paddedScan,hVword] using h28map
  have hRows := (complete_phase26_one_phase28_high_three_prefix_rows
    X T R hX hT hGX hGT hXr hTr hGXr h26raw h28raw).2.2
  refine ⟨h25,h26,h27,h28,hUword,hXf,hXr,h26map,hUr,
    hVword,hTf,hTr,h28map,?_⟩
  simpa only [hVword] using hRows

#print axioms phase26_one_high_three_high_rows_check
#print axioms complete_phase26_one_phase28_high_three_prefix_rows
#print axioms phase25_to28_frames_high_three_prefix_rows
end PhaseTwentySixTwentyEightHighThreeActualRows
end UniformCapLeftTailDynamics
