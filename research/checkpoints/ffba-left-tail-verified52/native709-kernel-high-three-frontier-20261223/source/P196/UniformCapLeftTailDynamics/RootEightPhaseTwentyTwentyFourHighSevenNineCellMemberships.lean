import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyFourBadSevenActualExclusion

/-! Nine-cell memberships from the SAME complete phase20/22/24 maps.
The saved finite DAG uses the literal one-cell seeds [13], [7], [7].
Known longer prefixes remain separate equality guards; no inverse search
or finite certificate is evaluated by this bridge. The original maps and
their terminal16/4 boundaries are returned unchanged.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyFourBadSevenActualExclusion
open PhaseSixteenTwentyFourHighSevenLateClassification
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwentyFourHighSevenNineCellMemberships

abbrev SameNineMemberships (S A P ys : List Nat) : Prop :=
  P.take 9∈inv ys [7] 1 0 1 ∧
    A.take 9∈inv (10::(P.take 9).take 8) [7] 0 0 4 ∧
    S.take 9∈inv (A.take 9) [13] 1 1 0

theorem complete_phase20_phase22_phase24_nine_memberships
    (S A P ys V : List Nat) (hys : ys.length=9)
    (hS : bounded S) (hA : bounded A) (hP : bounded P)
    (hGS : bounded (N152CarrySeparation.NeutralRunInverse.aligned S 1 0))
    (hGA : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1))
    (hGP : bounded (N152CarrySeparation.NeutralRunInverse.aligned P 1 1))
    (hSr : exitCarry S.reverse 0=1)
    (hAr : exitCarry A.reverse 1=0)
    (hPr : exitCarry P.reverse 1=0)
    (hSeedS : ∃ T, S=[13]++T)
    (hSeedA : ∃ T, A=[7]++T)
    (hSeedP : ∃ T, P=[7]++T)
    (h20 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0
      (0+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8=
      A++[16])
    (h22 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 0 1
      (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4=
      10::P)
    (h24 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned P 1 1) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0) 2=
      (ys++V)++[4]) :
    (paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0
      (0+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8=
      A++[16]) ∧
    (paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 0 1
      (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4=
      10::P) ∧
    (paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned P 1 1) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0) 2=
      (ys++V)++[4]) ∧
    9≤S.length ∧ 9≤A.length ∧ 9≤P.length ∧
    SameNineMemberships S A P ys := by
  have h20len := congrArg List.length h20
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at h20len
  simp only [List.length_append,List.length_cons,List.length_nil] at h20len
  have h22len := congrArg List.length h22
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at h22len
  simp only [List.length_append,List.length_cons,List.length_nil] at h22len
  have h24len := congrArg List.length h24
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at h24len
  simp only [List.length_append,List.length_cons,List.length_nil,hys] at h24len
  have hP9 : 9≤P.length := by omega
  have hA9 : 9≤A.length := by omega
  have hS9 : 9≤S.length := by omega
  have hp8 : (P.take 8).length=8 := List.length_take_of_le (by omega)
  have ha9 : (A.take 9).length=9 := List.length_take_of_le hA9
  have hSinv : S.take 9∈inv (A.take 9) [13] 1 1 0 := by
    have hc : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0
        (0+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8=
        A.take 9++(A.drop 9++[16]) := by
      rw [h20,←List.append_assoc,List.take_append_drop]
    have hm := full_padded_prefix_mem S [13] (A.take 9) (A.drop 9++[16])
      1 0 0 1 0 8 hS hGS (by decide) (by decide) (by decide) hSr
      (by rw [ha9]; exact hS9) hSeedS hc
    simpa only [ha9] using hm
  have hAinv : A.take 9∈inv (10::(P.take 9).take 8) [7] 0 0 4 := by
    have hc : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 0 1
        (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4=
        (10::P.take 8)++P.drop 8 := by
      rw [h22,List.cons_append,List.take_append_drop]
    have hm := full_padded_prefix_mem A [7] (10::P.take 8) (P.drop 8)
      0 1 1 0 4 4 hA hGA (by decide) (by decide) (by decide) hAr
      (by simp only [List.length_cons,hp8]; exact hA9) hSeedA hc
    have hMin : min (8:Nat) 9=8 := by decide
    simpa only [List.length_cons,hp8,List.take_take,hMin] using hm
  have hPinv : P.take 9∈inv ys [7] 1 0 1 := by
    have hc : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned P 1 1) 0 0
        (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0) 2=
        ys++(V++[4]) := by
      simpa only [List.append_assoc] using h24
    have hm := full_padded_prefix_mem P [7] ys (V++[4])
      1 1 0 0 1 2 hP hGP (by decide) (by decide) (by decide) hPr
      (by rw [hys]; exact hP9) hSeedP hc
    simpa only [hys] using hm
  exact ⟨h20,h22,h24,hS9,hA9,hP9,hPinv,hAinv,hSinv⟩

theorem a14_prefix_guards_on_same_nine_cells
    (P A : List Nat)
    (hP4 : P.take 4=[7,3,3,6])
    (hA5 : A.take 5=[7,10,10,14,16]) :
    (P.take 9).take 4=[7,3,3,6] ∧
      (A.take 9).take 5=[7,10,10,14,16] := by
  have hMin4 : min (4:Nat) 9=4 := by decide
  have hMin5 : min (5:Nat) 9=5 := by decide
  constructor
  · simpa only [List.take_take,hMin4] using hP4
  · simpa only [List.take_take,hMin5] using hA5

#print axioms complete_phase20_phase22_phase24_nine_memberships
#print axioms a14_prefix_guards_on_same_nine_cells
end PhaseTwentyTwentyFourHighSevenNineCellMemberships
end UniformCapLeftTailDynamics
