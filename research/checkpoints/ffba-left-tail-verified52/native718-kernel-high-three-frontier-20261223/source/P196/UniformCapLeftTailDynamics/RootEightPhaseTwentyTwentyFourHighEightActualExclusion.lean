import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighEightActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourHighEightInverseCertificate

/-! The two same-word high-eight rows are incompatible with the complete
phase20/22/24 maps. Prefix membership uses the existing coverage theorem;
the separate Root certificate is consumed only at its public endpoint.
All three source prefixes have length nine. The whole actual parent and
the exact four remaining complete-word alternatives are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyFourTwentyEightHeadSevenRemaining
open PhaseTwentySixTwentyEightHighEightSuffix
open PhaseTwentySixTwentyEightHighEightActual
open PhaseTwentyTwentyFourHighEightInverseCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwentyFourHighEightActualExclusion

theorem complete_phase20_to24_high_eight_impossible
    (S A P V : List Nat) (z w : Nat)
    (hCases : (z=1 ∧ (w=3 ∨ w=4 ∨ w=8 ∨ w=9)) ∨
      (z=5 ∧ (w=13 ∨ w=14 ∨ w=18)))
    (hS : bounded S) (hA : bounded A) (hP : bounded P)
    (hGS : bounded (N152CarrySeparation.NeutralRunInverse.aligned S 1 0))
    (hGA : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1))
    (hGP : bounded (N152CarrySeparation.NeutralRunInverse.aligned P 1 1))
    (hSr : exitCarry S.reverse 0=1)
    (hAr : exitCarry A.reverse 1=0)
    (hPr : exitCarry P.reverse 1=0)
    (hSeedS : ∃ T, S=13::T)
    (hSeedA : ∃ T, A=7::T)
    (hSeedP : ∃ T, P=7::T)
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
      ([7,12,12,9,7,7,3,z,w]++V)++[4]) :
    False := by
  have h20len := congrArg List.length h20
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at h20len
  simp only [List.length_append,List.length_cons,List.length_nil] at h20len
  have h22len := congrArg List.length h22
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at h22len
  simp only [List.length_cons] at h22len
  have h24len := congrArg List.length h24
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at h24len
  simp only [List.length_append,List.length_cons,List.length_nil] at h24len
  have hP9 : 9≤P.length := by omega
  have hA9 : 9≤A.length := by omega
  have hS9 : 9≤S.length := by omega
  have hp8 : (P.take 8).length=8 := List.length_take_of_le (by omega)
  have ha9 : (A.take 9).length=9 := List.length_take_of_le hA9
  have hPinv : P.take 9∈inv [7,12,12,9,7,7,3,z,w] [7] 1 0 1 := by
    have hc : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned P 1 1) 0 0
        (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0) 2=
        [7,12,12,9,7,7,3,z,w]++(V++[4]) := by
      simpa only [List.append_assoc] using h24
    have hm := PhaseTwentyTwentyFourHighNineActualExclusion.high_nine_padded_prefix_mem P [7] [7,12,12,9,7,7,3,z,w] (V++[4])
      1 1 0 0 1 2 hP hGP (by decide) (by decide) (by decide) hPr hP9 hSeedP hc
    simpa only [List.length_cons,List.length_nil,
      PhaseTwentyTwentyFourHighEightInverseCertificate.inv,
      PhaseTwentyTwentyFourHighNineInverseCertificate.inv] using hm
  have hAinv : A.take 9∈inv (10::(P.take 9).take 8) [7] 0 0 4 := by
    have hc : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 0 1
        (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4=
        (10::P.take 8)++P.drop 8 := by
      rw [h22,List.cons_append,List.take_append_drop]
    have hm := PhaseTwentyTwentyFourHighNineActualExclusion.high_nine_padded_prefix_mem A [7] (10::P.take 8) (P.drop 8)
      0 1 1 0 4 4 hA hGA (by decide) (by decide) (by decide) hAr
      (by simp only [List.length_cons,hp8]; exact hA9) hSeedA hc
    have hmin : min (8 : Nat) 9=8 := by decide
    simpa only [List.length_cons,hp8,List.take_take,hmin,
      PhaseTwentyTwentyFourHighEightInverseCertificate.inv,
      PhaseTwentyTwentyFourHighNineInverseCertificate.inv] using hm
  have hSinv : S.take 9∈inv (A.take 9) [13] 1 1 0 := by
    have hc : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0
        (0+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8=
        A.take 9++(A.drop 9++[16]) := by
      rw [h20,←List.append_assoc,List.take_append_drop]
    have hm := PhaseTwentyTwentyFourHighNineActualExclusion.high_nine_padded_prefix_mem
      S [13] (A.take 9) (A.drop 9++[16])
      1 0 0 1 0 8 hS hGS (by decide) (by decide) (by decide) hSr
      (by rw [ha9]; exact hS9) hSeedS hc
    simpa only [ha9,
      PhaseTwentyTwentyFourHighEightInverseCertificate.inv,
      PhaseTwentyTwentyFourHighNineInverseCertificate.inv] using hm
  have hEmpty := of_decide_eq_true
    ((List.all_eq_true.mp
      ((List.all_eq_true.mp (high_eight_inverse_certificate z w hCases))
        (P.take 9) hPinv)) (A.take 9) hAinv)
  simpa only [hEmpty,List.not_mem_nil] using hSinv


abbrev HighEightSuffixWholeResult (Q : Nat → List Nat) (R : List Nat) : Prop :=
  HighEightWholeParent Q R ∧
      ∀ z : Nat, (z=1 ∨ z=5) →
        (Q 25).take 8=[7,12,12,9,7,7,3,z] →
        (Q 27).take 8=[5,11,10,15,5,11,11,8] →
        ∃ W Y, W=(Q 25).drop 8 ∧ Y=(Q 27).drop 8 ∧
          Q 25=[7,12,12,9,7,7,3,z]++W ∧
          Q 27=[5,11,10,15,5,11,11,8]++Y ∧
          bounded W ∧ bounded Y ∧
          bounded (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) ∧
          bounded (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1) ∧
          exitCarry W 0=0 ∧ exitCarry Y 0=1 ∧
          W.length=Y.length ∧ Y.length=R.length ∧
          HighEightCompleteSuffix W Y R z

abbrev HighEightExclusionWholeResult (Q : Nat → List Nat) (R : List Nat) : Prop :=
  HighEightSuffixWholeResult Q R ∧
    ∀ z : Nat, (z=1 ∨ z=5) →
      (Q 25).take 8=[7,12,12,9,7,7,3,z] →
      (Q 27).take 8≠[5,11,10,15,5,11,11,8]

theorem returning_head_seven_no_high_eight_rows
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (h29 : Q 29=highThreeTargetPrefix++R)
    (h7 : (Q 23).headD 0=7) :
    HighEightExclusionWholeResult Q R := by
  have hPrior : HighEightSuffixWholeResult Q R :=
    returning_head_seven_high_eight_same_suffix Q h R h29 h7
  refine ⟨hPrior,?_⟩
  intro z hz h25take h27take
  obtain ⟨W,Y,_,_,h25word,_,hW,_,hWN,_,_,_,_,_,hRaw⟩ :=
    hPrior.2 z hz h25take h27take
  rcases hRaw with ⟨_,_,_,hWne,_,_,_,_,_,_,hHeads⟩
  have hActual := hPrior.1.1.1.1
  have hWhole := hActual.1
  have hEarly := hWhole.1.1
  have h19 : (Q 19).headD 0=13 := hEarly.2.2.1
  have h21 : (Q 21).headD 0=7 := hEarly.2.2.2.2
  have hEarlier := hEarly.2.1.2.1
  rcases hEarlier with ⟨hGS,_,hA,_,h22word,_,_,hGA,_,_,_⟩
  have h23 := hWhole.1.2.1
  rcases h23 with ⟨hP,_,_,_,_,h24word,hGP,_,_⟩
  have hS : bounded (Q 19) := by
    have hStep := h 19 (by decide)
    have hBound := hStep.1
    intro x hx
    exact hBound x (List.mem_append_left _ hx)
  have hGAraw : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1) := by
    simpa only [h22word] using hGA
  have hGPraw : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) := by
    simpa only [h24word] using hGP
  have seed_of_positive_head (X : List Nat) (a : Nat)
      (ha : 0<a) (hHead : X.headD 0=a) : ∃ T, X=a::T := by
    cases X with
    | nil =>
      have hzero : (0 : Nat)=a := hHead
      omega
    | cons x T =>
      have hxa : x=a := hHead
      exact ⟨T,by rw [hxa]⟩
  have hSeedS : ∃ T, Q 19=13::T :=
    seed_of_positive_head (Q 19) 13 (by decide) h19
  have hSeedA : ∃ T, Q 21=7::T :=
    seed_of_positive_head (Q 21) 7 (by decide) h21
  have hSeedP : ∃ T, Q 23=7::T :=
    seed_of_positive_head (Q 23) 7 (by decide) h7
  obtain ⟨d,V0,_,h25old,hSr,hAr,hPr,h20,h22,h24,_,_⟩ := hActual.2.2.2
  have h24Q : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) 0 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1).reverse 0) 2=
      Q 25++[4] := by
    simpa only [h25old] using h24
  cases W with
  | nil => exact hWne rfl
  | cons w V =>
    have hCases : (z=1 ∧ (w=3 ∨ w=4 ∨ w=8 ∨ w=9)) ∨
        (z=5 ∧ (w=13 ∨ w=14 ∨ w=18)) := by
      rcases hHeads with ⟨hz1,hw⟩|⟨hz5,hw,_⟩
      · exact Or.inl ⟨hz1,hw⟩
      · exact Or.inr ⟨hz5,hw⟩
    have h24nine : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) 0 0
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1).reverse 0) 2=
        ([7,12,12,9,7,7,3,z,w]++V)++[4] := by
      simpa only [h25word,List.cons_append,List.nil_append] using h24Q
    exact complete_phase20_to24_high_eight_impossible
      (Q 19) (Q 21) (Q 23) V z w hCases hS hA hP hGS hGAraw hGPraw
      hSr hAr hPr hSeedS hSeedA hSeedP
      (by simpa only [Nat.zero_add] using h20) h22 h24nine

abbrev RemainingFourHeadSevenWords (X T W Y : List Nat) : Prop :=
  T=[5,11,10,15,1,6,6,9]++Y ∧
    (X=[7,12,12,9,5,2,1,3]++W ∨
     X=[7,12,12,9,5,2,1,8]++W ∨
     X=[7,12,12,9,5,2,5,13]++W ∨
     X=[7,12,12,9,5,6,11,7]++W)

theorem returning_head_seven_four_complete_words
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (h29 : Q 29=highThreeTargetPrefix++R)
    (h7 : (Q 23).headD 0=7) :
    HighEightExclusionWholeResult Q R ∧
      ∃ W Y, W=(Q 25).drop 8 ∧ Y=(Q 27).drop 8 ∧
        bounded W ∧ bounded Y ∧
        RemainingFourHeadSevenWords (Q 25) (Q 27) W Y ∧
        Q 26=N152CarrySeparation.NeutralRunInverse.aligned (Q 25) 0 0 ∧
        bounded (Q 26) ∧
        Q 28=N152CarrySeparation.NeutralRunInverse.aligned (Q 27) 1 1 ∧
        bounded (Q 28) ∧
        exitCarry (Q 25) 0=0 ∧ exitCarry (Q 25).reverse 0=0 ∧
        exitCarry (Q 26).reverse 0=1 ∧
        exitCarry (Q 27) 1=1 ∧ exitCarry (Q 27).reverse 1=0 ∧
        exitCarry (Q 28).reverse 1=1 ∧
        (paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 25) 0 0) 0 0 0 8=
          Q 27++[16]) ∧
        (paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 27) 1 1) 0 1
          (7+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned (Q 27) 1 1).reverse 1) 4=
          (highThreeTargetPrefix++R)++[10]) := by
  have hNo := returning_head_seven_no_high_eight_rows Q h R h29 h7
  obtain ⟨W,Y,hWdef,hYdef,hW,hY,hWords,h26,hG26,h28,hG28,
    hXf,hXr,hG26r,hTf,hTr,hG28r,hMap26,hMap28⟩ := hNo.1.1.2
  have hFour : RemainingFourHeadSevenWords (Q 25) (Q 27) W Y := by
    rcases hWords with hLow|⟨hT,hX⟩
    · exact hLow
    · have hTtake : (Q 27).take 8=[5,11,10,15,5,11,11,8] :=
        congrArg (fun Z : List Nat => Z.take 8) hT
      rcases hX with hX1|hX5
      · have hXtake : (Q 25).take 8=[7,12,12,9,7,7,3,1] :=
          congrArg (fun Z : List Nat => Z.take 8) hX1
        exact False.elim (hNo.2 1 (Or.inl rfl) hXtake hTtake)
      · have hXtake : (Q 25).take 8=[7,12,12,9,7,7,3,5] :=
          congrArg (fun Z : List Nat => Z.take 8) hX5
        exact False.elim (hNo.2 5 (Or.inr rfl) hXtake hTtake)
  exact ⟨hNo,W,Y,hWdef,hYdef,hW,hY,hFour,h26,hG26,h28,hG28,
    hXf,hXr,hG26r,hTf,hTr,hG28r,hMap26,hMap28⟩

#print axioms complete_phase20_to24_high_eight_impossible
#print axioms returning_head_seven_no_high_eight_rows
#print axioms returning_head_seven_four_complete_words
end PhaseTwentyTwentyFourHighEightActualExclusion
end UniformCapLeftTailDynamics
