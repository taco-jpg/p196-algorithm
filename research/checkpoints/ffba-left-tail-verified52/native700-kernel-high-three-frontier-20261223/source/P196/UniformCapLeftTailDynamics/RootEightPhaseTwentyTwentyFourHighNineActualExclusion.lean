import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourHighNineInverseCertificate
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighNineActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighNineSourceHeads

/-! The same complete phase20/22/24 maps cannot realize the nine-cell
high-nine source-head rows. All three source-length guards follow from
the complete maps. The entire actual high-nine suffix parent is retained.
The finite certificate is a separate supplier; no new enumeration occurs here.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyTwentyFourHighSevenActual
open PhaseTwentySixTwentyEightHighNineActual
open PhaseTwentySixTwentyEightHighNineSourceHeads
open PhaseTwentyTwentyFourHighNineInverseCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwentyFourHighNineActualExclusion

theorem high_nine_padded_prefix_mem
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

theorem complete_phase20_to24_high_nine_impossible
    (S A P V : List Nat) (z w : Nat)
    (hCases : (z=1 ∧ (w=10 ∨ w=13 ∨ w=15 ∨ w=17)) ∨
      (z=6 ∧ (w=0 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=7)))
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
  have ha6 : (A.take 6).length=6 := List.length_take_of_le (by omega)
  have hPinv : P.take 9∈inv [7,12,12,9,7,7,3,z,w] [7] 1 0 1 := by
    have hc : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned P 1 1) 0 0
        (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0) 2=
        [7,12,12,9,7,7,3,z,w]++(V++[4]) := by
      simpa only [List.append_assoc] using h24
    have hm := high_nine_padded_prefix_mem P [7] [7,12,12,9,7,7,3,z,w] (V++[4])
      1 1 0 0 1 2 hP hGP (by decide) (by decide) (by decide) hPr hP9 hSeedP hc
    simpa only [List.length_cons,List.length_nil] using hm
  have hAinv : A.take 9∈inv (10::(P.take 9).take 8) [7] 0 0 4 := by
    have hc : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 0 1
        (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4=
        (10::P.take 8)++P.drop 8 := by
      rw [h22,List.cons_append,List.take_append_drop]
    have hm := high_nine_padded_prefix_mem A [7] (10::P.take 8) (P.drop 8)
      0 1 1 0 4 4 hA hGA (by decide) (by decide) (by decide) hAr
      (by simp only [List.length_cons,hp8]; exact hA9) hSeedA hc
    have hmin : min (8 : Nat) 9=8 := by decide
    simpa only [List.length_cons,hp8,List.take_take,hmin] using hm
  have hSinv : S.take 6∈inv ((A.take 9).take 6) [13] 1 1 0 := by
    have hc : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0
        (0+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8=
        A.take 6++(A.drop 6++[16]) := by
      rw [h20,←List.append_assoc,List.take_append_drop]
    have hm := high_nine_padded_prefix_mem S [13] (A.take 6) (A.drop 6++[16])
      1 0 0 1 0 8 hS hGS (by decide) (by decide) (by decide) hSr
      (by rw [ha6]; omega) hSeedS hc
    have hmin : min (6 : Nat) 9=6 := by decide
    simpa only [ha6,List.take_take,hmin] using hm
  have hEmpty := of_decide_eq_true
    ((List.all_eq_true.mp
      ((List.all_eq_true.mp (high_nine_inverse_certificate z w hCases))
        (P.take 9) hPinv)) (A.take 9) hAinv)
  simpa only [hEmpty,List.not_mem_nil] using hSinv

abbrev HighNineSuffixWholeResult (Q : Nat → List Nat) (R : List Nat) : Prop :=
  HighNineActualParent Q R ∧
      ∀ z : Nat, (z=1 ∨ z=6) →
        (Q 25).take 8=[7,12,12,9,7,7,3,z] →
        (Q 27).take 8=[5,11,10,15,5,11,11,9] →
        ∃ W Y, W=(Q 25).drop 8 ∧ Y=(Q 27).drop 8 ∧
          Q 25=[7,12,12,9,7,7,3,z]++W ∧
          Q 27=[5,11,10,15,5,11,11,9]++Y ∧
          bounded W ∧ bounded Y ∧
          bounded (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) ∧
          bounded (N152CarrySeparation.NeutralRunInverse.aligned Y 1 1) ∧
          HighNineCompleteSuffix W Y R z ∧ 2≤Y.headD 0

theorem returning_high_three_head_seven_no_high_nine_rows
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (h29 : Q 29=highThreeTargetPrefix++R)
    (h7 : (Q 23).headD 0=7) :
    HighNineSuffixWholeResult Q R ∧
      ∀ z : Nat, (z=1 ∨ z=6) →
        (Q 25).take 8=[7,12,12,9,7,7,3,z] →
        (Q 27).take 8≠[5,11,10,15,5,11,11,9] := by
  have hPrior : HighNineSuffixWholeResult Q R :=
    returning_high_three_head_seven_high_nine_suffix Q h R h29 h7
  refine ⟨hPrior,?_⟩
  intro z hz h25take h27take
  obtain ⟨W,Y,_,_,h25word,h27word,hW,hY,hWN,hYK,hRaw,_⟩ :=
    hPrior.2 z hz h25take h27take
  have hRawData := hRaw
  rcases hRawData with ⟨_,_,_,_,hYne,hYrows,_,_,hRows⟩
  have hSourceRows : SourceRows W z :=
    source_rows_from_complete_cut W Y z hW hWN hYne hYrows hRows
  have hActual := hPrior.1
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
  | nil => exact hSourceRows.1 rfl
  | cons w V =>
    have hCases : (z=1 ∧ (w=10 ∨ w=13 ∨ w=15 ∨ w=17)) ∨
        (z=6 ∧ (w=0 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=7)) := by
      simpa only [List.headD_cons] using hSourceRows.2
    have h24nine : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) 0 0
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1).reverse 0) 2=
        ([7,12,12,9,7,7,3,z,w]++V)++[4] := by
      simpa only [h25word,List.cons_append,List.nil_append] using h24Q
    exact complete_phase20_to24_high_nine_impossible
      (Q 19) (Q 21) (Q 23) V z w hCases hS hA hP hGS hGAraw hGPraw
      hSr hAr hPr hSeedS hSeedA hSeedP
      (by simpa only [Nat.zero_add] using h20) h22 h24nine

#print axioms high_nine_padded_prefix_mem
#print axioms complete_phase20_to24_high_nine_impossible
#print axioms returning_high_three_head_seven_no_high_nine_rows
end PhaseTwentyTwentyFourHighNineActualExclusion
end UniformCapLeftTailDynamics
