import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyBadSevenActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyFourHighSevenLateClassification

/-! Full same-word late memberships meet the symbolic early exclusion.
The finite certificate is imported as a separate source obligation.
The entire previous actual head7 return remains the first conjunct.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyTwentyFourHighSevenActual PhaseSixteenTwentyBadSevenActual
open PhaseSixteenTwentyFourHighSevenLateClassification
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixteenTwentyFourBadSevenActualExclusion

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

theorem complete_phase20_phase22_phase24_bad25_forces_bad21
    (S A P V : List Nat)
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
      (bad25++V)++[4]) :
    A.take 8=bad21 9 ∨ A.take 8=bad21 10 := by
  have h20len := congrArg List.length h20
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at h20len
  simp only [List.length_append,List.length_cons,List.length_nil] at h20len
  have h22len := congrArg List.length h22
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at h22len
  simp only [List.length_append,List.length_cons,List.length_nil] at h22len
  have h24len := congrArg List.length h24
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at h24len
  simp only [bad25,List.length_append,List.length_cons,List.length_nil] at h24len
  have hP8 : 8≤P.length := by omega
  have hA8 : 8≤A.length := by omega
  have hS8 : 8≤S.length := by omega
  have hp7 : (P.take 7).length=7 := List.length_take_of_le (by omega)
  have ha8 : (A.take 8).length=8 := List.length_take_of_le hA8
  have hs8 : (S.take 8).length=8 := List.length_take_of_le hS8
  have hSinv : S.take 8∈inv (A.take 8) [13] 1 1 0 := by
    have hc : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0
        (0+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8=
        A.take 8++(A.drop 8++[16]) := by
      rw [h20,←List.append_assoc,List.take_append_drop]
    have hm := full_padded_prefix_mem S [13] (A.take 8) (A.drop 8++[16])
      1 0 0 1 0 8 hS hGS (by decide) (by decide) (by decide) hSr
      (by rw [ha8]; exact hS8) hSeedS hc
    simpa only [ha8] using hm
  have hAinv : A.take 8∈inv (10::(P.take 8).take 7) [7] 0 0 4 := by
    have hc : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 0 1
        (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4=
        (10::P.take 7)++P.drop 7 := by
      rw [h22,List.cons_append,List.take_append_drop]
    have hm := full_padded_prefix_mem A [7] (10::P.take 7) (P.drop 7)
      0 1 1 0 4 4 hA hGA (by decide) (by decide) (by decide) hAr
      (by simp only [List.length_cons,hp7]; exact hA8) hSeedA hc
    have hmin : min (7:Nat) 8=7 := by decide
    simpa only [List.length_cons,hp7,List.take_take,hmin] using hm
  have hPinv : P.take 8∈inv bad25 [7] 1 0 1 := by
    have hc : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned P 1 1) 0 0
        (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0) 2=
        bad25++(V++[4]) := by simpa only [List.append_assoc] using h24
    have hm := full_padded_prefix_mem P [7] bad25 (V++[4])
      1 1 0 0 1 2 hP hGP (by decide) (by decide) (by decide) hPr hP8 hSeedP hc
    simpa only [bad25,List.length_cons,List.length_nil] using hm
  have hLate := of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp late_rows_check) (P.take 8) hPinv))
      (A.take 8) hAinv)
  have hArows : A.take 8=bad21 9 ∨ A.take 8=bad21 10 := by
    rcases hLate with hNil | hRows
    · exact False.elim (by simpa only [hNil,List.not_mem_nil] using hSinv)
    · exact hRows
  exact hArows

theorem returning_head_seven_bad25_exclusion
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (h29 : Q 29=highThreeTargetPrefix++R)
    (h7 : (Q 23).headD 0=7) :
    HighSevenFullReturn Q R ∧
      (Q 25).take 8≠[7,12,12,9,7,7,7,11] := by
  obtain ⟨hOld,hNotA⟩ :=
    returning_head_seven_bad21_prefix_exclusion Q h R h29 h7
  have hGlobal := hOld.1.1
  have hEarly := hGlobal.1
  have h19 : (Q 19).headD 0=13 := hEarly.2.2.1
  have hEarlier := hEarly.2.1.2.1
  rcases hEarlier with
    ⟨hGS,_,hA,_,h22word,_,_,hGA,_,_,_⟩
  have h23 := hGlobal.2.1
  rcases h23 with ⟨hP,_,_,_,_,h24word,hGP,_,_⟩
  have hGAraw : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1) := by
    simpa only [h22word] using hGA
  have hGPraw : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) := by
    simpa only [h24word] using hGP
  have hS : bounded (Q 19) := by
    have hStep := h 19 (by decide)
    have hBound := hStep.1
    intro x hx
    exact hBound x (List.mem_append_left _ hx)
  obtain ⟨d,V,hd,h25,hSr,hAr,hPr,h20,h22,h24,hP2,hA3⟩ := hOld.2.2.2
  have hSeedS : ∃ T, Q 19=[13]++T := by
    cases hWord : Q 19 with
    | nil =>
      have hz : (0:Nat)=13 := by
        simpa only [hWord,List.headD_nil] using h19
      exact False.elim ((by decide : (0:Nat)≠13) hz)
    | cons x T =>
      have hx : x=13 := by
        simpa only [hWord,List.headD_cons] using h19
      exact ⟨T,by simp only [hWord,hx,List.cons_append,List.nil_append]⟩
  have hSeedA : ∃ T, Q 21=[7]++T := by
    refine ⟨[10,10]++(Q 21).drop 3,?_⟩
    have hw := (List.take_append_drop 3 (Q 21)).symm
    rw [hA3] at hw
    simpa only [List.cons_append,List.nil_append] using hw
  have hSeedP : ∃ T, Q 23=[7]++T := by
    refine ⟨[3]++(Q 23).drop 2,?_⟩
    have hw := (List.take_append_drop 2 (Q 23)).symm
    rw [hP2] at hw
    simpa only [List.cons_append,List.nil_append] using hw
  refine ⟨hOld,?_⟩
  intro hBad
  have hBadWord : Q 25=bad25++(Q 25).drop 8 := by
    have hw := (List.take_append_drop 8 (Q 25)).symm
    rw [hBad] at hw
    simpa only [bad25] using hw
  have h24whole : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1).reverse 0) 2=
      (bad25++(Q 25).drop 8)++[4] := by
    have hWhole : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) 0 0
        (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1).reverse 0) 2=
        Q 25++[4] :=
      h24.trans (congrArg (fun W : List Nat => W++[4]) h25.symm)
    exact hWhole.trans (congrArg (fun W : List Nat => W++[4]) hBadWord)
  have hRows := complete_phase20_phase22_phase24_bad25_forces_bad21
    (Q 19) (Q 21) (Q 23) ((Q 25).drop 8)
    hS hA hP hGS hGAraw hGPraw hSr hAr hPr hSeedS hSeedA hSeedP
    (by simpa only [Nat.zero_add] using h20) h22 h24whole
  rcases hRows with h9|h10
  · exact hNotA 9 (Or.inl rfl) (by simpa only [bad21] using h9)
  · exact hNotA 10 (Or.inr rfl) (by simpa only [bad21] using h10)

#print axioms full_padded_prefix_mem
#print axioms complete_phase20_phase22_phase24_bad25_forces_bad21
#print axioms returning_head_seven_bad25_exclusion
end PhaseSixteenTwentyFourBadSevenActualExclusion
end UniformCapLeftTailDynamics
