import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourLowNineActualRestriction
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyFourHighSevenA16Exclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenNineteenHeadSamePredecessor

/-! Actual head7 exclusion of Q21 prefix 7,10,10,16.
The entire three-row physical return is retained verbatim as the first
conjunct. The new exclusion uses the SAME Q17/Q19/Q21/Q23/Q25 words,
the original phase16 and phase18 terminal maps, and both six-cell
memberships. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentySixTwentyEightLowNineSuffix
open PhaseTwentySixTwentyEightLowNineActual
open PhaseTwentyFourLowNineActualRestriction
open PhaseFifteenNineteenHeadSamePredecessor
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseSixteenTwentyFourHighSevenA16Exclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyFourHighSevenA16ActualExclusion

abbrev LowThreeActualWholeResult (Q : Nat → List Nat) (R : List Nat) : Prop :=
    LowFourActualWholeResult Q R ∧
      ∃ k W Y, LowFourIndex k ∧ k≠1 ∧
        W=(Q 25).drop 8 ∧ Y=(Q 27).drop 8 ∧
        Q 25=lowFourPrefix k++W ∧ Q 27=[5,11,10,15,1,6,6,9]++Y ∧
        bounded W ∧ bounded Y ∧
        bounded (N152CarrySeparation.NeutralRunInverse.aligned W (lowFourInlet k) 0) ∧
        bounded (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1) ∧
        exitCarry W (lowFourInlet k)=0 ∧ exitCarry Y 0=1 ∧
        LowFourCompleteSuffix W Y R k ∧
        LowThreeHeadRows k (W.headD 0) ∧
        LowThreeCompleteWords (Q 25) (Q 27) W Y

private theorem three_words_six_prefix
    (X T W Y : List Nat) (hWords : LowThreeCompleteWords X T W Y) :
    ∃ e V, (e=2 ∨ e=6) ∧ X=[7,12,12,9,5,e]++V := by
  rcases hWords.2 with ⟨hX,_⟩|⟨hX,_⟩|⟨hX,_⟩
  · refine ⟨2,[1,3]++W,Or.inl rfl,?_⟩
    simpa only [List.cons_append,List.nil_append] using hX
  · refine ⟨2,[5,13]++W,Or.inl rfl,?_⟩
    simpa only [List.cons_append,List.nil_append] using hX
  · refine ⟨6,[11,7]++W,Or.inr rfl,?_⟩
    simpa only [List.cons_append,List.nil_append] using hX

private theorem head_thirteen_seed (S : List Nat) (h : S.headD 0=13) :
    ∃ T, S=[13]++T := by
  cases hWord : S with
  | nil =>
    have hz : (0:Nat)=13 := by
      simpa only [hWord,List.headD_nil] using h
    exact False.elim ((by decide : (0:Nat)≠13) hz)
  | cons x T =>
    have hx : x=13 := by
      simpa only [hWord,List.headD_cons] using h
    exact ⟨T,by simp only [hWord,hx,List.cons_append,List.nil_append]⟩

private theorem a16_prefix_seed (A : List Nat)
    (h : A.take 4=[7,10,10,16]) : ∃ T, A=[7]++T := by
  refine ⟨[10,10,16]++A.drop 4,?_⟩
  have hWord := (List.take_append_drop 4 A).symm
  rw [h] at hWord
  simpa only [List.cons_append,List.nil_append] using hWord

private theorem phase16_state_from_complete_map (G E : List Nat)
    (hG : bounded G)
    (hMap : paddedScan G 0 1 (3+exitCarry G.reverse 1) 4=E) :
    Terminal16State (E++[13]) 3 :=
  padded_terminal16_state G E 0 1 (3+exitCarry G.reverse 1) 4 3
    hG (by decide) (by decide) (by decide)
    (by simp only [Nat.add_zero]) hMap.symm

theorem returning_head_seven_A16_exclusion
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (h29 : Q 29=highThreeTargetPrefix++R)
    (h7 : (Q 23).headD 0=7) :
    LowThreeActualWholeResult Q R ∧
      (Q 21).take 4≠[7,10,10,16] := by
  have hPrior : LowThreeActualWholeResult Q R :=
    returning_head_seven_three_low_complete_words Q h R h29 h7
  refine ⟨hPrior,?_⟩
  intro hA4
  have hFour := hPrior.1.1
  have hNoEight := hFour.1
  have hEight := hNoEight.1
  have hSix := hEight.1
  have hExcluded := hSix.1
  have hBadParent := hExcluded.1
  have hActual := hBadParent.1
  have hGlobal := hActual.1.1
  have hEarly := hGlobal.1
  have h19 : (Q 19).headD 0=13 := hEarly.2.2.1
  have hEarlier := hEarly.2.1.2.1
  rcases hEarlier with ⟨hGS,_,hA,_,h22word,_,_,hGA,_,_,_⟩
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
  obtain ⟨d,Vold,_,h25old,hSr,hAr,hPr,h20,h22,h24,_,_⟩ := hActual.2.2.2
  obtain ⟨k,W,Y,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hWords⟩ := hPrior.2
  obtain ⟨e,V,he,h25six⟩ := three_words_six_prefix (Q 25) (Q 27) W Y hWords
  have h24Q : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1).reverse 0) 2=
      Q 25++[4] :=
    h24.trans (congrArg (fun X : List Nat => X++[4]) h25old.symm)
  have h24six : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1).reverse 0) 2=
      ([7,12,12,9,5,e]++V)++[4] :=
    h24Q.trans (congrArg (fun X : List Nat => X++[4]) h25six)
  obtain ⟨B,hTrace,h19same⟩ := hEarly.1.2
  have hSame := phase15_head13_same_phase16_phase18_sources Q B hTrace h19same
  rcases hSame with
    ⟨_,_,_,_,_,_,_,_,hBimage,_,h17,hE,h18bound,_,h18word,
      _,_,_,hEHead,_,_,_,_,h18⟩
  have hEImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1) := by
    simpa only [h18word] using h18bound
  have h16Map : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) 0 1
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1) 4=
      Q 17 := by
    simpa only [PhaseSixteenPrefix.phase16Prefix,paddedScan] using h17.symm
  have h16 : Terminal16State ((Q 17)++[13]) 3 :=
    phase16_state_from_complete_map
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) (Q 17) hBimage h16Map
  exact phase16_twentyfour_high_seven_A16_impossible
    (Q 17) (Q 19) (Q 21) (Q 23) V e hE hEImage hEHead h16
    hS hA hP hGS hGAraw hGPraw hSr hAr hPr
    (head_thirteen_seed (Q 19) h19) (a16_prefix_seed (Q 21) hA4)
    he h18 (by simpa only [Nat.zero_add] using h20) h22 h24six hA4

#print axioms three_words_six_prefix
#print axioms head_thirteen_seed
#print axioms a16_prefix_seed
#print axioms phase16_state_from_complete_map
#print axioms returning_head_seven_A16_exclusion
end PhaseTwentyFourHighSevenA16ActualExclusion
end UniformCapLeftTailDynamics
