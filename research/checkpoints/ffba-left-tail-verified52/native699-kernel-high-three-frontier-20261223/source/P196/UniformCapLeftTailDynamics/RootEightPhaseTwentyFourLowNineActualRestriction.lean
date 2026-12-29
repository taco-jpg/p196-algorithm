import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightLowNineActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourLowNinePrefixObstruction

/-! The same nonempty low-nine source suffix meets the existing phase24
prefix cover. The separate exact empty-inverse certificate removes one
whole arm and three additional heads. All physical parent fields and
the complete late maps remain. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentySixTwentyEightLowNineSuffix
open PhaseTwentySixTwentyEightLowNineActual
open PhaseTwentyFourLowNinePrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyFourLowNineActualRestriction

abbrev LowThreeHeadRows (k w : Nat) : Prop :=
  (k=0 ∧ (w=10 ∨ w=11)) ∨
  (k=2 ∧ (w=9 ∨ w=10 ∨ w=14 ∨ w=15)) ∨
  (k=3 ∧ (w=9 ∨ w=10))

theorem complete_phase24_low_four_head_restriction
    (P W : List Nat) (k : Nat) (hk : LowFourIndex k)
    (hWne : W≠[]) (hHeads : LowFourHeadRows k (W.headD 0))
    (hP : bounded P)
    (hGP : bounded (N152CarrySeparation.NeutralRunInverse.aligned P 1 1))
    (hPr : exitCarry P.reverse 1=0) (hSeed : ∃ T, P=7::T)
    (h24 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned P 1 1) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0) 2=
      (lowFourPrefix k++W)++[4]) :
    LowThreeHeadRows k (W.headD 0) := by
  have hpref : (lowFourPrefix k).length=8 := by
    rcases hk with rfl|rfl|rfl|rfl <;> rfl
  cases W with
  | nil => exact False.elim (hWne rfl)
  | cons w V =>
    have hl := congrArg List.length h24
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hl
    simp only [List.length_append,List.length_cons,List.length_nil,hpref] at hl
    have hP9 : 9≤P.length := by omega
    have hc : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned P 1 1) 0 0
        (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0) 2=
        (lowFourPrefix k++[w])++(V++[4]) := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using h24
    have hm := PhaseTwentyTwentyFourHighNineActualExclusion.high_nine_padded_prefix_mem
      P [7] (lowFourPrefix k++[w]) (V++[4]) 1 1 0 0 1 2
      hP hGP (by decide) (by decide) (by decide) hPr
      (by simpa only [List.length_append,hpref,List.length_cons,List.length_nil] using hP9)
      hSeed hc
    have hMem : P.take 9∈inv (lowFourPrefix k++[w]) [7] 1 0 1 := by
      simpa only [List.length_append,hpref,List.length_cons,List.length_nil,
        PhaseTwentyFourLowNinePrefixObstruction.inv,
        PhaseTwentyTwentyFourHighNineInverseCertificate.inv] using hm
    rcases hHeads with ⟨rfl,hw⟩|⟨rfl,hw⟩|⟨rfl,hw⟩|⟨rfl,hw⟩
    · rcases hw with rfl|rfl|rfl
      · exact Or.inl ⟨rfl,Or.inl rfl⟩
      · exact Or.inl ⟨rfl,Or.inr rfl⟩
      · have hf : False := by
          simpa only [lowFourPrefix,List.cons_append,List.nil_append,
            low_one_three_fifteen_empty,List.not_mem_nil] using hMem
        exact False.elim hf
    · have he := low_one_eight_empty w hw
      have hf : False := by
        simpa only [lowFourPrefix,List.cons_append,List.nil_append,he,List.not_mem_nil] using hMem
      exact False.elim hf
    · exact Or.inr (Or.inl ⟨rfl,hw⟩)
    · rcases hw with h9|h10|hBad
      · exact Or.inr (Or.inr ⟨rfl,Or.inl h9⟩)
      · exact Or.inr (Or.inr ⟨rfl,Or.inr h10⟩)
      · have he := low_eleven_seven_empty w hBad
        have hf : False := by
          simpa only [lowFourPrefix,List.cons_append,List.nil_append,he,List.not_mem_nil] using hMem
        exact False.elim hf

abbrev LowFourActualWholeResult (Q : Nat → List Nat) (R : List Nat) : Prop :=
  LowFourWholeParent Q R ∧
      ∃ k W Y, LowFourIndex k ∧
        W=(Q 25).drop 8 ∧ Y=(Q 27).drop 8 ∧
        Q 25=lowFourPrefix k++W ∧ Q 27=[5,11,10,15,1,6,6,9]++Y ∧
        bounded W ∧ bounded Y ∧
        bounded (N152CarrySeparation.NeutralRunInverse.aligned W (lowFourInlet k) 0) ∧
        bounded (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1) ∧
        exitCarry W (lowFourInlet k)=0 ∧ exitCarry Y 0=1 ∧
        LowFourCompleteSuffix W Y R k

abbrev LowThreeCompleteWords (X T W Y : List Nat) : Prop :=
  T=[5,11,10,15,1,6,6,9]++Y ∧
    ((X=[7,12,12,9,5,2,1,3]++W ∧ (W.headD 0=10 ∨ W.headD 0=11)) ∨
     (X=[7,12,12,9,5,2,5,13]++W ∧
       (W.headD 0=9 ∨ W.headD 0=10 ∨ W.headD 0=14 ∨ W.headD 0=15)) ∨
     (X=[7,12,12,9,5,6,11,7]++W ∧ (W.headD 0=9 ∨ W.headD 0=10)))

theorem returning_head_seven_three_low_complete_words
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (h29 : Q 29=highThreeTargetPrefix++R)
    (h7 : (Q 23).headD 0=7) :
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
        LowThreeCompleteWords (Q 25) (Q 27) W Y := by
  have hPrior : LowFourActualWholeResult Q R :=
    returning_head_seven_low_four_same_suffixes Q h R h29 h7
  refine ⟨hPrior,?_⟩
  obtain ⟨k,W,Y,hk,hWdef,hYdef,hXword,hTword,hW,hY,hN,hK,hWf,hYf,hCut⟩ := hPrior.2
  have hData := hCut
  rcases hData with ⟨_,_,_,hWne,_,_,_,_,_,_,_,_,hHeads⟩
  have hFour := hPrior.1
  have hNoEight := hFour.1
  have hEight := hNoEight.1
  have hSix := hEight.1
  have hExcluded := hSix.1
  have hBad := hExcluded.1
  have hActual := hBad.1
  have h23 := hActual.1.1.2.1
  rcases h23 with ⟨hP,_,_,_,_,h24word,hGP,_,_⟩
  have hGPraw : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) := by
    simpa only [h24word] using hGP
  have hSeed : ∃ T, Q 23=7::T := by
    cases hq : Q 23 with
    | nil =>
      have hh : (0:Nat)=7 := by simpa only [hq,List.headD_nil] using h7
      omega
    | cons p T =>
      have hp : p=7 := by simpa only [hq,List.headD_cons] using h7
      exact ⟨T,by simpa only [hp] using hq⟩
  obtain ⟨d,V,_,h25old,_,_,hPr,_,_,h24,_,_⟩ := hActual.2.2.2
  have h24Q : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) 0 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1).reverse 0) 2=
      Q 25++[4] := by
    simpa only [h25old] using h24
  have hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) 0 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1).reverse 0) 2=
      (lowFourPrefix k++W)++[4] := by
    simpa only [hXword] using h24Q
  have hNarrow := complete_phase24_low_four_head_restriction
    (Q 23) W k hk hWne hHeads hP hGPraw hPr hSeed hMap
  have hNe : k≠1 := by
    rcases hNarrow with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have hWords : LowThreeCompleteWords (Q 25) (Q 27) W Y := by
    refine ⟨hTword,?_⟩
    rcases hNarrow with ⟨rfl,hw⟩|⟨rfl,hw⟩|⟨rfl,hw⟩
    · exact Or.inl ⟨hXword,hw⟩
    · exact Or.inr (Or.inl ⟨hXword,hw⟩)
    · exact Or.inr (Or.inr ⟨hXword,hw⟩)
  exact ⟨k,W,Y,hk,hNe,hWdef,hYdef,hXword,hTword,hW,hY,hN,hK,hWf,hYf,hCut,hNarrow,hWords⟩

#print axioms complete_phase24_low_four_head_restriction
#print axioms returning_head_seven_three_low_complete_words
end PhaseTwentyFourLowNineActualRestriction
end UniformCapLeftTailDynamics
