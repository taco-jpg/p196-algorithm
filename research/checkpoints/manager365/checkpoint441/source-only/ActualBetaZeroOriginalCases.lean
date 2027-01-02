import P196.Direct196Nongrowth.ActualBetaZeroSixteenFourthPorts
import P196.Direct196Nongrowth.ActualFourteenSixteenZeroForwardRestriction
import P196.Direct196Nongrowth.ActualFourteenSixteenC14Ports

/- SOURCE_ONLY_UNCOMPILED. Exact original caller join, no remaining-arm closure. -/
namespace Direct196Nongrowth.ActualBetaZeroOriginalCases

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStep
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStepPrevious
open Direct196Nongrowth.TwoEntry1191ZeroFourteenFirst
open Direct196Nongrowth.TwoEntry1191ZeroFourteenTen
open Direct196Nongrowth.TwoEntry1191ZeroFourteenOneSurvivor
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSevenExcluded
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage
open Direct196Nongrowth.TwoEntry1191ZeroSixteenAncestor
open Direct196Nongrowth.TwoEntry1191ZeroFifteenEleven
open Direct196Nongrowth.TwoEntry1191ZeroEightAncestor
open Direct196Nongrowth.TwoEntry1191ZeroEightZero
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroNine
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFive
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.ThreeEntryElevenCountZeroSevenHistory
open Direct196Nongrowth.ActualFourteenSevenSixteenAncestry
open Direct196Nongrowth.TwoEntry1191ZeroNinePredecessor
open Direct196Nongrowth.TwoEntry1191ZeroTenOrigins
open Direct196Nongrowth.TwoEntry1191ZeroTenFourth
open Direct196Nongrowth.TwoEntry1191ZeroTenReturn
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196History100
open Direct196Nongrowth.TwoEntry1191Deviation
open Direct196Nongrowth.TwoEntry1191ZeroEarlier
open Direct196Nongrowth.TwoEntry1191ZeroFlatReturn
open Direct196Nongrowth.TwoEntry1191ZeroFlatOneExcluded
open Direct196Nongrowth.TwoEntry1191ZeroFlatSeven
open Direct196Nongrowth.TwoEntry1191ZeroTenLate
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

open Direct196Nongrowth.ActualThreeElevenThirdBound

open Direct196Nongrowth.ActualThreeTwoExcluded

open Direct196Nongrowth.ActualThreeFourThirdModes


open Direct196Nongrowth.ActualThreeElevenFifteenFourthExcluded
open Direct196Nongrowth.ActualSixteenTenFiveExcluded


open Direct196Nongrowth.ActualFourteenSixteenReducedModes


open Direct196Nongrowth.ActualBetaZeroSixteenFourthPorts
open Direct196Nongrowth.ActualFourteenSixteenZeroForwardRestriction
open Direct196Nongrowth.ActualFourteenSixteenC14Ports

theorem reduced_twelve_supplied_rows
    (s K : Nat) (v : Nat → Nat)
    (canonical : Canonical (orbit 196 s) v K)
    (third : columnSum v K 2=12)
    (held : FourteenSixteenReducedHistory s K v) :
    ∃ (w c : Nat → Nat) (J : Nat), C14SuppliedRows s K J v w c := by
  obtain ⟨w,c,J,wCan,wMap,wFlat,wHead,wSecond,cCan,cMap,cImage,
    width,cGrow,cHead,cSecond,cRoom,wLowThree,wRefTwo,
    cLowOne,cLowTwo,cRefOne,modes⟩ := held
  rcases modes with ⟨aThree,_wOne,_wRefThree,_cZero,_cLowThree,_cRefTwo⟩ |
    ⟨_aTwelve,wSix,wRefThree,cFourteen,cLowThree,cRefTwo⟩
  · omega
  · exact ⟨w,c,J,⟨canonical,wCan,cCan,wMap,cMap,cImage,width,cRoom,
      wFlat,cGrow,wHead,wSecond,cHead,cSecond,third,wSix,cFourteen,
      wLowThree,wRefTwo,wRefThree,cLowOne,cLowTwo,cLowThree,cRefOne,cRefTwo⟩⟩

def OriginalBetaZeroCasesAt (u : Nat) : Prop :=
  FourteenBetaZeroSixteenFourthAt u ∧
  (ActualColumns (u-2) 1=1 → GrowingFifteenPreviousAt u →
    carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0 →
    ActualColumns (u-16) 1=14 →
    carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0 →
    ((ActualColumns ((u-17)-3) 2=3 ∧ ZeroFourthForwardAt u) ∨
     (ActualColumns ((u-17)-3) 2=12 ∧
      ∃ (v w c : Nat → Nat) (J : Nat),
        (∀ j, j<ActualWidth ((u-17)-3) →
          columnSum v (ActualWidth ((u-17)-3)) j=ActualColumns ((u-17)-3) j) ∧
        C14SuppliedRows ((u-17)-3) (ActualWidth ((u-17)-3)) J v w c ∧
        C14FourthFifthAt (ActualWidth ((u-17)-3)) J
          (columnSum v (ActualWidth ((u-17)-3)))
          (columnSum w (ActualWidth ((u-17)-3))) (columnSum c J) ∧
        (ActualColumns ((u-17)-3) 3=8 → C14EightForwardAt u))))

theorem same_original_beta_zero_cases
    (u : Nat) (held : FourteenBetaZeroSixteenFourthAt u) :
    OriginalBetaZeroCasesAt u := by
  refine ⟨held,?_⟩
  intro secondOne previous epsilonZero alphaFourteen zero
  have prior : FourteenEightZeroFourFourteenAt u := held.1.1.1.1
  have enclosing := prior.2 secondOne previous epsilonZero
  have selected := held.2 secondOne previous epsilonZero alphaFourteen
  rcases selected.2 zero with ⟨third,nine,_delta⟩ | ⟨third,_delta,fourth⟩
  · exact Or.inl ⟨third,same_beta_zero_three_nine_forward u enclosing
      alphaFourteen zero third nine⟩
  · obtain ⟨_sixteen,v,vCan,columns,reduced⟩ := selected.1.2 zero
    let K := ActualWidth ((u-17)-3)
    have room : 4≤K := by
      obtain ⟨w,c,J,_wCan,_wMap,_wFlat,_wHead,_wSecond,
        _cCan,_cMap,_cImage,width,_cGrow,_cHead,_cSecond,cRoom,_rest⟩ := reduced
      omega
    have sourceThird : columnSum v K 2=12 :=
      (columns 2 (by omega)).trans third
    obtain ⟨w,c,J,rows⟩ := reduced_twelve_supplied_rows
      ((u-17)-3) K v vCan sourceThird reduced
    have sourceFourth : columnSum v K 3=8 ∨ columnSum v K 3=17 ∨
        columnSum v K 3=18 := by
      rw [columns 3 (by omega)]
      exact fourth
    have ports := same_c14_fourth_fifth ((u-17)-3) K J v w c rows sourceFourth
    refine Or.inr ⟨third,v,w,c,J,columns,rows,ports.2,?_⟩
    intro eight
    have forward := same_original_c14_eight_forward u J v w c prior secondOne
      previous epsilonZero alphaFourteen rows columns zero eight
    exact forward.2.2.2

theorem same_original_beta_zero_old_zero_selection
    (u : Nat) (held : OriginalBetaZeroCasesAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (oldZero : carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=0) :
    (ActualColumns ((u-17)-3) 2=3 ∧ ActualColumns ((u-17)-3) 3=9 ∧
      carry (ActualColumns (u-15)) (ActualWidth (u-15)-3)=1) ∨
    (ActualColumns ((u-17)-3) 2=12 ∧
      (ActualColumns ((u-17)-3) 3=17 ∨ ActualColumns ((u-17)-3) 3=18)) := by
  rcases held.2 secondOne previous epsilonZero alphaFourteen zero with
    ⟨third,forward⟩ | ⟨third,v,w,c,J,_columns,_rows,_ports,eightForward⟩
  · dsimp only [ZeroFourthForwardAt] at forward
    exact Or.inl ⟨third,forward.2.2.2.2.1,forward.2.2.2.2.2.1⟩
  · have notEight : ActualColumns ((u-17)-3) 3≠8 := by
      intro eight
      have data := eightForward eight
      dsimp only [C14EightForwardAt] at data
      obtain ⟨_lambda,_rFourth,_rRef,_qRef,_tFifth,_sFifth,
        _rFifth,_qFifth,_fFourth,oldOne⟩ := data
      omega
    have selected := (held.1.2 secondOne previous epsilonZero alphaFourteen).2 zero
    rcases selected with ⟨three,_nine,_delta⟩ | ⟨_twelve,_delta,fourth⟩
    · omega
    · refine Or.inr ⟨third,?_⟩
      rcases fourth with eight | seventeen | eighteen
      · exact False.elim (notEight eight)
      · exact Or.inl seventeen
      · exact Or.inr eighteen

def SuppliedOriginalBetaZeroCasesAt (t : Nat) : Prop :=
  SuppliedBetaZeroSixteenFourthAt t ∧
  ∀ (r count s b : Nat),
    t-6=r+4*count → count=0 → r=s+1 → b+1=s →
    FiveStepPreviousAt b s →
    FiveStepPreviousAt b s ∧ b-3=t-11 ∧
      (UGrowingFourteenAt (b-3) → OriginalBetaZeroCasesAt (b-3))

theorem same_supplied_original_beta_zero_cases
    (t : Nat) (previous : SuppliedBetaZeroSixteenFourthAt t) :
    SuppliedOriginalBetaZeroCasesAt t := by
  refine ⟨previous,?_⟩
  intro r count s b clock zero origin earlier held
  have joined := previous.2 r count s b clock zero origin earlier held
  refine ⟨joined.1,joined.2.1,?_⟩
  intro growing
  exact same_original_beta_zero_cases (b-3) (joined.2.2 growing)

theorem same_supplied_k2_1191_original_beta_zero_cases
    (t L : Nat) (d : Nat → Nat)
    (time : 110≤t) (canonical : Canonical (orbit 196 t) d L)
    (minimal : ∀ u, u≤t → ¬ Palindrome (orbit 196 u))
    (palindrome : Palindrome (orbit 196 (t+1)))
    (W : Nat) (e g : Nat → Nat)
    (flat : carry (columnSum d L) L=0)
    (low : ∀ i, i<L → columnSum d L i≤9)
    (incoming : Canonical (orbit 196 (t-2)) g W)
    (growing : carry (columnSum g W) W=1)
    (later : ∀ u, t-2<u → u≤t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K=0)
    (profile : IncomingEntryProfiledRun t L 2 W d e g)
    (prefix1191 : columnSum g W 0=11 ∧ columnSum g W 1=9 ∧
      columnSum g W 2=1) :
    (((((((((((((((((((IncomingEntryProfiledRun t L 2 W d e g ∧
    6≤W ∧ W+1=L ∧ SourceGuard (columnSum g W) W ∧
    ∃ w : Nat → Nat,
      Canonical (orbit 196 (t-3)) w W ∧
      SameIncomingDigits w g W W ∧ carry (columnSum w W) W=0 ∧
      Predecessor1191Ports (columnSum w W) W ∧
      (∀ i, 3≤i → i<W →
        AlternatingBefore (columnSum g W) i →
        columnSum g W i≠(if i%2=0 then 1 else 8) →
        DeviationPorts (columnSum w W) (columnSum g W) W i) ∧
      (columnSum g W 3=0 →
        columnSum w W 1=9 ∧ columnSum w W 3=9 ∧
        carry (columnSum w W) 4=1 ∧
        carry (columnSum w W) (W-4)=1 ∧
        carry (columnSum w W) (W-3)=1) ∧
      (∀ c, W=2*c →
        (∀ j, 2≤j → 2*j<W →
          columnSum g W j=(if j%2=0 then 1 else 8)) →
        EvenCenterPorts (columnSum w W) (columnSum g W) W c ∧
        columnSum e L c=2 ∧ columnSum d L c=6) ∧
      (columnSum g W 3=0 → ActualEarlierFiveNineTenNineAt t W w) ∧
      (columnSum g W 3=0 → ActualEarlierFlatReturnAt t W w g) ∧
      (columnSum g W 3=0 → ActualEarlierFlatNoFourAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenLateAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenReturnAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenNoPositiveAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenOriginsAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierNinePredecessorAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFiveStepAt t W w g)
      ∧ (columnSum g W 3=0 → ActualUPreviousAt t W w g)) ∧ SuppliedFourteenFirstAt t) ∧ SuppliedFourteenTenAt t) ∧ SuppliedFourteenOneSurvivorAt t) ∧ SuppliedFourteenSevenExcludedAt t) ∧ SuppliedFourteenSixteenImageAt t) ∧ SuppliedSixteenAncestorAt t) ∧ SuppliedFifteenElevenAt t) ∧ SuppliedEightAncestorAt t) ∧ SuppliedEightZeroAt t) ∧ SuppliedEightZeroNineAt t) ∧ SuppliedEightZeroFlatFourAt t) ∧ SuppliedEightZeroFourHistoryAt t) ∧ SuppliedEightZeroFourFiveAt t) ∧ SuppliedEightZeroFourFourteenAt t) ∧ SuppliedBetaZeroSevenAt t) ∧ SuppliedBetaZeroSevenExcludedAt t) ∧ SuppliedBetaZeroSixteenReducedAt t) ∧ SuppliedBetaZeroSixteenFourthAt t) ∧ SuppliedOriginalBetaZeroCasesAt t := by
  have whole := same_supplied_k2_1191_beta_zero_sixteen_fourth_ports
    t L d time canonical minimal palindrome W e g flat low incoming growing later profile prefix1191
  exact ⟨whole,same_supplied_original_beta_zero_cases t whole.2⟩

end Direct196Nongrowth.ActualBetaZeroOriginalCases
