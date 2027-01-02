import P196.Direct196Nongrowth.ActualBetaZeroSurvivors
import P196.Direct196Nongrowth.ActualFourteenSixteenZeroExcluded
import P196.Direct196Nongrowth.ActualFourteenSixteenC14EighteenOlderOne
import P196.Direct196Nongrowth.ActualFourteenSixteenC14SeventeenOlderOne

/- SOURCE_ONLY_UNCOMPILED. SAME original beta0 caller: C0 is removed by the
exact actual-history exclusion; C14 rows and all retained refinements remain.
Older-H1 is derived with the original guards. No new raw/time premise and no
whole K2/K3/K4 or decimal196 resolution are claimed. -/
namespace Direct196Nongrowth.ActualBetaZeroC14Only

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


open Direct196Nongrowth.ActualBetaZeroOriginalCases
open Direct196Nongrowth.ActualFourteenSixteenC14ForwardCuts


open Direct196Nongrowth.ActualBetaZeroOlderCarry
open Direct196Nongrowth.ActualFourteenSixteenZeroFourthHistory
open Direct196Nongrowth.ActualFourteenSixteenZeroFlatExcluded
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenZero


open Direct196Nongrowth.ActualBetaZeroSurvivors
open Direct196Nongrowth.ActualFourteenSixteenZeroExcluded
open Direct196Nongrowth.ActualFourteenSixteenC14EighteenOlderOne
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenOlderOne

def OriginalC14RowsAt (u : Nat) : Prop :=
  ActualColumns ((u-17)-3) 2=12 ∧
  ∃ (v w c : Nat → Nat) (J : Nat),
    (∀ j, j<ActualWidth ((u-17)-3) →
      columnSum v (ActualWidth ((u-17)-3)) j=ActualColumns ((u-17)-3) j) ∧
    C14SuppliedRows ((u-17)-3) (ActualWidth ((u-17)-3)) J v w c ∧
    C14FourthFifthAt (ActualWidth ((u-17)-3)) J
      (columnSum v (ActualWidth ((u-17)-3)))
      (columnSum w (ActualWidth ((u-17)-3))) (columnSum c J) ∧
    (ActualColumns ((u-17)-3) 3=8 → C14EightForwardAt u)

def OriginalC14HighRefinementsAt (u : Nat) : Prop :=
  (FourteenEightZeroFourFourteenAt u ∧ EarlierFourthPortsAt u ∧
    C14HighForwardCutsAt u ∧
    (ActualColumns ((u-17)-3) 3=17 →
      carry (ActualColumns (u-16)) (ActualWidth (u-15)-4)=0 ∧
      (carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0 →
        carry (ActualColumns (u-17)) (ActualWidth (u-17)-4)=1 ∧
        ActualColumns (u-13) 3=4)) ∧
    (ActualColumns ((u-17)-3) 3=18 →
      carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0 →
      carry (ActualColumns (u-16)) (ActualWidth (u-15)-4)=1 ∧
      ActualColumns (u-13) 3=4)) ∧
    (ActualColumns ((u-17)-3) 3=17 →
      carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1)

def OriginalC14EighteenHistoryAt (u : Nat) : Prop :=
  (FourteenEightZeroFourFourteenAt u ∧ EarlierFourthPortsAt u ∧
    C14HighForwardCutsAt u ∧
    (ActualColumns ((u-17)-3) 3=17 →
      carry (ActualColumns (u-16)) (ActualWidth (u-15)-4)=0 ∧
      (carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0 →
        carry (ActualColumns (u-17)) (ActualWidth (u-17)-4)=1 ∧
        ActualColumns (u-13) 3=4)) ∧
    (ActualColumns ((u-17)-3) 3=18 →
      carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0 →
      carry (ActualColumns (u-16)) (ActualWidth (u-15)-4)=1 ∧
      ActualColumns (u-13) 3=4)) ∧
    C14EighteenZeroOlderAt u

theorem same_original_c0_excluded
    (u : Nat) (held : OriginalBetaZeroSurvivorsAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (three : ActualColumns ((u-17)-3) 2=3) : False := by
  have data := (held.2 secondOne previous epsilonZero alphaFourteen zero).1 three
  rcases data with ⟨v,vCan,columns,reduced,w,c,J,d,e,f,g,h,o,HN,ON,
    rows,half,incoming,grown,olderCanonical,age⟩
  let s := (u-17)-3
  let K := ActualWidth s
  have room : 4≤K := by
    have sourceRoom := rows.c_room
    have width := rows.width
    change J+1=K at width
    omega
  have sourceThird : columnSum v K 2=3 :=
    (columns 2 (by omega)).trans three
  have selected := held.1.1.1.2 secondOne previous epsilonZero alphaFourteen
  have sourceFourth : columnSum v K 3=9 := by
    rw [columns 3 (by omega)]
    rcases selected.2 zero with ⟨_third,nine,_delta⟩ | ⟨twelve,_delta,_fourth⟩
    · exact nine
    · omega
  have time : 7≤s := by
    change 8≤s at age
    omega
  exact actual_reduced_three_nine_excluded s K v time reduced sourceThird sourceFourth

def OriginalC14OnlyAt (u : Nat) : Prop :=
  OriginalBetaZeroSurvivorsAt u ∧
  (ActualColumns (u-2) 1=1 → GrowingFifteenPreviousAt u →
    carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0 →
    ActualColumns (u-16) 1=14 →
    carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0 →
    OriginalC14RowsAt u ∧
    (ActualColumns ((u-17)-3) 3=8 ∨
      ActualColumns ((u-17)-3) 3=17 ∨ ActualColumns ((u-17)-3) 3=18) ∧
    carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1 ∧
    OriginalC14HighRefinementsAt u ∧
    (ActualColumns ((u-17)-3) 3=18 →
      carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0 →
      OriginalC14EighteenHistoryAt u))

theorem same_original_c14_only
    (u : Nat) (held : OriginalBetaZeroSurvivorsAt u) :
    OriginalC14OnlyAt u := by
  refine ⟨held,?_⟩
  intro secondOne previous epsilonZero alphaFourteen zero
  have prior : FourteenEightZeroFourFourteenAt u := held.1.1.1.1.1.1.1
  have allCases := held.1.1.2 secondOne previous epsilonZero alphaFourteen zero
  have rows : OriginalC14RowsAt u := by
    rcases allCases with small | large
    · exact False.elim (same_original_c0_excluded u held secondOne previous
        epsilonZero alphaFourteen zero small.1)
    · exact large
  have choice := (held.1.1.1.2 secondOne previous epsilonZero alphaFourteen).2 zero
  have fourth : ActualColumns ((u-17)-3) 3=8 ∨
      ActualColumns ((u-17)-3) 3=17 ∨ ActualColumns ((u-17)-3) 3=18 := by
    rcases choice with ⟨three,_nine,_delta⟩ | ⟨_twelve,_delta,fourth⟩
    · have twelve := rows.1
      omega
    · exact fourth
  have oldOne : carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1 := by
    have modes := (held.1.2 secondOne previous epsilonZero alphaFourteen zero).1
    dsimp only [EarlierFourthPortsAt] at modes
    rcases modes with ⟨oldZero,_rest⟩ | ⟨oldOne,_rest⟩ | ⟨oldOne,_rest⟩
    · exfalso
      have selection := same_original_beta_zero_old_zero_selection u held.1.1
        secondOne previous epsilonZero alphaFourteen zero oldZero
      rcases selection with ⟨three,_rest⟩ | ⟨_twelve,seventeen | eighteen⟩
      · exact same_original_c0_excluded u held secondOne previous
          epsilonZero alphaFourteen zero three
      · exact same_original_c14_seventeen_old_zero_excluded u prior secondOne
          previous epsilonZero alphaFourteen zero seventeen oldZero
      · exact same_original_c14_eighteen_old_zero_excluded u prior secondOne
          previous epsilonZero alphaFourteen zero eighteen oldZero
    · exact oldOne
    · exact oldOne
  have high : OriginalC14HighRefinementsAt u :=
    same_original_c14_seventeen_older_one u prior secondOne previous
      epsilonZero alphaFourteen zero
  refine ⟨rows,fourth,oldOne,high,?_⟩
  intro eighteen xiZero
  exact same_original_c14_eighteen_zero_older u prior secondOne previous
    epsilonZero alphaFourteen zero eighteen xiZero

def SuppliedOriginalC14OnlyAt (t : Nat) : Prop :=
  SuppliedOriginalBetaZeroSurvivorsAt t ∧
  ∀ (r count s b : Nat),
    t-6=r+4*count → count=0 → r=s+1 → b+1=s →
    FiveStepPreviousAt b s →
    FiveStepPreviousAt b s ∧ b-3=t-11 ∧
      (UGrowingFourteenAt (b-3) → OriginalC14OnlyAt (b-3))

theorem same_supplied_original_c14_only
    (t : Nat) (previous : SuppliedOriginalBetaZeroSurvivorsAt t) :
    SuppliedOriginalC14OnlyAt t := by
  refine ⟨previous,?_⟩
  intro r count s b clock zero origin earlier held
  have joined := previous.2 r count s b clock zero origin earlier held
  refine ⟨joined.1,joined.2.1,?_⟩
  intro growing
  exact same_original_c14_only (b-3) (joined.2.2 growing)

theorem same_supplied_k2_1191_original_c14_only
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
    ((((((((((((((((((((((IncomingEntryProfiledRun t L 2 W d e g ∧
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
      ∧ (columnSum g W 3=0 → ActualUPreviousAt t W w g)) ∧ SuppliedFourteenFirstAt t) ∧ SuppliedFourteenTenAt t) ∧ SuppliedFourteenOneSurvivorAt t) ∧ SuppliedFourteenSevenExcludedAt t) ∧ SuppliedFourteenSixteenImageAt t) ∧ SuppliedSixteenAncestorAt t) ∧ SuppliedFifteenElevenAt t) ∧ SuppliedEightAncestorAt t) ∧ SuppliedEightZeroAt t) ∧ SuppliedEightZeroNineAt t) ∧ SuppliedEightZeroFlatFourAt t) ∧ SuppliedEightZeroFourHistoryAt t) ∧ SuppliedEightZeroFourFiveAt t) ∧ SuppliedEightZeroFourFourteenAt t) ∧ SuppliedBetaZeroSevenAt t) ∧ SuppliedBetaZeroSevenExcludedAt t) ∧ SuppliedBetaZeroSixteenReducedAt t) ∧ SuppliedBetaZeroSixteenFourthAt t) ∧ SuppliedOriginalBetaZeroCasesAt t) ∧ SuppliedOriginalBetaZeroCarryAt t) ∧ SuppliedOriginalBetaZeroSurvivorsAt t) ∧ SuppliedOriginalC14OnlyAt t := by
  have whole := same_supplied_k2_1191_original_beta_zero_survivors
    t L d time canonical minimal palindrome W e g flat low incoming growing later profile prefix1191
  exact ⟨whole,same_supplied_original_c14_only t whole.2⟩

end Direct196Nongrowth.ActualBetaZeroC14Only
