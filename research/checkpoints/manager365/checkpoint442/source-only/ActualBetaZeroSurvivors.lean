import P196.Direct196Nongrowth.ActualBetaZeroOlderCarry
import P196.Direct196Nongrowth.ActualFourteenSixteenZeroFlatExcluded
import P196.Direct196Nongrowth.ActualFourteenSixteenC14SeventeenZero

/- SOURCE_ONLY_UNCOMPILED. SAME original survivors after the actual C0 flat-arm
exclusion and conditional A17 refinement. No whole C0/C14 closure is claimed.
Existing raw time110 supplies local time27 and actual-history time7.
-/
namespace Direct196Nongrowth.ActualBetaZeroSurvivors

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

def OriginalC0GrowingAt (u : Nat) : Prop :=
  let s := (u-17)-3
  let K := ActualWidth s
  ∃ v : Nat → Nat,
    Canonical (orbit 196 s) v K ∧
    (∀ i, i<K → columnSum v K i=ActualColumns s i) ∧
    (FourteenSixteenReducedHistory s K v ∧
    ∃ (w c : Nat → Nat) (J : Nat) (d e f g h o : Nat → Nat) (HN ON : Nat),
      ZeroReducedRowsAt s K v w c J ∧
      ZeroHalfHistoryAt (s-2) J c d e f g ∧
      TenNineTwoIncomingAt (s-6) J g h HN ∧
      ZeroOlderGrowingAt (s-6) J g h o HN ON ∧
      Canonical (orbit 196 (s-8)) o ON ∧ 8≤s)

theorem same_original_c0_growing
    (u : Nat) (time : 27≤u) (held : OriginalBetaZeroCarryAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (three : ActualColumns ((u-17)-3) 2=3) :
    OriginalBetaZeroCarryAt u ∧ OriginalC0GrowingAt u := by
  refine ⟨held,?_⟩
  have selected := held.1.1.2 secondOne previous epsilonZero alphaFourteen
  obtain ⟨_sixteen,v,vCan,columns,reduced⟩ := selected.1.2 zero
  let s := (u-17)-3
  let K := ActualWidth s
  have room : 4≤K := by
    obtain ⟨w,c,J,_wCan,_wMap,_wFlat,_wHead,_wSecond,
      _cCan,_cMap,_cImage,width,_cGrow,_cHead,_cSecond,cRoom,_rest⟩ := reduced
    omega
  have sourceThird : columnSum v K 2=3 :=
    (columns 2 (by omega)).trans three
  have sourceFourth : columnSum v K 3=9 := by
    rw [columns 3 (by omega)]
    rcases selected.2 zero with ⟨_third,nine,_delta⟩ | ⟨twelve,_delta,_fourth⟩
    · exact nine
    · omega
  have history := actual_reduced_three_nine_growing_history s K v
    (by dsimp only [s]; omega) reduced sourceThird sourceFourth
  exact ⟨v,vCan,columns,history⟩

def OriginalBetaZeroSurvivorsAt (u : Nat) : Prop :=
  OriginalBetaZeroCarryAt u ∧
  (ActualColumns (u-2) 1=1 → GrowingFifteenPreviousAt u →
    carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0 →
    ActualColumns (u-16) 1=14 →
    carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0 →
    (ActualColumns ((u-17)-3) 2=3 → OriginalC0GrowingAt u) ∧
    (ActualColumns ((u-17)-3) 3=17 →
      carry (ActualColumns (u-16)) (ActualWidth (u-15)-4)=0 ∧
      (carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0 →
        carry (ActualColumns (u-17)) (ActualWidth (u-17)-4)=1 ∧
        ActualColumns (u-13) 3=4)))

theorem same_original_beta_zero_survivors
    (u : Nat) (time : 27≤u) (held : OriginalBetaZeroCarryAt u) :
    OriginalBetaZeroSurvivorsAt u := by
  refine ⟨held,?_⟩
  intro secondOne previous epsilonZero alphaFourteen zero
  constructor
  · intro three
    exact (same_original_c0_growing u time held secondOne previous
      epsilonZero alphaFourteen zero three).2
  · intro seventeen
    have prior : FourteenEightZeroFourFourteenAt u := held.1.1.1.1.1.1
    have data := same_original_c14_seventeen_forward_zero u prior secondOne
      previous epsilonZero alphaFourteen zero seventeen
    exact data.2.2.2

def SuppliedOriginalBetaZeroSurvivorsAt (t : Nat) : Prop :=
  SuppliedOriginalBetaZeroCarryAt t ∧
  ∀ (r count s b : Nat),
    t-6=r+4*count → count=0 → r=s+1 → b+1=s →
    FiveStepPreviousAt b s →
    FiveStepPreviousAt b s ∧ b-3=t-11 ∧
      (UGrowingFourteenAt (b-3) → OriginalBetaZeroSurvivorsAt (b-3))

theorem same_supplied_original_beta_zero_survivors
    (t : Nat) (time : 110≤t) (previous : SuppliedOriginalBetaZeroCarryAt t) :
    SuppliedOriginalBetaZeroSurvivorsAt t := by
  refine ⟨previous,?_⟩
  intro r count s b clock zero origin earlier held
  have joined := previous.2 r count s b clock zero origin earlier held
  have sameClock := joined.2.1
  have earlierRoom : 27≤b-3 := by omega
  refine ⟨joined.1,sameClock,?_⟩
  intro growing
  exact same_original_beta_zero_survivors (b-3) earlierRoom (joined.2.2 growing)

theorem same_supplied_k2_1191_original_beta_zero_survivors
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
    (((((((((((((((((((((IncomingEntryProfiledRun t L 2 W d e g ∧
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
      ∧ (columnSum g W 3=0 → ActualUPreviousAt t W w g)) ∧ SuppliedFourteenFirstAt t) ∧ SuppliedFourteenTenAt t) ∧ SuppliedFourteenOneSurvivorAt t) ∧ SuppliedFourteenSevenExcludedAt t) ∧ SuppliedFourteenSixteenImageAt t) ∧ SuppliedSixteenAncestorAt t) ∧ SuppliedFifteenElevenAt t) ∧ SuppliedEightAncestorAt t) ∧ SuppliedEightZeroAt t) ∧ SuppliedEightZeroNineAt t) ∧ SuppliedEightZeroFlatFourAt t) ∧ SuppliedEightZeroFourHistoryAt t) ∧ SuppliedEightZeroFourFiveAt t) ∧ SuppliedEightZeroFourFourteenAt t) ∧ SuppliedBetaZeroSevenAt t) ∧ SuppliedBetaZeroSevenExcludedAt t) ∧ SuppliedBetaZeroSixteenReducedAt t) ∧ SuppliedBetaZeroSixteenFourthAt t) ∧ SuppliedOriginalBetaZeroCasesAt t) ∧ SuppliedOriginalBetaZeroCarryAt t) ∧ SuppliedOriginalBetaZeroSurvivorsAt t := by
  have whole := same_supplied_k2_1191_original_beta_zero_carry
    t L d time canonical minimal palindrome W e g flat low incoming growing later profile prefix1191
  exact ⟨whole,same_supplied_original_beta_zero_survivors t time whole.2⟩

end Direct196Nongrowth.ActualBetaZeroSurvivors
