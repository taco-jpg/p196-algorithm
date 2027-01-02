import P196.Direct196Nongrowth.ActualBetaZeroOriginalCases
import P196.Direct196Nongrowth.ActualFourteenSixteenC14ForwardCuts

/- SOURCE_ONLY_UNCOMPILED. Original guarded beta0 carry transfer.
Xi one implies the distinct older H carry one. The converse is not claimed.
Whole literal17 previous result remains first; no new raw premise.
-/
namespace Direct196Nongrowth.ActualBetaZeroOlderCarry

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

theorem same_original_c0_xi_one_forward
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (forward : ZeroFourthForwardAt u)
    (xiOne : carry (ActualColumns ((u-17)-2))
      (ActualWidth ((u-17)-1)-4)=1) :
    FourteenEightZeroFourFourteenAt u ∧ ZeroFourthForwardAt u ∧
    EarlierFourthPortsAt u ∧
    carry (ActualColumns (u-16)) (ActualWidth (u-15)-4)=1 ∧
    ActualColumns (u-13) 3=
      6+2*carry (ActualColumns (u-17)) (ActualWidth (u-17)-4) ∧
    carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1 := by
  let r := u-17
  let R := ActualColumns r
  let Q := ActualColumns (u-16)
  let F := ActualColumns (u-13)
  let H := ActualColumns (u-7)
  let K := ActualWidth r
  let N := ActualWidth (u-15)
  let M := ActualWidth (r-1)
  let T := ActualColumns (r-2)
  let xi := carry T (M-4)
  let rho := carry R (K-4)
  let sigma := carry Q (N-4)
  let lambda := carry (ActualColumns (u-15)) (N-3)
  let oldBeta := carry H (ActualWidth (u-7)-2)
  change xi=1 at xiOne
  have old := same_original_earlier_fourth_ports u held secondOne previous epsilonZero
  have oldCases := old.2
  dsimp only [EarlierFourthPortsAt] at oldCases
  have allowed : F 3=3 ∨ F 3=4 ∨ F 3=6 ∨ F 3=8 ∨ F 3=9 := by
    rcases oldCases with low | middle | high <;> omega
  have oldHigh : F 3=6 ∨ F 3=8 → oldBeta=1 := by
    intro highValue
    rcases oldCases with low | middle | high <;> omega
  have data := forward
  dsimp only [ZeroFourthForwardAt] at data
  obtain ⟨enclosing,qFourteen,_zero,_third,_fourth,lambdaOne,modes⟩ := data
  change Q 1=14 at qFourteen
  change lambda=1 at lambdaOne
  have rEight : R 3=8 := by
    rcases modes with first | second | third <;> omega
  have outer := enclosing.1.1
  dsimp only [EightZeroFourHistoryPortsAt] at outer
  obtain ⟨rAd,_rMap,_qRanges,rCases⟩ := outer
  change Admissible K R at rAd
  have joint : 4*R 3+2*rho+sigma=F 3+18+9*lambda := by
    rcases rCases with flat | grown
    · rcases flat with ⟨_rFlat,_rWidth,_rHead,_rOrdOne,_rRefOne,choices⟩
      rcases choices with nineCase | fourteenCase
      · have wrong := nineCase.1
        change Q 1=9 at wrong
        omega
      · rcases fourteenCase with ⟨_qSecond,_rSecond,_rThird,_rOrdTwo,
          _rOrdThree,_rRefTwo,_rRefThree,_rLower,_rUpper,_rOrdFour,
          _qFourth,joint,_lambdaZero,_lambdaOne,_growing⟩
        exact joint
    · rcases grown with ⟨_rGrowing,_rWidth,_rRoom,qNine,_rest⟩
      change Q 1=9 at qNine
      omega
  have flatFour := held.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroFlatFourPortsAt] at flatFour
  obtain ⟨_nRoom,_qWidth,qAd,_qRest⟩ := flatFour
  change Admissible N Q at qAd
  have rhoBound : rho≤1 :=
    carry_bounded R K rAd.2.2.1 (K-4) (by omega)
  have sigmaBound : sigma≤1 :=
    carry_bounded Q N qAd.2.2.1 (N-4) (by omega)
  have sigmaOne : sigma=1 := by omega
  have fFourth : F 3=6+2*rho := by omega
  have fHigh : F 3=6 ∨ F 3=8 := by omega
  exact ⟨held,forward,old.2,sigmaOne,fFourth,oldHigh fHigh⟩

def OriginalBetaZeroCarryAt (u : Nat) : Prop :=
  OriginalBetaZeroCasesAt u ∧
  (ActualColumns (u-2) 1=1 → GrowingFifteenPreviousAt u →
    carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0 →
    ActualColumns (u-16) 1=14 →
    carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0 →
    EarlierFourthPortsAt u ∧ C14HighForwardCutsAt u ∧
    (carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=1 →
      carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1) ∧
    (carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=0 →
      carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0) ∧
    (carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=1 →
      ActualColumns ((u-17)-3) 2=3 →
      carry (ActualColumns (u-16)) (ActualWidth (u-15)-4)=1 ∧
      ActualColumns (u-13) 3=
        6+2*carry (ActualColumns (u-17)) (ActualWidth (u-17)-4)))

theorem same_original_beta_zero_carry
    (u : Nat) (held : OriginalBetaZeroCasesAt u) :
    OriginalBetaZeroCarryAt u := by
  refine ⟨held,?_⟩
  intro secondOne previous epsilonZero alphaFourteen zero
  have prior : FourteenEightZeroFourFourteenAt u := held.1.1.1.1.1
  have high := same_original_c14_high_forward_cuts u prior secondOne
    previous epsilonZero alphaFourteen zero
  let r := u-17
  let A := ActualColumns (r-3)
  let T := ActualColumns (r-2)
  let R := ActualColumns r
  let Q := ActualColumns (u-16)
  let F := ActualColumns (u-13)
  let M := ActualWidth (r-1)
  let K := ActualWidth r
  let N := ActualWidth (u-15)
  let xi := carry T (M-4)
  let rho := carry R (K-4)
  let sigma := carry Q (N-4)
  let oldBeta := carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)
  have inner := (prior.2 secondOne previous epsilonZero).2 alphaFourteen
  have ports := inner.2.1
  dsimp only [ElevenFiveFourteenPortsAt] at ports
  rw [show r-1-1=r-2 by omega,show r-1-2=r-3 by omega] at ports
  obtain ⟨_mRoom,_tWidth,_aRoom,_aWidth,_tAd,_tFlat,_tMap,
    _tHead,_tOrdOne,_tRefOne,_tSecond,_tOrdTwo,_tRefTwo,
    _tThird,_tOrdThree,_tRefThree,_aAd,_aGrow,_aMap,_aHead,_aOrdOne,
    _epsilonBound,_deltaBound,_zetaBound,_kappaBound,xiBound,_rest⟩ := ports
  change xi≤1 at xiBound
  have conditional : (xi=1 → oldBeta=1) ∧
      (xi=1 → A 2=3 → sigma=1 ∧ F 3=6+2*rho) := by
    rcases held.2 secondOne previous epsilonZero alphaFourteen zero with
      ⟨_three,forward⟩ | ⟨twelve,v,w,c,J,_columns,_rows,_fifth,eightForward⟩
    · have facts : xi=1 → sigma=1 ∧ F 3=6+2*rho ∧ oldBeta=1 := by
        intro one
        have data := same_original_c0_xi_one_forward u prior secondOne
          previous epsilonZero forward one
        exact data.2.2.2
      constructor
      · intro one
        exact (facts one).2.2
      · intro one _three
        exact ⟨(facts one).1,(facts one).2.1⟩
    · constructor
      · intro one
        have selected := (held.1.2 secondOne previous epsilonZero alphaFourteen).2 zero
        rcases selected with ⟨three,_nine,_delta⟩ | ⟨_twelve,_delta,fourth⟩
        · omega
        · rcases fourth with eight | seventeen | eighteen
          · have data := eightForward eight
            dsimp only [C14EightForwardAt] at data
            obtain ⟨_lambda,_rFourth,_rRef,_qRef,_tFifth,_sFifth,
              _rFifth,_qFifth,_fFourth,oldOne⟩ := data
            exact oldOne
          · have cuts := high.2.2
            dsimp only [C14HighForwardCutsAt] at cuts
            have data := cuts.1 seventeen
            rcases data.2.2 with low | higher <;> omega
          · have cuts := high.2.2
            dsimp only [C14HighForwardCutsAt] at cuts
            have data := cuts.2 eighteen
            rcases data.2.2 with low | higher <;> omega
      · intro _one three
        omega
  refine ⟨high.2.1,high.2.2,conditional.1,?_,conditional.2⟩
  intro oldZero
  by_cases one : xi=1
  · have oldOne := conditional.1 one
    omega
  · omega

def SuppliedOriginalBetaZeroCarryAt (t : Nat) : Prop :=
  SuppliedOriginalBetaZeroCasesAt t ∧
  ∀ (r count s b : Nat),
    t-6=r+4*count → count=0 → r=s+1 → b+1=s →
    FiveStepPreviousAt b s →
    FiveStepPreviousAt b s ∧ b-3=t-11 ∧
      (UGrowingFourteenAt (b-3) → OriginalBetaZeroCarryAt (b-3))

theorem same_supplied_original_beta_zero_carry
    (t : Nat) (previous : SuppliedOriginalBetaZeroCasesAt t) :
    SuppliedOriginalBetaZeroCarryAt t := by
  refine ⟨previous,?_⟩
  intro r count s b clock zero origin earlier held
  have joined := previous.2 r count s b clock zero origin earlier held
  refine ⟨joined.1,joined.2.1,?_⟩
  intro growing
  exact same_original_beta_zero_carry (b-3) (joined.2.2 growing)

theorem same_supplied_k2_1191_original_beta_zero_carry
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
    ((((((((((((((((((((IncomingEntryProfiledRun t L 2 W d e g ∧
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
      ∧ (columnSum g W 3=0 → ActualUPreviousAt t W w g)) ∧ SuppliedFourteenFirstAt t) ∧ SuppliedFourteenTenAt t) ∧ SuppliedFourteenOneSurvivorAt t) ∧ SuppliedFourteenSevenExcludedAt t) ∧ SuppliedFourteenSixteenImageAt t) ∧ SuppliedSixteenAncestorAt t) ∧ SuppliedFifteenElevenAt t) ∧ SuppliedEightAncestorAt t) ∧ SuppliedEightZeroAt t) ∧ SuppliedEightZeroNineAt t) ∧ SuppliedEightZeroFlatFourAt t) ∧ SuppliedEightZeroFourHistoryAt t) ∧ SuppliedEightZeroFourFiveAt t) ∧ SuppliedEightZeroFourFourteenAt t) ∧ SuppliedBetaZeroSevenAt t) ∧ SuppliedBetaZeroSevenExcludedAt t) ∧ SuppliedBetaZeroSixteenReducedAt t) ∧ SuppliedBetaZeroSixteenFourthAt t) ∧ SuppliedOriginalBetaZeroCasesAt t) ∧ SuppliedOriginalBetaZeroCarryAt t := by
  have whole := same_supplied_k2_1191_original_beta_zero_cases
    t L d time canonical minimal palindrome W e g flat low incoming growing later profile prefix1191
  exact ⟨whole,same_supplied_original_beta_zero_carry t whole.2⟩

end Direct196Nongrowth.ActualBetaZeroOlderCarry
