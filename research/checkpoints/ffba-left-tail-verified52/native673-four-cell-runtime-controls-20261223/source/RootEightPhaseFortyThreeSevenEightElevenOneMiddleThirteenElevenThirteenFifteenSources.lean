import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixPrefixBounds

/-! Necessary restrictions for the remaining actual phase39 prefix
11,6,11,13,15. Source review and native compilation are pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources PhaseFortyThreeSevenEightFollowingSources
open PhaseFortyThreeSevenSixReverseZero PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenSixZeroLateHeads
open PhaseFortyThreeSevenEightTwelveBound PhaseFortyThreeSevenEightTenFollowing
open PhaseFortyThreeSevenSixZeroLateRepeated PhaseFortyThreeSevenEightSixRemainingRows
open PhaseFortyThreeSevenEightElevenZeroFollowing
open PhaseFortyThreeSevenEightElevenZeroLower PhaseFortyThreeSevenEightElevenZeroExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenSixZeroLateThirteen

open PhaseFortyThreeSevenEightElevenOneThirteen

open PhaseFortyThreeSevenEightElevenOneSixteen
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows

open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
open PhaseFortyThreeSevenEightElevenOneMiddlePreimages

namespace PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenSources

open PhaseFortyThreeSevenEightElevenOneMiddleActual
open PhaseFortyThreeSevenEightElevenOneMiddleTenEleven
open PhaseFortyThreeSevenEightElevenOneMiddleTenExclusion

open PhaseFortyThreeSevenEightElevenOneMiddleRemaining
open PhaseFortyThreeSevenEightElevenOneSixteenPhaseFortyFour

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenFollowing


open PhaseFortyThreeSevenEightElevenOneMiddleThirteenFourteenExclusion
open PhaseFortyThreeSevenPhaseFortySources PhaseFortyThreeSevenSevenNoEight
open PhaseFortyThreeSevenEightSixteenEarlierPreimages
open PhaseFortyThreeSevenEightSixteenTenSeventeen
open PhaseFortyThreeSevenEightSixteenElevenFollowing
open PhaseThirtyEightFortyPrefix PhaseFortyThreeSevenSevenPreimages

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPredecessor

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenPredecessor
open PhaseThirtyNinePrefixFilters PhaseThirtyEightZeroScanReverseObstruction
open PhaseEightSixteenPrefix

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpening

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpeningThirteenExclusion

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPhase44ZeroHeads

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPhase42HeadResidues

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeHeads

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeForwardHeads
open ShiftedNinePadTwo

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeBoundaryHeads


open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSevenExclusion

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixSources
open PhaseEighteenPrefix

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeExclusion
open PhaseThirtySixPrefixBounds

private theorem fifteen_previous_source (a i : Nat) (hi : i≤1)
    (hzero : (a+i)/10=0) (hpad : (a+1)%10=6) : a=5 := by
  omega

private theorem thirteen_five_source (a i : Nat) (ha : a≤18) (hi : i≤1)
    (hh : (5+(a+i)/10)%10+a%10=13) : a=8 ∨ a=17 := by
  have hq : (a+i)/10≤1 := by omega
  have hqCases : (a+i)/10=0 ∨ (a+i)/10=1 := by omega
  rcases hqCases with hq0 | hq1
  · simp only [hq0,Nat.reduceAdd,Nat.reduceMod] at hh
    omega
  · simp only [hq1,Nat.reduceAdd,Nat.reduceMod] at hh
    omega

private theorem eleven_eight_seventeen_source (a b i : Nat)
    (ha : a≤18) (hi : i≤1) (hb : b=8 ∨ b=17)
    (hh : (b+(a+i)/10)%10+(a+b/10)%10=11) : a=3 ∨ a=12 := by
  have hq : (a+i)/10≤1 := by omega
  have hqCases : (a+i)/10=0 ∨ (a+i)/10=1 := by omega
  rcases hb with rfl | rfl
  all_goals
    rcases hqCases with hq0 | hq1
    · simp only [hq0,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
        Nat.add_zero] at hh
      omega
    · simp only [hq1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
        Nat.add_zero] at hh
      omega

/-- The actual fifth output15 fixes source9, low0, reflected pad6
and the complete remaining scan. -/
theorem phase38_thirteen_fifteen_source_prefix
    (S Z : List Nat) (hS : bounded S)
    (h38 : phase8Prefix S 8=11::6::11::13::15::Z) :
    ∃ (a0 a1 a2 : Nat) (C : List Nat),
      S=a0::a1::a2::5::9::C ∧ bounded C ∧ C≠[] ∧
      exitCarry C.reverse 0=1 ∧ Z=phase38Scan C 0 0 ∧
      (a0=3 ∨ a0=12) ∧ (a1=3 ∨ a1=12) ∧
      (a2=8 ∨ a2=17) ∧
      phase38Scan (9::C) 0 6=15::Z := by
  have hstart : (7+exitCarry S.reverse 0)+1=8+exitCarry S.reverse 0 :=
    (Nat.add_right_comm 7 (exitCarry S.reverse 0) 1).trans rfl
  have hmap0 : phase38Scan S 1 (7+exitCarry S.reverse 0)=
      11::6::11::13::15::Z := h38
  obtain ⟨a0,A0,hS0,hA0,hi1,hcut1,hstate1⟩ :=
    o17_scan_normal_step S (6::11::13::15::Z) 1 (7+exitCarry S.reverse 0)
      8 11 hS (by decide) (by intro hn; cases hn)
      hstart (by decide) (by decide) hmap0
  obtain ⟨a1,A1,hS1,hA1,hi2,hcut2,hstate2⟩ :=
    o17_scan_normal_step A0 (11::13::15::Z) ((a0+1)/10)
      ((a0+exitCarry A0.reverse 0)%10) 3 6 hA0 hi1
      (by intro hn; cases hn) hstate1 (by decide) (by decide) hcut1.symm
  obtain ⟨a2,A2,hS2,hA2,hi3,hcut3,hstate3⟩ :=
    o17_scan_normal_step A1 (13::15::Z) ((a1+(a0+1)/10)/10)
      ((a1+exitCarry A1.reverse 0)%10) 3 11 hA1 hi2
      (by intro hn; cases hn) hstate2 (by decide) (by decide) hcut2.symm
  obtain ⟨a3,A3,hS3,hA3,hi4,hcut4,hstate4⟩ :=
    o17_scan_normal_step A2 (15::Z) ((a2+(a1+(a0+1)/10)/10)/10)
      ((a2+exitCarry A2.reverse 0)%10) 8 13 hA2 hi3
      (by intro hn; cases hn) hstate3 (by decide) (by decide) hcut3.symm
  obtain ⟨C,hA3word,hC,hi0,hCr,hCne,hZword⟩ :=
    phase38_excess_ten_exact_source A3 Z
      ((a3+(a2+(a1+(a0+1)/10)/10)/10)/10)
      ((a3+exitCarry A3.reverse 0)%10) 5 hA3 hi4 hstate4 hcut4.symm
  have hSword : S=a0::a1::a2::a3::9::C := by
    rw [hS0,hS1,hS2,hS3,hA3word]
  have ht : exitCarry (9::C).reverse 0=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hCr,Nat.reduceAdd,Nat.reduceDiv]
  have hpad : (a3+1)%10=6 := by
    simpa only [hA3word,ht,hi0,Nat.add_zero,Nat.reduceSub,Nat.reduceAdd]
      using hstate4
  have hFive : a3=5 := fifteen_previous_source a3
    ((a2+(a1+(a0+1)/10)/10)/10) hi3 hi0 hpad
  have ha0 : a0≤18 := hS a0 (by rw [hSword]; exact List.mem_cons_self)
  have ha1 : a1≤18 := hS a1 (by
    rw [hSword]
    exact List.mem_cons_of_mem a0 List.mem_cons_self)
  have ha2 : a2≤18 := hS a2 (by
    rw [hSword]
    exact List.mem_cons_of_mem a0 (List.mem_cons_of_mem a1 List.mem_cons_self))
  have hscan : phase38Scan (a0::a1::a2::a3::9::C) 1
      (7+exitCarry (a0::a1::a2::a3::9::C).reverse 0)=
      11::6::11::13::15::Z := by
    simpa only [hSword] using hmap0
  have ht3 : exitCarry (a3::9::C).reverse 0=0 := by
    rw [hFive]
    simp only [List.reverse_cons,exit_append,exitCarry,hCr,Nat.reduceAdd,Nat.reduceDiv]
  have hh3 := congrArg (fun R : List Nat => R.tail.tail.tail.headD 0) hscan
  simp only [phase38_scan_cons,List.tail_cons,List.headD_cons] at hh3
  rw [ht3] at hh3
  have hThird : a2=8 ∨ a2=17 := thirteen_five_source a2
    ((a1+(a0+1)/10)/10) ha2 hi2
    (by simpa only [hFive,Nat.add_zero] using hh3)
  have ht2 : exitCarry (a2::a3::9::C).reverse 0=a2/10 := by
    rw [List.reverse_cons,exit_append]
    change (a2+exitCarry (a3::9::C).reverse 0)/10=a2/10
    simp only [ht3,Nat.add_zero]
  have hh2 := congrArg (fun R : List Nat => R.tail.tail.headD 0) hscan
  simp only [phase38_scan_cons,List.tail_cons,List.headD_cons] at hh2
  rw [ht2] at hh2
  have hSecond : a1=3 ∨ a1=12 := eleven_eight_seventeen_source a1 a2
    ((a0+1)/10) ha1 hi1 hThird hh2
  have ht1 : exitCarry (a1::a2::a3::9::C).reverse 0=a1/10 := by
    rw [List.reverse_cons,exit_append]
    change (a1+exitCarry (a2::a3::9::C).reverse 0)/10=a1/10
    rw [ht2]
    rcases hSecond with rfl | rfl <;> rcases hThird with rfl | rfl <;> decide
  have hh1 := congrArg (fun R : List Nat => R.tail.headD 0) hscan
  simp only [phase38_scan_cons,List.tail_cons,List.headD_cons] at hh1
  rw [ht1] at hh1
  refine ⟨a0,a1,a2,C,?_,hC,hCne,hCr,hZword,
    three_exclusion_six_source a0 a1 ha0 hSecond hh1,hSecond,hThird,?_⟩
  · simpa only [hFive] using hSword
  · simp only [phase38_scan_cons,hCr,Nat.add_zero,Nat.reduceDiv,
      Nat.reduceMod,Nat.reduceAdd,←hZword]

private theorem aligned_seventeen_one (a s : Nat) (ha : a≤18) (hs : s≤1)
    (hr : (a+s)/10=1) (hh : a%10+(a+s)%10=17) : a=18 ∧ s=1 := by
  constructor <;> omega

private theorem aligned_seventeen_zero (a s : Nat) (hs : s≤1)
    (hr : (a+s)/10=0) (hh : a%10+(a+s)%10=17) : a=8 ∧ s=1 := by
  constructor <;> omega

private theorem aligned_five_zero (a s : Nat) (hs : s≤1)
    (hr : (a+s)/10=0) (hh : a%10+(a+s)%10=5) : a=2 ∧ s=1 := by
  constructor <;> omega

private theorem aligned_five_one (a s : Nat) (ha : a≤18) (hs : s≤1)
    (hr : (a+s)/10=1) (hh : a%10+(a+s)%10=5) : a=12 ∧ s=1 := by
  constructor <;> omega

private theorem aligned_nine_low_one (a s : Nat) (ha : a≤18) (hs : s≤1)
    (hr : (a+s)/10=1) (hh : (a+1)%10+(a+s)%10=9) : a=14 ∧ s=0 := by
  constructor <;> omega

theorem phase37_thirteen_fifteen_inverse_prefixes
    (U T C : List Nat) (a0 a1 a2 : Nat)
    (hU : bounded U) (hT : bounded T) (hTr : exitCarry T.reverse 0=0)
    (ha0 : a0=3 ∨ a0=12) (ha1 : a1=3 ∨ a1=12)
    (ha2 : a2=8 ∨ a2=17)
    (hmap : N152CarrySeparation.NeutralRunInverse.aligned T 0 0=a0::a1::a2::5::9::C)
    (h36 : phase18Prefix U=(8::T)++[4]) :
    a0=12 ∧ a1=12 ∧ a2=17 ∧
      ∃ D, T=6::6::8::12::14::D ∧ bounded D ∧
        exitCarry D.reverse 0=0 ∧ N152CarrySeparation.NeutralRunInverse.aligned D 1 0=C := by
  obtain ⟨a,A,hTword,ha,hA,hs,hq,hh,hcut⟩ :=
    aligned_zero_cons_inverse T (a1::a2::5::9::C) a0 0 hT hTr hmap
  rcases three_exclusion_three_twelve_inverse a (exitCarry A.reverse 0) a0
    hs hq hh ha0 with hOne | hSix
  · exact False.elim (phase36_eight_one_impossible U A hU
      (by simpa only [hTword,hOne.1] using h36))
  · have hAmap : N152CarrySeparation.NeutralRunInverse.aligned A 0 0=a1::a2::5::9::C := by
      simpa only [hSix.1,Nat.reduceDiv] using hcut
    obtain ⟨b,B,hAword,hb,hB,ht,hbq,hbh,hBcut⟩ :=
      aligned_zero_cons_inverse A (a2::5::9::C) a1 0 hA hSix.2.1 hAmap
    rcases three_exclusion_three_twelve_inverse b (exitCarry B.reverse 0) a1
      ht hbq hbh ha1 with hOneB | hSixB
    · have hBmap : N152CarrySeparation.NeutralRunInverse.aligned B 0 0=a2::5::9::C := by
        simpa only [hOneB.1,Nat.reduceDiv] using hBcut
      obtain ⟨c,E,hBword,hc,hE,hu,hcq,hch,hEcut⟩ :=
        aligned_zero_cons_inverse B (5::9::C) a2 1 hB hOneB.2.1 hBmap
      have hbound : c≤10 := phase36_eight_six_one_head_bound U E c hU
        (by simpa only [hTword,hSix.1,hAword,hOneB.1,hBword] using h36)
      rcases ha2 with hEight | hSeventeen
      · have hc14 := three_exclusion_eight_one_inverse c (exitCarry E.reverse 0)
          hc hu hcq (by simpa only [hEight] using hch)
        omega
      · have hc18 := aligned_seventeen_one c (exitCarry E.reverse 0)
          hc hu hcq (by simpa only [hSeventeen] using hch)
        omega
    · have hBmap : N152CarrySeparation.NeutralRunInverse.aligned B 0 0=a2::5::9::C := by
        simpa only [hSixB.1,Nat.reduceDiv] using hBcut
      obtain ⟨c,E,hBword,hc,hE,hu,hcq,hch,hEcut⟩ :=
        aligned_zero_cons_inverse B (5::9::C) a2 0 hB hSixB.2.1 hBmap
      rcases ha2 with hEight | hSeventeen
      · have hc4 := three_exclusion_eight_zero_inverse c (exitCarry E.reverse 0)
          hu hcq (by simpa only [hEight] using hch)
        have hEmap : N152CarrySeparation.NeutralRunInverse.aligned E 0 0=5::9::C := by
          simpa only [hc4.1,Nat.reduceDiv] using hEcut
        obtain ⟨d,F,hEword,hd,hF,hv,hdq,hdh,hFcut⟩ :=
          aligned_zero_cons_inverse E (9::C) 5 0 hE hc4.2 hEmap
        have hd2 := aligned_five_zero d (exitCarry F.reverse 0) hv hdq hdh
        have hbound : 9≤d := phase36_eight_six_six_four_head_bound U F d hU
          (by simpa only [hTword,hSix.1,hAword,hSixB.1,hBword,hc4.1,hEword]
            using h36)
        omega
      · have hc8 := aligned_seventeen_zero c (exitCarry E.reverse 0)
          hu hcq (by simpa only [hSeventeen] using hch)
        have hEmap : N152CarrySeparation.NeutralRunInverse.aligned E 0 0=5::9::C := by
          simpa only [hc8.1,Nat.reduceDiv] using hEcut
        obtain ⟨d,F,hEword,hd,hF,hv,hdq,hdh,hFcut⟩ :=
          aligned_zero_cons_inverse E (9::C) 5 1 hE hc8.2 hEmap
        have hd12 := aligned_five_one d (exitCarry F.reverse 0) hd hv hdq hdh
        have hFmap : N152CarrySeparation.NeutralRunInverse.aligned F 1 0=9::C := by
          simpa only [hd12.1,Nat.reduceDiv] using hFcut
        cases F with
        | nil =>
          have hbad : ([] : List Nat)=9::C := by
            simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,List.zipWith_nil_left]
              using hFmap
          cases hbad
        | cons e D =>
          have heBound : e≤18 := hF e List.mem_cons_self
          have hD : bounded D := fun x hx => hF x (List.mem_cons_of_mem e hx)
          have hsD : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
            (fun x hx => hD x (List.mem_reverse.mp hx))
          have hrD : (e+exitCarry D.reverse 0)/10=1 := by
            simpa only [List.reverse_cons,exit_append,exitCarry] using hd12.2
          have he := List.cons.inj ((N152CarrySeparation.NeutralRunInverse.aligned_cons e D 1 0).symm.trans hFmap)
          have he14 := aligned_nine_low_one e (exitCarry D.reverse 0)
            heBound hsD hrD he.1
          refine ⟨hSix.2.2,hSixB.2.2,hSeventeen,D,?_,hD,he14.2,?_⟩
          · rw [hTword,hSix.1,hAword,hSixB.1,hBword,hc8.1,hEword,hd12.1,he14.1]
          · simpa only [he14.1,Nat.reduceAdd,Nat.reduceDiv] using he.2

abbrev ThirteenFifteenActualEarlierTrace
    (Q : Nat → List Nat) (Z : List Nat) : Prop :=
  ∃ C D : List Nat,
    Q 37=8::6::6::8::12::14::D ∧
    Q 38=(12::12::17::5::9::C)++[8] ∧
    bounded C ∧ bounded D ∧ C≠[] ∧
    exitCarry C.reverse 0=1 ∧ exitCarry D.reverse 0=0 ∧
    C=N152CarrySeparation.NeutralRunInverse.aligned D 1 0 ∧ Z=phase38Scan C 0 0

theorem actual_phase39_thirteen_fifteen_earlier_sources
    (Q : Nat → List Nat) (hEarly : PhaseThirtyOneThirtyEightTrace Q)
    (h37 : PhaseThirtySevenFortyTerminalTrace Q)
    (Z : List Nat) (hQ39word : Q 39=11::6::11::13::15::Z) :
    ThirteenFifteenActualEarlierTrace Q Z := by
  obtain ⟨T37,S38,L39,hQ37,hT37,hT37ne,hT37f,hT37r,hS38word,
    hS38,hQ38,hL39word,hL39,hQ39actual,hRest37⟩ := h37
  have h38 : phase8Prefix S38 8=11::6::11::13::15::Z :=
    hL39word.symm.trans (hQ39actual.symm.trans hQ39word)
  obtain ⟨a0,a1,a2,C,hSword,hC,hCne,hCr,hZword,ha0,ha1,ha2,hcut⟩ :=
    phase38_thirteen_fifteen_source_prefix S38 Z hS38 h38
  have h36 : phase18Prefix (Q 36)=(8::T37)++[4] := by
    simpa only [hQ37] using hEarly.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨ha012,ha112,ha217,D,hTshape,hD,hDr,hCword⟩ :=
    phase37_thirteen_fifteen_inverse_prefixes (Q 36) T37 C a0 a1 a2
      hEarly.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hT37 hT37r
      ha0 ha1 ha2 (hS38word.symm.trans hSword) h36
  refine ⟨C,D,?_,?_,hC,hD,hCne,hCr,hDr,hCword.symm,hZword⟩
  · simpa only [hTshape] using hQ37
  · simpa only [hSword,ha012,ha112,ha217] using hQ38

theorem returning_phase39_thirteen_fifteen_earlier_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (Z : List Nat) (hQ39word : Q 39=11::6::11::13::15::Z) :
    (PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtySevenFortyTerminalTrace Q) ∧
      ThirteenFifteenActualEarlierTrace Q Z := by
  have hKeep := returning_phase37_forty_terminal_trace Q h
  exact ⟨hKeep,actual_phase39_thirteen_fifteen_earlier_sources
    Q hKeep.1 hKeep.2 Z hQ39word⟩

#print axioms phase38_thirteen_fifteen_source_prefix
#print axioms phase37_thirteen_fifteen_inverse_prefixes
#print axioms actual_phase39_thirteen_fifteen_earlier_sources
#print axioms returning_phase39_thirteen_fifteen_earlier_sources
end PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenSources
end UniformCapLeftTailDynamics
