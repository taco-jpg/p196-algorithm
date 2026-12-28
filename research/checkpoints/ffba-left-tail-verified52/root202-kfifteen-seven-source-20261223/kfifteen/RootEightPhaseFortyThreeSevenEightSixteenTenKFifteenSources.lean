import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenTenLateSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourEight
import Lean.PrivateName

/-! The actual fifth15 branch retains the complete TenLate trace.
The existing phase38/40/42 four-source chain and private scalar lemmas are
reused on identical words. New bounds join the remaining phase44 rows.
SOURCE_ONLY_UNCOMPILED: native admission is still required. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseEightSixteenPrefix
open PhaseThirtyNinePrefixFilters
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenSevenPreimages
open PhaseFortyThreeSevenSevenNoEight PhaseFortyThreeSevenPhaseFortySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeSevenEightElevenOneSixteenPhaseFortyFour
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources PhaseFortyThreeSevenEightFollowingSources
open PhaseFortyThreeSevenSixReverseZero PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenSixZeroLateHeads
open PhaseFortyThreeSevenEightTwelveBound PhaseFortyThreeSevenEightTenFollowing
open PhaseFortyThreeSevenSixZeroLateRepeated PhaseFortyThreeSevenEightSixRemainingRows
open PhaseFortyThreeSevenEightElevenZeroFollowing
open PhaseFortyThreeSevenEightElevenZeroLower PhaseFortyThreeSevenEightElevenZeroExclusion
open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenSixZeroLateThirteen
open PhaseFortyThreeSevenEightElevenOneThirteen
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows
open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
open PhaseFortyThreeSevenEightElevenOneNineSeventeen
open PhaseFortyThreeSevenEightElevenOneSixteenRemaining
open PhaseFortyThreeSevenSixRefined PhaseFortyNineSevenNineExclusion
open PhaseFortyThreeTwoSameJ
open PhaseFortyThreeSevenEightSixteenEarlierPreimages
open PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyFour
open PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyTwo
open PhaseFortyThreeSevenEightElevenOneMiddleSeventeenExclusion
open PhaseFortyThreeSevenEightElevenOneSixteenSeventeenExclusion
open PhaseFortyThreeSevenEightSeventeenExclusion
open PhaseFortyThreeSevenEightSixteenElevenFollowing
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPredecessor
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeExclusion
open PhaseFortyThreeSevenEightSixteenElevenThirteenSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenPredecessor
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpening
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpeningThirteenExclusion
open PhaseFortyThreeSevenEightSixteenElevenTenFifteenSources
open PhaseFortyThreeSevenEightSixteenLateOpeningSources
open PhaseFortyThreeSevenEightElevenOneSixteen
open PhaseFortyThreeSevenEightSixteenLateEarlierHeads
open PhaseFortyThreeSevenEightSixteenLateFifteenEightHeads
open PhaseFortyThreeSevenEightSixteenLateFifteenEightForced
open PhaseFortyThreeSevenEightSixteenLateFifteenEightEarlierNext
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenSources
open PhaseThirtyThreeTwelveCoupledTrace PhaseThirtyFourThirtySixCommonSources
open PhaseThirtyFourThirtySixFifthEighteen PhaseThirtyFourFifthEighteenPreimages
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtyFourThirtyEightFifteenEightPrefixes
open PhaseEighteenPrefix PhaseThirtyTwoPrefix
open PhaseFortyThreeSevenEightSixteenLateFifteenEightEarlierSixteen
open PhaseThirtyThirtyEightFifteenEightExclusion PhaseTwentyEightPrefix
open PhaseFortyThreeSevenEightSixteenLateFifteenEightEarlierExclusion
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenFollowing
open PhaseFortyThreeSevenEightSixteenLateFifteenThreeSources
open PhaseFortyThreeSevenEightSixteenLateFifteenThreeResidual
open PhaseThirtyThirtyEightFifteenThreeExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000



open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenSources
open PhaseFortyThreeSevenEightSixteenLateFifteenExclusion

open PhaseFortyThreeSevenEightSixteenLateTenSources
open PhaseFortyThreeSevenEightSixteenLateTenThirteenExclusion
open PhaseFortyThreeSevenEightSixteenLateTenFourteenExclusion

open PhaseFortyThreeSevenEightSixteenTenHighSources

open PhaseFortyThreeSevenEightSixteenTenOnly
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenKTenSources

open PhaseFortyThreeSevenEightSixteenTenLateSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourThree
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourEight

namespace PhaseFortyThreeSevenEightSixteenTenKFifteenSources

macro "ffba_kfifteen_prefix_remainders" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenTenKTenSources
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenKTenSources.prefix_remainders))

macro "ffba_kfifteen_zero_eleven_sources" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenTenKTenSources
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenKTenSources.zero_eleven_sources))

macro "ffba_kfifteen_phase40_head_upper" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourThree
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourThree.phase40_remainder_head_le))

private theorem seven_fifteen_coefficients (m e : Nat)
    (hm : m≤18) (he : e≤1)
    (h : (m+1)%10+7+(m+e)/10=15) : m=7 ∨ m=16 := by
  by_cases hsmall : m≤8
  · exact Or.inl (by omega)
  · by_cases hboundary : m=9
    · omega
    · have hm10 : 10≤m := by omega
      exact Or.inr (by omega)

private theorem high_seven_sixteen_fifteen_sources (y z m : Nat)
    (hy : y≤18) (hz : z≤1) (hquot : (y+z)/10=1)
    (hm : m=y%10+(y+z)%10) (hset : m=7 ∨ m=16) :
    (y=13 ∧ z=1 ∧ m=7) ∨ (y=18 ∧ z=0 ∧ m=16) := by
  have hy9 : 9≤y := by omega
  by_cases hboundary : y=9
  · have hz1 : z=1 := by omega
    have hm9 : m=9 := by omega
    rcases hset with hseven | hsixteen <;> omega
  · have hy10 : 10≤y := by omega
    have hlinear : m+20=2*y+z := by omega
    rcases hset with hseven | hsixteen
    · exact Or.inl ⟨by omega,by omega,hseven⟩
    · exact Or.inr ⟨by omega,by omega,hsixteen⟩

theorem phase42_eight_fifteen_complete (H : List Nat) (m : Nat)
    (hH : bounded H) (hm : m=7 ∨ m=16) :
    phase42AfterFifteen (12::17::m::H)=
      9::11::15::phase42EightTenRemainder H m := by
  have hr : exitCarry H.reverse 0≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hcases : exitCarry H.reverse 0=0 ∨ exitCarry H.reverse 0=1 := by omega
  rcases hm with rfl | rfl <;> rcases hcases with hc | hc
  all_goals
    simp only [phase42AfterFifteen,phase42EightTenRemainder,digits,exitCarry,
      phase39_prefix_reverse_digits,N152CarrySeparation.NeutralRunInverse.digits_append,
      List.reverse_append,List.reverse_nil,List.nil_append,List.singleton_append,List.reverse_cons,exit_append,
      List.cons_append,List.zipWith_cons_cons,hc,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.add_assoc]

theorem phase42_kfifteen_eight_sources
    (X N R : List Nat) (hX : bounded X) (hN : bounded N)
    (hXr : exitCarry X.reverse 1=0)
    (hNword : N=N152CarrySeparation.NeutralRunInverse.aligned (6::X) 0 1)
    (h42 : phase42AfterFifteen N=(9::11::15::R)++[4])
    (hNotFour : X.headD 0≠4) :
    ∃ (y m : Nat) (Z H : List Nat),
      X=8::y::Z ∧ N=12::17::m::H ∧ bounded Z ∧ bounded H ∧
      H=N152CarrySeparation.NeutralRunInverse.aligned Z 1 1 ∧
      ((y=13 ∧ exitCarry Z.reverse 1=1 ∧ m=7) ∨
        (y=18 ∧ exitCarry Z.reverse 1=0 ∧ m=16)) ∧
      phase42EightTenRemainder H m=R++[4] := by
  have hXne : X≠[] := by
    intro hn
    have hh : (1:Nat)=0 := by simpa only [hn,List.reverse_nil,exitCarry] using hXr
    exact (by decide : (1:Nat)≠0) hh
  obtain ⟨x,Y,hXshape⟩ := List.exists_cons_of_ne_nil hXne
  have hx : x≤18 := hX x (by rw [hXshape]; exact List.mem_cons_self)
  have hY : bounded Y := by
    intro a ha
    exact hX a (by rw [hXshape]; exact List.mem_cons_of_mem x ha)
  let q := exitCarry Y.reverse 1
  have hq : q≤1 := exit_bound Y.reverse 1 (by decide)
    (fun a ha => hY a (List.mem_reverse.mp ha))
  have hXquot : (x+q)/10=0 := by
    simpa only [hXshape,List.reverse_cons,exit_append,exitCarry,q] using hXr
  have hx0 : x/10=0 := by omega
  let m0 := x%10+(x+q)%10
  let G := N152CarrySeparation.NeutralRunInverse.aligned Y 0 1
  have hNfirst : N=12::N152CarrySeparation.NeutralRunInverse.aligned X 0 1 := by
    simpa only [aligned_cons,hXr,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] using hNword
  have hNshape : N=12::m0::G := by
    rw [hNfirst,hXshape,aligned_cons]
    simpa only [Nat.add_zero,hx0,m0,q,G]
  have hG : bounded G := by
    intro a ha
    exact hN a (by rw [hNshape]; exact List.mem_cons_of_mem 12
      (List.mem_cons_of_mem m0 ha))
  have hTail : bounded (m0::G) := by
    intro a ha
    exact hN a (by rw [hNshape]; exact List.mem_cons_of_mem 12 ha)
  have hTailr : exitCarry (m0::G).reverse 0≤1 :=
    exit_bound (m0::G).reverse 0 (by decide)
      (fun a ha => hTail a (List.mem_reverse.mp ha))
  have hGr : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have h12 := (ffba_kfifteen_prefix_remainders (exitCarry (m0::G).reverse 0) hTailr).2.1
  have hSecond0 : (m0+1)%10+2+exitCarry (m0::G).reverse 0=11 := by
    simpa only [hNshape,phase42AfterFifteen,digits,
      phase39_prefix_reverse_digits,List.cons_append,List.zipWith_cons_cons,
      List.tail_cons,List.headD_cons,h12,Nat.reduceAdd,Nat.reduceDiv,
      Nat.add_assoc] using congrArg (fun A : List Nat => A.tail.headD 0) h42
  have hSecond : (m0+1)%10+2+(m0+exitCarry G.reverse 0)/10=11 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hSecond0
  have hFirst := ffba_kfifteen_zero_eleven_sources x q m0 (exitCarry G.reverse 0)
    hx hq hGr hXquot rfl hSecond
  have hEight : x=8 ∧ q=1 ∧ m0=17 := by
    rcases hFirst with hFour | hEight
    · exact False.elim (hNotFour (by simpa only [hXshape,List.headD_cons] using hFour.1))
    · exact hEight
  have hYr : exitCarry Y.reverse 1=1 := hEight.2.1
  have hNfull : N=12::17::G := by simpa only [hEight.2.2] using hNshape
  have hYne : Y≠[] := by
    intro hn
    have hGnil : G=[] := by
      simp only [G,hn,N152CarrySeparation.NeutralRunInverse.aligned,
        digits,List.reverse_nil,List.zipWith_nil_left]
    have hNnil : N=[12,17] := by simpa only [hGnil] using hNfull
    have hh : ([] : List Nat)=R++[4] := by
      simpa only [hNnil,phase42AfterFifteen,digits,exitCarry,
        List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
        List.zipWith_cons_cons,List.zipWith_nil_left,List.tail_cons,List.tail_nil,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using
        congrArg (fun A : List Nat => A.tail.tail.tail) h42
    cases R <;> cases hh
  obtain ⟨y,Z,hYshape⟩ := List.exists_cons_of_ne_nil hYne
  have hy : y≤18 := hY y (by rw [hYshape]; exact List.mem_cons_self)
  have hZ : bounded Z := by
    intro a ha
    exact hY a (by rw [hYshape]; exact List.mem_cons_of_mem y ha)
  have hz : exitCarry Z.reverse 1≤1 := exit_bound Z.reverse 1 (by decide)
    (fun a ha => hZ a (List.mem_reverse.mp ha))
  have hYquot : (y+exitCarry Z.reverse 1)/10=1 := by
    simpa only [hYshape,List.reverse_cons,exit_append,exitCarry] using hYr
  let m := y%10+(y+exitCarry Z.reverse 1)%10
  let H := N152CarrySeparation.NeutralRunInverse.aligned Z (y/10) 1
  have hGshape : G=m::H := by
    dsimp only [G]
    rw [hYshape,aligned_cons] <;>
      simpa only [Nat.add_zero,m,H]
  have hm : m≤18 := hG m (by rw [hGshape]; exact List.mem_cons_self)
  have hH : bounded H := by
    intro a ha
    exact hG a (by rw [hGshape]; exact List.mem_cons_of_mem m ha)
  have he : exitCarry H.reverse 0≤1 := exit_bound H.reverse 0 (by decide)
    (fun a ha => hH a (List.mem_reverse.mp ha))
  have hGquot : (m+exitCarry H.reverse 0)/10≤1 := by
    simpa only [hGshape,List.reverse_cons,exit_append,exitCarry] using hGr
  have h17 := (ffba_kfifteen_prefix_remainders ((m+exitCarry H.reverse 0)/10) hGquot).2.2
  have hThird : (m+1)%10+7+(m+exitCarry H.reverse 0)/10=15 := by
    simpa only [hNfull,hGshape,phase42AfterFifteen,digits,
      phase39_prefix_reverse_digits,N152CarrySeparation.NeutralRunInverse.digits_append,
      List.reverse_append,List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append,List.zipWith_cons_cons,
      List.tail_cons,List.headD_cons,List.reverse_cons,exit_append,exitCarry,
      h17,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_assoc] using
        congrArg (fun A : List Nat => A.tail.tail.headD 0) h42
  have hmset := seven_fifteen_coefficients m (exitCarry H.reverse 0) hm he hThird
  have hRows := high_seven_sixteen_fifteen_sources y (exitCarry Z.reverse 1) m
    hy hz hYquot rfl hmset
  have hi : y/10=1 := by
    rcases hRows with hThirteen | hEighteen
    · simp only [hThirteen.1,Nat.reduceDiv]
    · simp only [hEighteen.1,Nat.reduceDiv]
  have hHword : H=N152CarrySeparation.NeutralRunInverse.aligned Z 1 1 := by
    dsimp only [H]
    rw [hi]
  have hNlast : N=12::17::m::H := by simpa only [hGshape] using hNfull
  have hcut : phase42EightTenRemainder H m=R++[4] := by
    have hh := congrArg (fun A : List Nat => A.tail.tail.tail)
      ((phase42_eight_fifteen_complete H m hH hmset).symm.trans
        (by simpa only [hNlast] using h42))
    simpa only [List.cons_append,List.tail_cons] using hh
  refine ⟨y,m,Z,H,?_,hNlast,hZ,hH,hHword,hRows,hcut⟩
  simpa only [hEight.1,hYshape] using hXshape


theorem four_eight_remainder_head_lower (H : List Nat) :
    6≤(phase42FourEightRemainder H).headD 0 := by
  cases H with
  | nil => decide
  | cons a A =>
    change 6≤(a+1)%10+(6+exitCarry (a::A).reverse 0)
    omega

theorem eight_seven_remainder_head_lower
    (H : List Nat) (hH : bounded H) :
    7≤(phase42EightTenRemainder H 7).headD 0 := by
  have hr : exitCarry H.reverse 0≤1 :=
    exit_bound H.reverse 0 (by decide)
      (fun x hx => hH x (List.mem_reverse.mp hx))
  have hpad : (7+exitCarry H.reverse 0)%10=7+exitCarry H.reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  cases H with
  | nil => decide
  | cons a A =>
    change 7≤a%10+(7+exitCarry (a::A).reverse 0)%10
    rw [hpad]
    omega

theorem phase38_phase40_phase42_four_six_lower
    (R38 P D X N R : List Nat)
    (hR38 : bounded R38) (hP : bounded P) (hD : bounded D)
    (hX : bounded X) (hN : bounded N) (hR : bounded R)
    (hRne : R≠[]) (hRr : exitCarry R.reverse 0=0)
    (hPr : exitCarry P.reverse 1=1) (hDword : D=aligned P 1 1)
    (h38 : PhaseEightSixteenPrefix.phase8Prefix R38 8=11::6::10::P)
    (h40 : phase40FourteenTail 1 D=X++[10])
    (hNword : N=aligned (6::X) 0 1)
    (h42 : phase42AfterFifteen N=(9::11::15::R)++[4])
    (hXhead : X.headD 0=4) : 6≤R.headD 0 := by
  obtain ⟨y,Z,hXshape,hZ,hRows⟩ :=
    phase42_four_fifteen_rows X N R hX hN hNword h42 hXhead
  have hNotThree : X.tail.headD 0≠3 := by
    intro hThree
    have hy3 : y=3 := by
      simpa only [hXshape,List.tail_cons,List.headD_cons] using hThree
    have hXfull : X=4::3::Z := by simpa only [hy3] using hXshape
    have h40full : phase40FourteenTail 1 D=(4::3::Z)++[10] := by
      simpa only [hXfull] using h40
    have hNfull : N=aligned (6::4::3::Z) 0 1 := by
      simpa only [hXfull] using hNword
    exact phase38_phase40_phase42_four_three_impossible
      R38 P D Z N R hR38 hP hD hZ hN hR hRne hRr hPr hDword
        h38 h40full hNfull h42
  obtain ⟨Z0,H,hXfull,hZ0,hZne,hZr,hHword,hH,hNfull,hCut,hUpper⟩ :=
    phase42_four_eight_zero_sources X N R hX hN hR hRne hRr
      hNword h42 hXhead hNotThree
  obtain ⟨r,R0,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hLower := four_eight_remainder_head_lower H
  simpa only [hCut,hRshape,List.cons_append,List.headD_cons] using hLower

theorem phase40_phase42_eight_seven_lower
    (P D X N R : List Nat)
    (hP : bounded P) (hD : bounded D) (hX : bounded X) (hN : bounded N)
    (hRne : R≠[]) (hPr : exitCarry P.reverse 1=1)
    (hDword : D=aligned P 1 1)
    (h40 : phase40FourteenTail 1 D=X++[10])
    (hXr : exitCarry X.reverse 1=0)
    (hNword : N=aligned (6::X) 0 1)
    (h42 : phase42AfterFifteen N=(9::11::15::R)++[4])
    (hNo17 : P.headD 0≠17) (hNotFour : X.headD 0≠4) :
    7≤R.headD 0 := by
  obtain ⟨y,m,Z,H,hXshape,hNshape,hZ,hH,hHword,hRows,h42cut⟩ :=
    phase42_kfifteen_eight_sources X N R hX hN hXr hNword h42 hNotFour
  have h40eight : phase40FourteenTail 1 D=(8::y::Z)++[10] := by
    simpa only [hXshape] using h40
  obtain ⟨U,B,hPshape,hDshape,hU,hB,hUr,hBword,hBcut⟩ :=
    phase40_eight_thirteen_predecessor P D (y::Z) hP hD hPr
      hDword h40eight hNo17
  have hBr : exitCarry B.reverse 1≤1 :=
    exit_bound B.reverse 1 (by decide)
      (fun x hx => hB x (List.mem_reverse.mp hx))
  have hPad : (7+exitCarry B.reverse 1)%10≤8 := by omega
  have hHead :
      (phase40FourRemainder B 0 ((7+exitCarry B.reverse 1)%10)).headD 0=y := by
    simpa only [List.cons_append,List.headD_cons] using
      congrArg (fun L : List Nat => L.headD 0) hBcut
  have hUpper := ffba_kfifteen_phase40_head_upper B 0
    ((7+exitCarry B.reverse 1)%10) (by decide)
  have hy17 : y≤17 := by omega
  have hm7 : m=7 := by
    rcases hRows with h13 | h18
    · exact h13.2.2
    · have hy18 : y=18 := h18.1
      omega
  have h42seven : phase42EightTenRemainder H 7=R++[4] := by
    simpa only [hm7] using h42cut
  obtain ⟨r,R0,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hLower := eight_seven_remainder_head_lower H hH
  simpa only [h42seven,hRshape,List.cons_append,List.headD_cons] using hLower

private theorem low_rows_six_lower (r t e p : Nat)
    (hRows : TenPhase44LowRows r t e p) (hr : 6≤r) :
    r=7 ∧ t=0 ∧ e=15 ∧ p=8 := by
  rcases hRows with h0 | h1 | h2 | h4 | h5 | h7
  · have hh : r=0 := h0.1
    omega
  · have hh : r=0 := h1.1
    omega
  · have hh : r=2 := h2.1
    omega
  · have hh : r=4 := h4.1
    omega
  · have hh : r=5 := h5.1
    omega
  · exact h7

abbrev TenKFifteenSevenFacts (Q : Nat → List Nat) : Prop :=
  (Q 43).tail.tail.tail.tail.headD 0=15 →
    (Q 43).tail.tail.tail.tail.tail.headD 0=7 ∧
    exitCarry (Q 43).tail.tail.tail.tail.tail.tail.reverse 0=0 ∧
    (Q 44).tail.tail.tail.tail.tail.headD 0=15 ∧
    (Q 45).tail.tail.tail.tail.tail.headD 0=8

abbrev SixteenTenKFifteenTrace (Q : Nat → List Nat) : Prop :=
  SixteenTenLateTrace Q ∧ TenKFifteenSevenFacts Q

theorem sixteen_ten_kfifteen_sources
    (Q : Nat → List Nat) (hLate : SixteenTenLateTrace Q) :
    SixteenTenKFifteenTrace Q := by
  refine ⟨hLate,?_⟩
  intro hFifteen
  have hTen : SixteenTenOnlyTrace Q := hLate.1
  have hOnly : SixteenThirteenOnlyTrace Q := hTen.1.1
  have hSources : MiddleThirteenTenSourceTrace Q := hTen.1.2.1
  have h37 : PhaseThirtySevenFortyTerminalTrace Q := hOnly.2.1.2.2.2.1
  have hNo17 : (Q 39).tail.tail.tail.headD 0≠17 := hTen.1.2.2.1
  have hLowRows :
      TenPhase44LowRows ((Q 43).tail.tail.tail.tail.tail.headD 0)
        (exitCarry (Q 43).tail.tail.tail.tail.tail.tail.reverse 0)
        ((Q 44).tail.tail.tail.tail.tail.headD 0)
        ((Q 45).tail.tail.tail.tail.tail.headD 0) := by
    rcases hLate.2.2.1 with h10 | h15
    · have hTenHead : (Q 43).tail.tail.tail.tail.headD 0=10 := h10.1
      omega
    · exact h15.2
  obtain ⟨P,D,X,N,K,A,S,R,E,k,a,hQ39,hQ40,hQ41,hQ42,hQ43,hQ44,hQ45,
    hKshape,hAshape,hP,hD,hX,hN,hK,hA,hS,hR,hE,hDword,hPr,h40,hNword,
    hXr,h42,hKf,hKr,hAword,hEword,hRne,hRf,hSf,hSr,hSne,hRows,h44⟩ := hSources
  have hk : k=15 := by
    simpa only [hQ43,hKshape,List.tail_cons,List.headD_cons] using hFifteen
  have hRr : exitCarry R.reverse 0=0 := by
    rcases hRows with h10 | h15
    · have hk10 : k=10 := h10.1
      omega
    · exact h15.2.1
  have h42full : phase42AfterFifteen N=(9::11::15::R)++[4] := by
    simpa only [hKshape,hk] using h42
  have hPNo17 : P.headD 0≠17 := by
    simpa only [hQ39,List.tail_cons] using hNo17
  have hRlower : 6≤R.headD 0 := by
    by_cases hFour : X.headD 0=4
    · obtain ⟨T37,R38,L39,hQ37,hT37,hT37ne,hT37f,hT37r,hR38word,
        hR38,hQ38,hL39word,hL39,hQ39actual,hRest37⟩ := h37
      have h38full : PhaseEightSixteenPrefix.phase8Prefix R38 8=11::6::10::P :=
        hL39word.symm.trans (hQ39actual.symm.trans hQ39)
      exact phase38_phase40_phase42_four_six_lower
        R38 P D X N R hR38 hP hD hX hN hR hRne hRr hPr
          hDword h38full h40 hNword h42full hFour
    · exact Nat.le_trans (by decide : (6:Nat)≤7)
        (phase40_phase42_eight_seven_lower P D X N R hP hD hX hN
          hRne hPr hDword h40 hXr hNword h42full hPNo17 hFour)
  have hActualLower : 6≤(Q 43).tail.tail.tail.tail.tail.headD 0 := by
    simpa only [hQ43,hKshape,List.tail_cons] using hRlower
  exact low_rows_six_lower _ _ _ _ hLowRows hActualLower

theorem returning_phase43_seven_eight_sixteen_ten_kfifteen
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    ((
    (
    (    (   (
(
(
((((
(
((((  (((((
    (
    (
    (
    (((((((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroFollowingTrace Q ∧
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[])
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroJointTrace Q ∧ False)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        (
    SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenOneFollowingTrace Q ∧
      9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
      (Q 49).tail.tail.tail.headD 0≠13 ∧
      4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13
        ) ∧ (
    SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q
        ))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      ElevenOneThirteenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenPreimageJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenRemainingJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenRemainingJoinedTrace Q ∧ SevenSevenEarlierTrace Q ∧
        SixteenPhase44Trace Q)) ∧
    ((((((PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
    (PhaseThirtyOneThirtyEightTrace Q ∧ PhaseThirtySevenFortyTerminalTrace Q) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 45).tail.tail.tail.headD 0=13 → SixteenThirteenPhase38Trace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenThirteenOnlyTrace Q)) ∧ (Q 45).tail.tail.tail.headD 0≠17
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenThirteenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenTenFifteenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateOpeningTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateEarlierTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      (Q 39).tail.tail.tail.tail.headD 0=15 →
      (Q 39).tail.tail.tail.tail.tail.headD 0=8 →
      SixteenFifteenEightEarlierSixteenTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      (Q 39).tail.tail.tail.tail.headD 0=15 →
      (Q 39).tail.tail.tail.tail.tail.headD 0=8 → False)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      (Q 39).tail.tail.tail.tail.headD 0=15 →
      SixteenElevenLateFifteenThreeTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      SixteenElevenLateFifthTenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateTenSourceTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0≠11)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenOnlyTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenLateTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKFifteenTrace Q) := by
  have hKeep :=
    PhaseFortyThreeSevenEightSixteenTenLateSources.returning_phase43_seven_eight_sixteen_ten_late Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16
  exact sixteen_ten_kfifteen_sources Q (hKeep.2 h11 hone h16)

theorem returning_phase12_two_second9_seven_eight_sixteen_ten_kfifteen
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    ((
    (
    (    (   (
(
(
((((
(
((((  (((((
    (
    (
    (
    (((((((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroFollowingTrace Q ∧
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[])
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroJointTrace Q ∧ False)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        (
    SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenOneFollowingTrace Q ∧
      9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
      (Q 49).tail.tail.tail.headD 0≠13 ∧
      4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13
        ) ∧ (
    SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q
        ))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      ElevenOneThirteenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenPreimageJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenRemainingJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenRemainingJoinedTrace Q ∧ SevenSevenEarlierTrace Q ∧
        SixteenPhase44Trace Q)) ∧
    ((((((SecondNineContinuationTrace Q ∧
      PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
    (PhaseThirtyOneThirtyEightTrace Q ∧ PhaseThirtySevenFortyTerminalTrace Q) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 45).tail.tail.tail.headD 0=13 → SixteenThirteenPhase38Trace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenThirteenOnlyTrace Q)) ∧ (Q 45).tail.tail.tail.headD 0≠17
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenThirteenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenTenFifteenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateOpeningTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateEarlierTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      (Q 39).tail.tail.tail.tail.headD 0=15 →
      (Q 39).tail.tail.tail.tail.tail.headD 0=8 →
      SixteenFifteenEightEarlierSixteenTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      (Q 39).tail.tail.tail.tail.headD 0=15 →
      (Q 39).tail.tail.tail.tail.tail.headD 0=8 → False)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      (Q 39).tail.tail.tail.tail.headD 0=15 →
      SixteenElevenLateFifteenThreeTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      SixteenElevenLateFifthTenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateTenSourceTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0≠11)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenOnlyTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenLateTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKFifteenTrace Q) := by
  have hKeep :=
    PhaseFortyThreeSevenEightSixteenTenLateSources.returning_phase12_two_second9_seven_eight_sixteen_ten_late Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16
  exact sixteen_ten_kfifteen_sources Q (hKeep.2 h11 hone h16)

#print axioms phase42_eight_fifteen_complete
#print axioms phase42_kfifteen_eight_sources
#print axioms four_eight_remainder_head_lower
#print axioms eight_seven_remainder_head_lower
#print axioms phase38_phase40_phase42_four_six_lower
#print axioms phase40_phase42_eight_seven_lower
#print axioms sixteen_ten_kfifteen_sources
#print axioms returning_phase43_seven_eight_sixteen_ten_kfifteen
#print axioms returning_phase12_two_second9_seven_eight_sixteen_ten_kfifteen

end PhaseFortyThreeSevenEightSixteenTenKFifteenSources
end UniformCapLeftTailDynamics
