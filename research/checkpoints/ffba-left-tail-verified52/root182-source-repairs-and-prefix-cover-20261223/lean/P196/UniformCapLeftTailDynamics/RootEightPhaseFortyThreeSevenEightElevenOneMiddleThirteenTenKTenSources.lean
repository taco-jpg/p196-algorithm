import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenTenPredecessor
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourSources

/-! Necessary same-word sources in the actual middle third10/K10 arm.
The existing X4/K10 obstruction and actual fourth17 exclusion are reused.
Every terminal map and both complete physical producers are retained.
This source is uncompiled; no realization or whole-arm exclusion is asserted. -/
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
open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenSixZeroLateThirteen
open PhaseFortyThreeSevenEightElevenOneThirteen
open PhaseFortyThreeSevenEightElevenOneSixteen
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows
open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
open PhaseFortyThreeSevenEightElevenOneMiddlePreimages
open PhaseFortyThreeSevenEightElevenOneMiddleActual
open PhaseFortyThreeSevenEightElevenOneMiddleTenEleven
open PhaseFortyThreeSevenEightElevenOneMiddleTenExclusion
open PhaseFortyThreeSevenEightElevenOneMiddleRemaining
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenFollowing
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenFourteenExclusion
open PhaseFortyThreeSevenPhaseFortySources PhaseFortyThreeSevenSevenNoEight
open PhaseFortyThreeSevenEightSixteenEarlierPreimages
open PhaseFortyThreeSevenEightSixteenTenSeventeen
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPredecessor
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenPredecessor
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourSources
open PhaseFortyThreeSevenEightElevenOneSixteenPhaseFortyFour
open PhaseFortyThreeSevenEightSixteenElevenFollowing
open PhaseThirtyEightFortyPrefix PhaseFortyThreeSevenSevenPreimages
open PhaseThirtyNinePrefixFilters
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenKTenSources

macro "ffba_middle_kten_scan_step" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.scan_normal_step))

macro "ffba_middle_kten_scan_lower" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.scan_head_lower))

private theorem prefix_remainders (r : Nat) (hr : r≤1) :
    (1+r)%10=1+r ∧ (12+r)%10=2+r ∧ (17+r)%10=7+r := by
  exact ⟨by omega,by omega,by omega⟩

private theorem zero_eleven_sources (x q m e : Nat)
    (hx : x≤18) (hq : q≤1) (he : e≤1)
    (hzero : (x+q)/10=0) (hm : m=x%10+(x+q)%10)
    (hhead : (m+1)%10+2+(m+e)/10=11) :
    (x=4 ∧ q=0 ∧ m=8) ∨ (x=8 ∧ q=1 ∧ m=17) := by
  have hx9 : x≤9 := by omega
  have hlinear : m=2*x+q := by omega
  have hm18 : m≤18 := by omega
  by_cases hsmall : m≤8
  · have hm8 : m=8 := by omega
    exact Or.inl ⟨by omega,by omega,hm8⟩
  · by_cases hboundary : m=9
    · omega
    · have hm10 : 10≤m := by omega
      have hm17 : m=17 := by omega
      exact Or.inr ⟨by omega,by omega,hm17⟩

private theorem seven_ten_coefficients (m e : Nat)
    (hm : m≤18) (he : e≤1)
    (h : (m+1)%10+7+(m+e)/10=10) : m=2 ∨ m=11 := by
  by_cases hsmall : m≤8
  · exact Or.inl (by omega)
  · by_cases hboundary : m=9
    · omega
    · have hm10 : 10≤m := by omega
      exact Or.inr (by omega)

private theorem high_two_eleven_sources (y z m : Nat)
    (hy : y≤18) (hz : z≤1) (hquot : (y+z)/10=1)
    (hm : m=y%10+(y+z)%10) (hset : m=2 ∨ m=11) :
    (y=11 ∧ z=0 ∧ m=2) ∨ (y=15 ∧ z=1 ∧ m=11) := by
  have hy9 : 9≤y := by omega
  by_cases hboundary : y=9
  · have hz1 : z=1 := by omega
    have hm9 : m=9 := by omega
    rcases hset with htwo | heleven <;> omega
  · have hy10 : 10≤y := by omega
    have hlinear : m+20=2*y+z := by omega
    rcases hset with htwo | heleven
    · exact Or.inl ⟨by omega,by omega,htwo⟩
    · exact Or.inr ⟨by omega,by omega,heleven⟩

private theorem eight_first_sources (d r : Nat)
    (hd : d≤18) (hr : r≤1)
    (h : d%10+1+(d+r)/10=8) : d=7 ∨ d=16 := by
  by_cases hsmall : d≤8
  · exact Or.inl (by omega)
  · by_cases hboundary : d=9
    · omega
    · have hd10 : 10≤d := by omega
      exact Or.inr (by omega)

private theorem high_seven_sixteen_sources (p q d : Nat)
    (hp : p≤18) (hq : q≤1) (hquot : (p+q)/10=1)
    (hd : d=(p+1)%10+(p+q)%10) (hset : d=7 ∨ d=16) :
    (p=13 ∧ q=0 ∧ d=7) ∨ (p=17 ∧ q=1 ∧ d=16) := by
  have hp9 : 9≤p := by omega
  by_cases hboundary : p=9
  · have hq1 : q=1 := by omega
    have hd0 : d=0 := by omega
    rcases hset with hseven | hsixteen <;> omega
  · have hp10 : 10≤p := by omega
    have hlinear : d+19=2*p+q := by omega
    rcases hset with hseven | hsixteen
    · exact Or.inl ⟨by omega,by omega,hseven⟩
    · exact Or.inr ⟨by omega,by omega,hsixteen⟩

private theorem eight_following_rows (u z b e y : Nat)
    (hu : u≤18) (hz : z≤1) (he : e≤1)
    (hlower : 5≤u) (hzero : (u+z)/10=0)
    (hb : b=(u+1)%10+(u+z)%10)
    (hhead : b%10+(7+(b+e)/10)%10=y)
    (hy : y=11 ∨ y=15) :
    (u=6 ∧ z=0 ∧ b=13 ∧ y=11) ∨
    (u=8 ∧ z=0 ∧ b=17 ∧ y=15) := by
  have hu9 : u≤9 := by omega
  by_cases hboundary : u=9
  · have hz0 : z=0 := by omega
    have hb9 : b=9 := by omega
    rcases hy with heleven | hfifteen <;> omega
  · have hu8 : u≤8 := by omega
    have hlinear : b=2*u+1+z := by omega
    have hb10 : 10≤b := by omega
    have hb18 : b≤18 := by omega
    have hylinear : y+2=b := by omega
    rcases hy with heleven | hfifteen
    · exact Or.inl ⟨by omega,by omega,by omega,heleven⟩
    · exact Or.inr ⟨by omega,by omega,by omega,hfifteen⟩

def EightTenRows (u b y z m : Nat) : Prop :=
  (u=6 ∧ b=13 ∧ y=11 ∧ z=0 ∧ m=2) ∨
  (u=8 ∧ b=17 ∧ y=15 ∧ z=1 ∧ m=11)

def phase42EightTenRemainder (H : List Nat) (m : Nat) : List Nat :=
  List.zipWith (·+·)
    (digits H ((m+1)/10)++[2+exitCarry H ((m+1)/10)])
    (((m+exitCarry H.reverse 0)%10)::(digits H.reverse 0).reverse)

/-- The actual coefficient m retains its distinct following low inlet. -/
theorem phase42_eight_ten_complete (H : List Nat) (m : Nat)
    (hH : bounded H) (hm : m=2 ∨ m=11) :
    phase42AfterFifteen (12::17::m::H)=
      9::11::10::phase42EightTenRemainder H m := by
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

/-- The same complete phase42 map selects the non-four source and its
following two correlated rows. The Y=[] boundary is rejected by the retained
terminal4 cell rather than by an assumed suffix length. -/
theorem phase42_kten_eight_sources
    (X N R : List Nat) (hX : bounded X) (hN : bounded N)
    (hXr : exitCarry X.reverse 1=0)
    (hNword : N=N152CarrySeparation.NeutralRunInverse.aligned (6::X) 0 1)
    (h42 : phase42AfterFifteen N=(9::11::10::R)++[4])
    (hNotFour : X.headD 0≠4) :
    ∃ (y m : Nat) (Z H : List Nat),
      X=8::y::Z ∧ N=12::17::m::H ∧ bounded Z ∧ bounded H ∧
      H=N152CarrySeparation.NeutralRunInverse.aligned Z 1 1 ∧
      ((y=11 ∧ exitCarry Z.reverse 1=0 ∧ m=2) ∨
        (y=15 ∧ exitCarry Z.reverse 1=1 ∧ m=11)) ∧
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
  have h12 := (prefix_remainders (exitCarry (m0::G).reverse 0) hTailr).2.1
  have hSecond0 : (m0+1)%10+2+exitCarry (m0::G).reverse 0=11 := by
    simpa only [hNshape,phase42AfterFifteen,digits,
      phase39_prefix_reverse_digits,List.cons_append,List.zipWith_cons_cons,
      List.tail_cons,List.headD_cons,h12,Nat.reduceAdd,Nat.reduceDiv,
      Nat.add_assoc] using congrArg (fun A : List Nat => A.tail.headD 0) h42
  have hSecond : (m0+1)%10+2+(m0+exitCarry G.reverse 0)/10=11 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hSecond0
  have hFirst := zero_eleven_sources x q m0 (exitCarry G.reverse 0)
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
  have h17 := (prefix_remainders ((m+exitCarry H.reverse 0)/10) hGquot).2.2
  have hThird : (m+1)%10+7+(m+exitCarry H.reverse 0)/10=10 := by
    simpa only [hNfull,hGshape,phase42AfterFifteen,digits,
      phase39_prefix_reverse_digits,N152CarrySeparation.NeutralRunInverse.digits_append,
      List.reverse_append,List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append,List.zipWith_cons_cons,
      List.tail_cons,List.headD_cons,List.reverse_cons,exit_append,exitCarry,
      h17,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_assoc] using
        congrArg (fun A : List Nat => A.tail.tail.headD 0) h42
  have hmset := seven_ten_coefficients m (exitCarry H.reverse 0) hm he hThird
  have hRows := high_two_eleven_sources y (exitCarry Z.reverse 1) m
    hy hz hYquot rfl hmset
  have hi : y/10=1 := by
    rcases hRows with hEleven | hFifteen
    · simp only [hEleven.1,Nat.reduceDiv]
    · simp only [hFifteen.1,Nat.reduceDiv]
  have hHword : H=N152CarrySeparation.NeutralRunInverse.aligned Z 1 1 := by
    dsimp only [H]
    rw [hi]
  have hNlast : N=12::17::m::H := by simpa only [hGshape] using hNfull
  have hcut : phase42EightTenRemainder H m=R++[4] := by
    have hh := congrArg (fun A : List Nat => A.tail.tail.tail)
      ((phase42_eight_ten_complete H m hH hmset).symm.trans
        (by simpa only [hNlast] using h42))
    simpa only [List.cons_append,List.tail_cons] using hh
  refine ⟨y,m,Z,H,?_,hNlast,hZ,hH,hHword,hRows,hcut⟩
  simpa only [hEight.1,hYshape] using hXshape

/-- The generic phase40 cons interface is reused with the actual output8. -/
theorem phase40_eight_sources
    (D Y : List Nat) (hD : bounded D)
    (hmap : phase40FourteenTail 1 D=(8::Y)++[10]) :
    ∃ d B, D=d::B ∧ d≤18 ∧ bounded B ∧ (d=7 ∨ d=16) ∧
      phase40FourRemainder B (d/10)
        ((d+exitCarry B.reverse 1)%10)=Y++[10] := by
  cases D with
  | nil =>
    have hh : (6:Nat)=8 := congrArg (fun X : List Nat => X.headD 0) hmap
    exact False.elim ((by decide : (6:Nat)≠8) hh)
  | cons d B =>
    have hd : d≤18 := hD d List.mem_cons_self
    have hB : bounded B := fun x hx => hD x (List.mem_cons_of_mem d hx)
    have hr : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
      (fun x hx => hB x (List.mem_reverse.mp hx))
    have hDr : exitCarry (d::B).reverse 1≤1 :=
      exit_bound (d::B).reverse 1 (by decide)
        (fun x hx => hD x (List.mem_reverse.mp hx))
    have hp := (prefix_remainders (exitCarry (d::B).reverse 1) hDr).1
    have hm : phase40FourRemainder (d::B) 0
        (1+exitCarry (d::B).reverse 1)=(8::Y)++[10] := by
      simpa only [phase40FourteenTail,phase40FourRemainder,hp,
        Nat.reduceAdd,Nat.reduceDiv] using hmap
    have he := List.cons.inj
      ((phase40_four_remainder_cons d B 0 (1+exitCarry (d::B).reverse 1)).symm.trans hm)
    have hh : d%10+1+(d+exitCarry B.reverse 1)/10=8 := by
      simpa only [Nat.add_zero,Nat.add_assoc,List.reverse_cons,exit_append,exitCarry] using he.1
    exact ⟨d,B,rfl,hd,hB,eight_first_sources d (exitCarry B.reverse 1) hd hr hh,
      by simpa only [Nat.add_zero] using he.2⟩

/-- The previously excluded actual fourth17 removes source16 on the same P. -/
theorem phase40_eight_thirteen_predecessor
    (P D Y : List Nat) (hP : bounded P) (hD : bounded D)
    (hPr : exitCarry P.reverse 1=1)
    (hDword : D=N152CarrySeparation.NeutralRunInverse.aligned P 1 1)
    (h40 : phase40FourteenTail 1 D=(8::Y)++[10])
    (hNo17 : P.headD 0≠17) :
    ∃ U B, P=13::U ∧ D=7::B ∧ bounded U ∧ bounded B ∧
      exitCarry U.reverse 1=0 ∧
      B=N152CarrySeparation.NeutralRunInverse.aligned U 1 1 ∧
      phase40FourRemainder B 0
        ((7+exitCarry B.reverse 1)%10)=Y++[10] := by
  obtain ⟨d,B,hDshape,hd,hB,hrows,hcut⟩ := phase40_eight_sources D Y hD h40
  have hPne : P≠[] := by
    intro hn
    have hh : D=[] := by
      simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left] using hDword
    have hb : ([] : List Nat)=d::B := hh.symm.trans hDshape
    cases hb
  obtain ⟨p,U,hPshape⟩ := List.exists_cons_of_ne_nil hPne
  have hp : p≤18 := hP p (by rw [hPshape]; exact List.mem_cons_self)
  have hU : bounded U := by
    intro a ha
    exact hP a (by rw [hPshape]; exact List.mem_cons_of_mem p ha)
  have hq : exitCarry U.reverse 1≤1 := exit_bound U.reverse 1 (by decide)
    (fun a ha => hU a (List.mem_reverse.mp ha))
  have hquot : (p+exitCarry U.reverse 1)/10=1 := by
    simpa only [hPshape,List.reverse_cons,exit_append,exitCarry] using hPr
  have hDfull : D=((p+1)%10+(p+exitCarry U.reverse 1)%10)::
      N152CarrySeparation.NeutralRunInverse.aligned U ((p+1)/10) 1 := by
    simpa only [hPshape,aligned_cons] using hDword
  have he := List.cons.inj (hDshape.symm.trans hDfull)
  have hselected := high_seven_sixteen_sources p (exitCarry U.reverse 1) d
    hp hq hquot he.1 hrows
  have hThirteen : p=13 ∧ exitCarry U.reverse 1=0 ∧ d=7 := by
    rcases hselected with hThirteen | hSeventeen
    · exact hThirteen
    · exact False.elim (hNo17
        (by simpa only [hPshape,List.headD_cons] using hSeventeen.1))
  refine ⟨U,B,?_,?_,hU,hB,hThirteen.2.1,?_,?_⟩
  · simpa only [hThirteen.1] using hPshape
  · simpa only [hThirteen.2.2] using hDshape
  · simpa only [hThirteen.1,Nat.reduceAdd,Nat.reduceDiv] using he.2
  · simpa only [hThirteen.2.2,Nat.reduceDiv] using hcut

private theorem base_six_pad_lower (p i r : Nat)
    (hi : i≤1) (hstate : p+i=6+r) : 5≤p := by omega

/-- Four normal steps of the reviewed scan retain the SAME terminal border.
The fifth target is at least5, without assuming a nonempty scan source. -/
theorem phase38_ten_thirteen_following_lower
    (R Z : List Nat) (hR : bounded R) (hZne : Z≠[])
    (hmap : PhaseEightSixteenPrefix.phase8Prefix R 8=11::6::10::13::Z) :
    5≤Z.headD 0 := by
  have hstart : (7+exitCarry R.reverse 0)+1=8+exitCarry R.reverse 0 := by omega
  have hmap0 : phase38Scan R 1 (7+exitCarry R.reverse 0)=11::6::10::13::Z := hmap
  obtain ⟨a0,A0,hR0,hA0,hi1,hcut1,hstate1⟩ :=
    ffba_middle_kten_scan_step R (6::10::13::Z) 1
      (7+exitCarry R.reverse 0) 8 11 hR (by decide)
      (by intro hn; cases hn) hstart (by decide) (by decide) hmap0
  let i1 := (a0+1)/10
  let p1 := (a0+exitCarry A0.reverse 0)%10
  have hs1 : p1+i1=3+exitCarry A0.reverse 0 := hstate1
  obtain ⟨a1,A1,hR1,hA1,hi2,hcut2,hstate2⟩ :=
    ffba_middle_kten_scan_step A0 (10::13::Z) i1 p1 3 6
      hA0 hi1 (by intro hn; cases hn) hs1 (by decide) (by decide) hcut1.symm
  let i2 := (a1+i1)/10
  let p2 := (a1+exitCarry A1.reverse 0)%10
  have hs2 : p2+i2=3+exitCarry A1.reverse 0 := hstate2
  obtain ⟨a2,A2,hR2,hA2,hi3,hcut3,hstate3⟩ :=
    ffba_middle_kten_scan_step A1 (13::Z) i2 p2 3 10
      hA1 hi2 (by intro hn; cases hn) hs2 (by decide) (by decide) hcut2.symm
  let i3 := (a2+i2)/10
  let p3 := (a2+exitCarry A2.reverse 0)%10
  have hs3 : p3+i3=7+exitCarry A2.reverse 0 := hstate3
  obtain ⟨a3,A3,hR3,hA3,hi4,hcut4,hstate4⟩ :=
    ffba_middle_kten_scan_step A2 Z i3 p3 7 13
      hA2 hi3 hZne hs3 (by decide) (by decide) hcut3.symm
  have hp : 5≤(a3+exitCarry A3.reverse 0)%10 :=
    base_six_pad_lower ((a3+exitCarry A3.reverse 0)%10)
      ((a3+i3)/10) (exitCarry A3.reverse 0) hi4 hstate4
  have hl := ffba_middle_kten_scan_lower A3 ((a3+i3)/10)
    ((a3+exitCarry A3.reverse 0)%10)
  rw [←hcut4] at hl
  exact Nat.le_trans hp hl
/-- The actual phase38 prefix supplies the lower bound at the SAME source
cell that the complete phase40 and phase42 equations constrain. -/
theorem phase38_phase40_phase42_kten_sources
    (R38 P D X N R : List Nat)
    (h38bound : bounded R38) (hP : bounded P) (hD : bounded D)
    (hX : bounded X) (hN : bounded N)
    (h38 : PhaseEightSixteenPrefix.phase8Prefix R38 8=11::6::10::P)
    (hPr : exitCarry P.reverse 1=1)
    (hDword : D=N152CarrySeparation.NeutralRunInverse.aligned P 1 1)
    (h40 : phase40FourteenTail 1 D=X++[10])
    (hXr : exitCarry X.reverse 1=0)
    (hNword : N=N152CarrySeparation.NeutralRunInverse.aligned (6::X) 0 1)
    (h42 : phase42AfterFifteen N=(9::11::10::R)++[4])
    (hNo17 : P.headD 0≠17) (hNotFour : X.headD 0≠4) :
    ∃ (u b y m : Nat) (V F Z H : List Nat),
      P=13::u::V ∧ D=7::b::F ∧ X=8::y::Z ∧ N=12::17::m::H ∧
      bounded V ∧ bounded F ∧ bounded Z ∧ bounded H ∧
      exitCarry V.reverse 1=0 ∧
      F=N152CarrySeparation.NeutralRunInverse.aligned V 0 1 ∧
      H=N152CarrySeparation.NeutralRunInverse.aligned Z 1 1 ∧
      EightTenRows u b y (exitCarry Z.reverse 1) m ∧
      phase40FourRemainder F 1 ((b+exitCarry F.reverse 1)%10)=Z++[10] ∧
      phase42EightTenRemainder H m=R++[4] := by
  obtain ⟨y,m,Z,H,hXshape,hNshape,hZ,hH,hHword,hRows,h42cut⟩ :=
    phase42_kten_eight_sources X N R hX hN hXr hNword h42 hNotFour
  have h40eight : phase40FourteenTail 1 D=(8::y::Z)++[10] := by
    simpa only [hXshape] using h40
  obtain ⟨U,B,hPshape,hDshape,hU,hB,hUr,hBword,hBcut⟩ :=
    phase40_eight_thirteen_predecessor P D (y::Z) hP hD hPr hDword
      h40eight hNo17
  have hUne : U≠[] := by
    intro hn
    have hBnil : B=[] := by
      simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left] using hBword
    have hh : ([] : List Nat)=Z++[10] := by
      simpa only [hBnil,phase40FourRemainder,digits,exitCarry,
        List.reverse_nil,List.nil_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.cons_append,List.tail_cons] using
        congrArg (fun A : List Nat => A.tail) hBcut
    cases Z <;> cases hh
  obtain ⟨u,V,hUshape⟩ := List.exists_cons_of_ne_nil hUne
  have hu : u≤18 := hU u (by rw [hUshape]; exact List.mem_cons_self)
  have hV : bounded V := by
    intro a ha
    exact hU a (by rw [hUshape]; exact List.mem_cons_of_mem u ha)
  have hv : exitCarry V.reverse 1≤1 := exit_bound V.reverse 1 (by decide)
    (fun a ha => hV a (List.mem_reverse.mp ha))
  have hUquot : (u+exitCarry V.reverse 1)/10=0 := by
    simpa only [hUshape,List.reverse_cons,exit_append,exitCarry] using hUr
  let b := (u+1)%10+(u+exitCarry V.reverse 1)%10
  let F := N152CarrySeparation.NeutralRunInverse.aligned V ((u+1)/10) 1
  have hBshape : B=b::F := by
    simpa only [hUshape,aligned_cons,b,F] using hBword
  have hF : bounded F := by
    intro a ha
    exact hB a (by rw [hBshape]; exact List.mem_cons_of_mem b ha)
  have he : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun a ha => hF a (List.mem_reverse.mp ha))
  have h38following : PhaseEightSixteenPrefix.phase8Prefix R38 8=11::6::10::13::U := by
    simpa only [hPshape] using h38
  have hlower : 5≤u := by
    simpa only [hUshape,List.headD_cons] using
      phase38_ten_thirteen_following_lower R38 U h38bound hUne h38following
  have hHead : b%10+(7+(b+exitCarry F.reverse 1)/10)%10=y := by
    simpa only [hBshape,phase40_four_remainder_cons,List.cons_append,
      List.headD_cons,Nat.add_zero,List.reverse_cons,exit_append,exitCarry] using
        congrArg (fun A : List Nat => A.headD 0) hBcut
  have hy : y=11 ∨ y=15 := by
    rcases hRows with hEleven | hFifteen
    · exact Or.inl hEleven.1
    · exact Or.inr hFifteen.1
  have hFollowing := eight_following_rows u (exitCarry V.reverse 1) b
    (exitCarry F.reverse 1) y hu hv he hlower hUquot rfl hHead hy
  have hJoined : exitCarry V.reverse 1=0 ∧
      EightTenRows u b y (exitCarry Z.reverse 1) m := by
    rcases hFollowing with ⟨hu6,hv0,hb13,hy11⟩ | ⟨hu8,hv0,hb17,hy15⟩
    · rcases hRows with hEleven | hFifteen
      · exact ⟨hv0,Or.inl ⟨hu6,hb13,hy11,hEleven.2.1,hEleven.2.2⟩⟩
      · exact False.elim ((by decide : (11:Nat)≠15)
          (hy11.symm.trans hFifteen.1))
    · rcases hRows with hEleven | hFifteen
      · exact False.elim ((by decide : (15:Nat)≠11)
          (hy15.symm.trans hEleven.1))
      · exact ⟨hv0,Or.inr ⟨hu8,hb17,hy15,hFifteen.2.1,hFifteen.2.2⟩⟩
  have huLow : (u+1)/10=0 := by
    rcases hJoined.2 with hSix | hEight
    · simp only [hSix.1,Nat.reduceAdd,Nat.reduceDiv]
    · simp only [hEight.1,Nat.reduceAdd,Nat.reduceDiv]
  have hbLow : b/10=1 := by
    rcases hJoined.2 with hSix | hEight
    · simp only [hSix.2.1,Nat.reduceDiv]
    · simp only [hEight.2.1,Nat.reduceDiv]
  have hFword : F=N152CarrySeparation.NeutralRunInverse.aligned V 0 1 := by
    dsimp only [F]
    rw [huLow]
  have h40cut :
      phase40FourRemainder F 1 ((b+exitCarry F.reverse 1)%10)=Z++[10] := by
    simpa only [hBshape,phase40_four_remainder_cons,List.cons_append,
      List.tail_cons,Nat.add_zero,hbLow] using
        congrArg (fun A : List Nat => A.tail) hBcut
  refine ⟨u,b,y,m,V,F,Z,H,?_,?_,hXshape,hNshape,hV,hF,hZ,hH,
    hJoined.1,hFword,hHword,hJoined.2,h40cut,h42cut⟩
  · simpa only [hUshape] using hPshape
  · simpa only [hBshape] using hDshape

/-- Necessary correlated prefixes on the original Q. The full earlier
terminal parent remains in MiddleThirteenTenJoinedTrace; each displayed
suffix below is taken from that identical word. -/
abbrev MiddleThirteenTenKTenTrace (Q : Nat → List Nat) : Prop :=
  ∃ (R38 : List Nat) (u b y m : Nat) (V F Z H R E S : List Nat),
    Q 38=R38++[8] ∧
    Q 39=11::6::10::13::u::V ∧
    Q 40=2::14::1::7::b::F ∧
    Q 41=10::7::6::8::y::Z ∧
    Q 42=1::15::12::17::m::H ∧
    Q 43=6::7::9::11::10::R ∧
    Q 44=12::15::9::3::2::E ∧
    Q 45=8::9::5::13::5::S ∧
    bounded R38 ∧ bounded V ∧ bounded F ∧ bounded Z ∧ bounded H ∧
    bounded R ∧ bounded E ∧ bounded S ∧
    exitCarry V.reverse 1=0 ∧
    F=N152CarrySeparation.NeutralRunInverse.aligned V 0 1 ∧
    H=N152CarrySeparation.NeutralRunInverse.aligned Z 1 1 ∧
    EightTenRows u b y (exitCarry Z.reverse 1) m ∧
    PhaseEightSixteenPrefix.phase8Prefix R38 8=11::6::10::13::u::V ∧
    phase40FourRemainder F 1 ((b+exitCarry F.reverse 1)%10)=Z++[10] ∧
    phase42EightTenRemainder H m=R++[4] ∧
    exitCarry R.reverse 0=1 ∧ exitCarry R 1=0 ∧ R≠[] ∧
    E=N152CarrySeparation.NeutralRunInverse.aligned R 1 0 ∧
    exitCarry S 0=1 ∧ exitCarry S.reverse 1=0 ∧ S≠[] ∧
    thirteenPhase44Tail (2::E)=(5::S)++[16]

/-- The existing complete X4 obstruction supplies X≠4 on this actual K10
arm. No t16 premise or independent replacement suffix is introduced. -/
theorem middle_thirteen_ten_kten_sources
    (Q : Nat → List Nat) (hKeep : MiddleThirteenTenJoinedTrace Q)
    (hTen : (Q 43).tail.tail.tail.tail.headD 0=10) :
    MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenKTenTrace Q := by
  have hFourFacts := (middle_thirteen_ten_four_sources Q hKeep).2
  have h37 := hKeep.2.2.2.2.1
  have hNo17 := hKeep.2.2.2.2.2.2
  obtain ⟨P,D,X,N,K,A,S,R,E,k,a,hQ39,hQ40,hQ41,hQ42,hQ43,hQ44,hQ45,
    hKshape,hAshape,hP,hD,hX,hN,hK,hA,hS,hR,hE,hDword,hPr,h40,hNword,
    hXr,h42,hKf,hKr,hAword,hEword,hRne,hRf,hSf,hSr,hSne,hRows,h44⟩ :=
      hKeep.2.2.2.2.2.1
  have hk : k=10 := by
    simpa only [hQ43,hKshape,List.tail_cons,List.headD_cons] using hTen
  have hSelected : exitCarry R.reverse 0=1 ∧ a=2 := by
    rcases hRows with hKten | hKfifteen
    · exact hKten.2
    · exact False.elim ((by decide : (15:Nat)≠10) (hKfifteen.1.symm.trans hk))
  have hKten : K=10::R := by simpa only [hk] using hKshape
  have hAtwo : A=2::E := by simpa only [hSelected.2] using hAshape
  have h42ten : phase42AfterFifteen N=(9::11::10::R)++[4] := by
    simpa only [hKten] using h42
  have hNotFour : X.headD 0≠4 := by
    intro hx4
    have hQfour : (Q 41).tail.tail.tail.headD 0=4 := by
      simpa only [hQ41,List.tail_cons] using hx4
    have hQfifteen := (hFourFacts hQfour).1
    exact (by decide : (15:Nat)≠10) (hQfifteen.symm.trans hTen)
  have hPno17 : P.headD 0≠17 := by
    simpa only [hQ39,List.tail_cons] using hNo17
  obtain ⟨T37,R38,L39,hQ37,hT37,hT37ne,hT37f,hT37r,hR38word,
    hR38,hQ38,hL39word,hL39,hQ39actual,hRest37⟩ := h37
  have h38 : PhaseEightSixteenPrefix.phase8Prefix R38 8=11::6::10::P :=
    hL39word.symm.trans (hQ39actual.symm.trans hQ39)
  obtain ⟨u,b,y,m,V,F,Z,H,hPword,hDfull,hXfull,hNfull,hV,hF,hZ,hH,
    hVr,hFword,hHword,hNewRows,h40cut,h42cut⟩ :=
      phase38_phase40_phase42_kten_sources R38 P D X N R
        hR38 hP hD hX hN h38 hPr hDword h40 hXr hNword h42ten hPno17 hNotFour
  refine ⟨hKeep,R38,u,b,y,m,V,F,Z,H,R,E,S,hQ38,?_,?_,?_,?_,?_,?_,hQ45,
    hR38,hV,hF,hZ,hH,hR,hE,hS,hVr,hFword,hHword,hNewRows,?_,
    h40cut,h42cut,hSelected.1,hRf,hRne,hEword,hSf,hSr,hSne,?_⟩
  · simpa only [hPword] using hQ39
  · simpa only [hDfull] using hQ40
  · simpa only [hXfull] using hQ41
  · simpa only [hNfull] using hQ42
  · simpa only [hKten] using hQ43
  · simpa only [hAtwo] using hQ44
  · simpa only [hPword] using h38
  · simpa only [hSelected.2] using h44

/-- Both complete physical producer records are preserved literally. -/
theorem returning_phase43_seven_eight_eleven_one_middle_thirteen_ten_kten
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (
(
(
(
(
(
(
(
(
  ((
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
      ElevenOneThirteenJoinedTrace Q) ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleActualTrace Q)
) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=10 →
      ElevenOneMiddleActualTrace Q ∧ MiddleTenElevenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0≠10)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleRemainingTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      ((ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q) ∧
        (Q 49).tail.tail.tail.headD 0=15)
  ) ∧ (
(((((PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail
  ) ∧ (PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtySevenFortyTerminalTrace Q) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenJoinedTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      MiddleThirteenTenJoinedTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      (Q 43).tail.tail.tail.tail.headD 0=10 →
      MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenKTenTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_middle_thirteen_ten Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone hTargets ho h10 hTen
  exact middle_thirteen_ten_kten_sources Q (hKeep.2 h11 hone hTargets ho h10) hTen

/-- Both complete physical producer records are preserved literally. -/
theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_ten_kten
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (
(
(
(
(
(
(
(
(
  ((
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
      ElevenOneThirteenJoinedTrace Q) ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleActualTrace Q)
) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=10 →
      ElevenOneMiddleActualTrace Q ∧ MiddleTenElevenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0≠10)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleRemainingTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      ((ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q) ∧
        (Q 49).tail.tail.tail.headD 0=15)
  ) ∧ (
(((((SecondNineContinuationTrace Q ∧
      PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail
  ) ∧ (PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtySevenFortyTerminalTrace Q) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenJoinedTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      MiddleThirteenTenJoinedTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      (Q 43).tail.tail.tail.tail.headD 0=10 →
      MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenKTenTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_ten Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone hTargets ho h10 hTen
  exact middle_thirteen_ten_kten_sources Q (hKeep.2 h11 hone hTargets ho h10) hTen

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenKTenSources.phase42_eight_ten_complete
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenKTenSources.phase42_kten_eight_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenKTenSources.phase40_eight_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenKTenSources.phase40_eight_thirteen_predecessor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenKTenSources.phase38_ten_thirteen_following_lower
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenKTenSources.phase38_phase40_phase42_kten_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenKTenSources.middle_thirteen_ten_kten_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenKTenSources.returning_phase43_seven_eight_eleven_one_middle_thirteen_ten_kten
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenKTenSources.returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_ten_kten

end PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenKTenSources
end UniformCapLeftTailDynamics
