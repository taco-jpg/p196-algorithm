import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixThreeFiveExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse
import Lean.PrivateName

/-! New following-cell bounds in the same actual next1 branch.
The zero arm retains its whole backward trace and forces the eighth
phase35 coefficient into 4..9. The ten arm retains both complete actual
words and forces the eighth phase37 coefficient into 9..13.
Every terminal10/terminal4 cut remains complete, including empty residual
sources in the raw bounds. No new physical hypothesis or census is used.
SOURCE_ONLY_UNCOMPILED: independent source/API and native gates pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyFiveOnePullback
open PhaseThirtyFourThirtySixFourCellSources
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtySixThirtyEightTenThirteenSevenActual
open PhaseThirtyFourThirtyEightTenThirteenSevenOneZeroSources
open PhaseThirtySixThirtyEightTenThirteenSevenOneSources
open PhaseThirtyFourThirtySixThreeFiveExclusion
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "next_one_existing_normal_cell" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.normal_cell_state))
macro "next_one_existing_normal36" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion.phase36_scan_normal_step))
macro "next_one_existing_upper36" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion.phase36_scan_head_upper))

namespace PhaseThirtyFourThirtyEightTenThirteenSevenOneFollowingBounds

private theorem padded_one_normal_step
    (H T : List Nat) (i p b y : Nat)
    (hH : bounded H) (hi : i≤1) (hTne : T≠[])
    (hstate : p+i=b+exitCarry H.reverse 1)
    (hlo : b≤y) (hhi : y≤b+9)
    (hmap : paddedScan H i 1 p 4=y::T) :
    ∃ g A, H=g::A ∧ bounded A ∧ (g+i)/10≤1 ∧
      T=paddedScan A ((g+i)/10) 1 ((g+exitCarry A.reverse 1)%10) 4 ∧
      (g+exitCarry A.reverse 1)%10+(g+i)/10=(y-b)+exitCarry A.reverse 1 := by
  cases H with
  | nil =>
    cases T with
    | nil => exact False.elim (hTne rfl)
    | cons t Ts =>
      have hlen := congrArg List.length hmap
      simp only [padded_scan_length,List.length_nil,List.length_cons] at hlen
      omega
  | cons g A =>
    have hg : g≤18 := hH g List.mem_cons_self
    have hA : bounded A := fun x hx => hH x (List.mem_cons_of_mem g hx)
    have hs : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
    have hCells := List.cons.inj
      ((padded_scan_cons g A i 1 p 4).symm.trans hmap)
    have hState : p+i=b+(g+exitCarry A.reverse 1)/10 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hstate
    have hNext := next_one_existing_normal_cell g i (exitCarry A.reverse 1)
      p b y hg hi hs hState hCells.1 hlo hhi
    exact ⟨g,A,rfl,hA,by omega,hCells.2.symm,hNext⟩

private theorem padded_four_head_lower (H : List Nat) (i p : Nat) :
    p≤(paddedScan H i 1 p 4).headD 0 := by
  cases H with
  | nil =>
    change p≤(4+i)+p
    omega
  | cons g A =>
    simp only [padded_scan_cons,List.headD_cons]
    omega

theorem phase34_nine_nine_fourteen_following_lower
    (H E : List Nat) (hH : bounded H)
    (hmap : phase34AfterCell 18 H=(9::9::14::E)++[10]) :
    phase34AfterCell 18 H=(9::9::14::E)++[10] ∧
      4≤(E++[10]).headD 0 := by
  refine ⟨hmap,?_⟩
  have hr : exitCarry H.reverse 1≤1 := exit_bound H.reverse 1 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hpad : (18+exitCarry H.reverse 1)%10=8+exitCarry H.reverse 1 := by omega
  have hScan : phase34AfterCell 18 H=
      paddedScan H 1 1 (8+exitCarry H.reverse 1) 4 := by
    simp only [phase34AfterCell,paddedScan,Nat.reduceDiv,hpad]
  have hStart : paddedScan H 1 1 (8+exitCarry H.reverse 1) 4=
      9::9::14::(E++[10]) := by
    simpa only [List.cons_append] using hScan.symm.trans hmap
  obtain ⟨g0,A0,hHword,hA0,hi1,hcut1,hstate1⟩ :=
    padded_one_normal_step H (9::14::(E++[10])) 1
      (8+exitCarry H.reverse 1) 9 9 hH (by decide)
      (by intro hn; cases hn) (by omega) (by decide) (by decide) hStart
  let i1 := (g0+1)/10
  let p1 := (g0+exitCarry A0.reverse 1)%10
  have hs1 : p1+i1=0+exitCarry A0.reverse 1 := by
    simpa only [Nat.reduceSub] using hstate1
  obtain ⟨g1,A1,hA0word,hA1,hi2,hcut2,hstate2⟩ :=
    padded_one_normal_step A0 (14::(E++[10])) i1 p1 0 9 hA0 hi1
      (by intro hn; cases hn) hs1 (by decide) (by decide) hcut1.symm
  let i2 := (g1+i1)/10
  let p2 := (g1+exitCarry A1.reverse 1)%10
  have hs2 : p2+i2=9+exitCarry A1.reverse 1 := by
    simpa only [Nat.reduceSub] using hstate2
  have hEten : E++[10]≠[] := by
    intro hn
    have hlen := congrArg List.length hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hlen
    omega
  obtain ⟨g2,A2,hA1word,hA2,hi3,hcut3,hstate3⟩ :=
    padded_one_normal_step A1 (E++[10]) i2 p2 9 14 hA1 hi2
      hEten hs2 (by decide) (by decide) hcut2.symm
  let i3 := (g2+i2)/10
  let p3 := (g2+exitCarry A2.reverse 1)%10
  have hs3 : p3+i3=5+exitCarry A2.reverse 1 := by
    simpa only [Nat.reduceSub] using hstate3
  have hp3 : 4≤p3 := by omega
  have hLower := Nat.le_trans hp3 (padded_four_head_lower A2 i3 p3)
  simpa only [←hcut3] using hLower

theorem phase36_seven_ten_nine_following_upper
    (G D : List Nat) (hG : bounded G)
    (hcut : (7::10::9::D)++[4]=phase36Scan G 0 (3+exitCarry G.reverse 0)) :
    (7::10::9::D)++[4]=phase36Scan G 0 (3+exitCarry G.reverse 0) ∧
      (D++[4]).headD 0≤13 := by
  refine ⟨hcut,?_⟩
  have hStart : phase36Scan G 0 (3+exitCarry G.reverse 0)=
      7::10::9::(D++[4]) := by
    simpa only [List.cons_append] using hcut.symm
  obtain ⟨g0,A0,hGword,hA0,hi1,hcut1,hstate1⟩ :=
    next_one_existing_normal36 G (10::9::(D++[4]))
      0 (3+exitCarry G.reverse 0) 3 7 hG (by decide)
      (by intro hn; cases hn) (by omega) (by decide) (by decide) hStart
  let i1 := (g0+0)/10
  let p1 := (g0+exitCarry A0.reverse 0)%10
  have hs1 : p1+i1=4+exitCarry A0.reverse 0 := by
    simpa only [Nat.reduceSub] using hstate1
  obtain ⟨g1,A1,hA0word,hA1,hi2,hcut2,hstate2⟩ :=
    next_one_existing_normal36 A0 (9::(D++[4])) i1 p1 4 10
      hA0 hi1 (by intro hn; cases hn) hs1 (by decide) (by decide) hcut1.symm
  let i2 := (g1+i1)/10
  let p2 := (g1+exitCarry A1.reverse 0)%10
  have hs2 : p2+i2=6+exitCarry A1.reverse 0 := by
    simpa only [Nat.reduceSub] using hstate2
  have hDfour : D++[4]≠[] := by
    intro hn
    have hlen := congrArg List.length hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hlen
    omega
  obtain ⟨g2,A2,hA1word,hA2,hi3,hcut3,hstate3⟩ :=
    next_one_existing_normal36 A1 (D++[4]) i2 p2 6 9
      hA1 hi2 hDfour hs2 (by decide) (by decide) hcut2.symm
  let i3 := (g2+i2)/10
  let p3 := (g2+exitCarry A2.reverse 0)%10
  have hs3 : p3+i3=3+exitCarry A2.reverse 0 := by
    simpa only [Nat.reduceSub] using hstate3
  have hUpper := next_one_existing_upper36 A2 i3 p3 3 hA2 hs3
  simpa only [←hcut3,Nat.reduceAdd] using hUpper

theorem phase39_seven_one_zero_following_bounds
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 1 W) :
    SevenOneZeroBackwardTrace Q W ∧
      ((Q 37).tail.tail.tail.tail.tail.headD 0=0 →
        4≤(Q 35).tail.tail.tail.tail.tail.tail.tail.headD 0 ∧
        (Q 35).tail.tail.tail.tail.tail.tail.tail.headD 0≤9) := by
  have hWhole := phase39_seven_one_earlier_zero_sources Q W hKeep
  refine ⟨hWhole,?_⟩
  intro hZero
  obtain ⟨z,m,b,B,M,C,H,E,F,D1,V,hFour,hOpen,h33,h34,h35,h36,h37,h38,h39,
    hBword,hMshape,hMword,hB,hM,hC,hH,hE,hF,hD1,hV,hCne,hHne,hEne,hFne,hD1ne,
    hEf,hEr,hFword,hFr,hD1f,hD1r,hVword,hBoth,hMap34,hMap34tail,hMap36,hMap38⟩ :=
    hWhole.2 hZero
  have hLower := (phase34_nine_nine_fourteen_following_lower H E hH hMap34tail).2
  obtain ⟨e,E1,hEshape⟩ := List.exists_cons_of_ne_nil hEne
  have heLower : 4≤e := by
    simpa only [hEshape,List.cons_append,List.headD_cons] using hLower
  have hReverse : (e+exitCarry E1.reverse 1)/10=0 := by
    simpa only [hEshape,List.reverse_cons,exit_append,exitCarry] using hEr
  have heUpper : e≤9 := by omega
  constructor
  · simpa only [h35,hEshape,List.tail_cons,List.headD_cons] using heLower
  · simpa only [h35,hEshape,List.tail_cons,List.headD_cons] using heUpper

theorem phase39_seven_one_ten_following_bounds
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 1 W)
    (hTen : (Q 37).tail.tail.tail.tail.tail.headD 0=10) :
    SevenEarlierActualTrace Q 1 W ∧
    ∃ D1 R, bounded D1 ∧ bounded R ∧
      Q 37=8::6::6::8::7::10::9::D1 ∧
      Q 38=(12::12::16::15::1::0::R)++[8] ∧
      exitCarry D1.reverse 0=1 ∧ R=aligned D1 1 0 ∧
      W=phase38Scan R 0 (exitCarry R.reverse 0) ∧
      exitCarry D1 1=0 ∧ D1≠[] ∧ 9≤D1.headD 0 ∧ D1.headD 0≤13 := by
  refine ⟨hKeep,?_⟩
  obtain ⟨hSaved,D1,R,hD1,hR,h37,h38,hD1r,hRword,hRest⟩ :=
    phase39_seven_one_actual_ten_next_nine Q W hKeep hTen
  obtain ⟨hCoupled,d,c,a,b,D,R0,T,S,hQ37,hQ38,hQ39,hU,hT,hS,hD,hR0,
    hTf,hTr,hTfull,hSfull,hSword,hKeep36,hKeep38,hFour,hDne,hR0ne,
    hR0word,hUpperOld,hThree,hcut⟩ := hKeep
  have hQ37old : Q 37=8::6::6::8::d::a::D := by
    simpa only [hTfull] using hQ37
  have hSameTail : d::a::D=7::10::9::D1 := by
    simpa only [List.tail_cons] using
      congrArg (fun L : List Nat => L.tail.tail.tail.tail) (hQ37old.symm.trans h37)
  have hTactual : T=6::6::8::7::10::9::D1 :=
    (List.cons.inj (hQ37.symm.trans h37)).2
  have hD1f : exitCarry D1 1=0 := by
    simpa only [hTactual,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hTf
  have hD1ne : D1≠[] := by
    intro hn
    have hbad : (1:Nat)=0 := by
      simpa only [hn,exitCarry] using hD1f
    omega
  obtain ⟨K,L,J,h33,h34,h35,h37four,hOpen⟩ := hFour
  obtain ⟨hK,hKne,hL,hJ,hU4,hKr,hKf,hJf,hJr,hLword,
    hMap34,hUword,hMap36,hDeep⟩ := hOpen
  obtain ⟨z,m,B,M,A,G,hKshape,hLshape,hJshape,hB,hM,hA,hAne,
    hMword,hBf,hOldRows,hAf,hAr,hMap34deep,hUshape,hGword,hG,hGne,hTailCut⟩ := hDeep
  have hFullCut : (7::10::9::D1)++[4]=
      phase36Scan G 0 (3+exitCarry G.reverse 0) := by
    simpa only [hSameTail] using hTailCut
  have hUpper := (phase36_seven_ten_nine_following_upper G D1 hG hFullCut).2
  obtain ⟨e,D2,hD1shape⟩ := List.exists_cons_of_ne_nil hD1ne
  have hD2 : bounded D2 := fun x hx =>
    hD1 x (by rw [hD1shape]; exact List.mem_cons_of_mem e hx)
  have hs : exitCarry D2.reverse 0≤1 := exit_bound D2.reverse 0 (by decide)
    (fun x hx => hD2 x (List.mem_reverse.mp hx))
  have hReverse : (e+exitCarry D2.reverse 0)/10=1 := by
    simpa only [hD1shape,List.reverse_cons,exit_append,exitCarry] using hD1r
  have heLower : 9≤e := by omega
  have hLowerFinal : 9≤D1.headD 0 := by
    simpa only [hD1shape,List.headD_cons] using heLower
  have hUpperFinal : D1.headD 0≤13 := by
    simpa only [hD1shape,List.cons_append,List.headD_cons] using hUpper
  exact ⟨D1,R,hD1,hR,h37,h38,hD1r,hRword,hRest,hD1f,hD1ne,
    hLowerFinal,hUpperFinal⟩

abbrev SevenOneFollowingBounds (Q : Nat → List Nat) (W : List Nat) : Prop :=
  SevenOneZeroBackwardTrace Q W ∧
    ((Q 37).take 7=[8,6,6,8,3,0,10] ∨
     (Q 37).take 7=[8,6,6,8,7,10,9]) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=0 →
      4≤(Q 35).tail.tail.tail.tail.tail.tail.tail.headD 0 ∧
      (Q 35).tail.tail.tail.tail.tail.tail.tail.headD 0≤9) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
      9≤(Q 37).tail.tail.tail.tail.tail.tail.tail.headD 0 ∧
      (Q 37).tail.tail.tail.tail.tail.tail.tail.headD 0≤13)

theorem phase39_seven_one_following_bounds
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 1 W) :
    SevenOneFollowingBounds Q W := by
  have hZero := phase39_seven_one_zero_following_bounds Q W hKeep
  have hCover := (phase39_seven_one_actual_two_prefixes Q W hKeep).2
  refine ⟨hZero.1,hCover,hZero.2,?_⟩
  intro hTen
  obtain ⟨hSaved,D1,R,hD1,hR,h37,h38,hD1r,hRword,hRest,hD1f,hD1ne,hLower,hUpper⟩ :=
    phase39_seven_one_ten_following_bounds Q W hKeep hTen
  constructor
  · simpa only [h37,List.tail_cons,List.headD_cons] using hLower
  · simpa only [h37,List.tail_cons,List.headD_cons] using hUpper

theorem returning_phase39_seven_one_following_bounds
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hPrefix : Q 39=11::6::10::13::7::1::W) :
    SevenOneFollowingBounds Q W := by
  exact phase39_seven_one_following_bounds Q W
    (returning_phase39_ten_thirteen_seven_actual Q h 1 W (Or.inl rfl) hPrefix)

#print axioms phase34_nine_nine_fourteen_following_lower
#print axioms phase36_seven_ten_nine_following_upper
#print axioms phase39_seven_one_zero_following_bounds
#print axioms phase39_seven_one_ten_following_bounds
#print axioms phase39_seven_one_following_bounds
#print axioms returning_phase39_seven_one_following_bounds

end PhaseThirtyFourThirtyEightTenThirteenSevenOneFollowingBounds
end UniformCapLeftTailDynamics
