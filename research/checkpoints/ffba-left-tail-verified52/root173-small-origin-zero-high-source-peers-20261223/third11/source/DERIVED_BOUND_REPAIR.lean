import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenElevenTenFifteenSources

/-! Same-Q t16 late head restrictions. Complete phase46/48 words, true
carry inlets and terminal4 are retained. Source-only; native pending. -/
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
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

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

namespace PhaseFortyThreeSevenEightSixteenLateOpeningSources

def SixteenPhase46HeadRows (p r c j : Nat) : Prop :=
  (p=3 ∧ r=1 ∧ c=7 ∧ j=9) ∨
  (p=4 ∧ r=0 ∧ c=8 ∧ j=10) ∨
  (p=8 ∧ r=0 ∧ c=16 ∧ j=9) ∨
  (p=8 ∧ r=1 ∧ c=17 ∧ j=10)

def SixteenPhase48HeadRows (j t e n u : Nat) : Prop :=
  (j=9 ∧ t=1 ∧ e=9 ∧ n=7+u) ∨
  (j=10 ∧ e=t ∧ n=8+t)

private theorem phase48_small_source_scalar
    (j t e u n : Nat) (ht : t≤1) (hu : u≤1)
    (hjr : (j+t)/10=1) (hj11 : j≤11) (he : e=j%10+(j+t)%10)
    (hn : n=(e+1)%10+(7+(e+u)/10)) (hn9 : n≤9) :
    SixteenPhase48HeadRows j t e n u := by
  have hjSet : j=9 ∨ j=10 ∨ j=11 := by omega
  have htSet : t=0 ∨ t=1 := by omega
  have huSet : u=0 ∨ u=1 := by omega
  rcases hjSet with rfl | rfl | rfl <;>
    rcases htSet with rfl | rfl <;> rcases huSet with rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at he
  all_goals rcases he with rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hn
  all_goals rcases hn with rfl
  all_goals (simp [SixteenPhase48HeadRows] at hjr hn9 ⊢ <;> omega)

private theorem phase46_eleven_low_zero_scalar
    (p r c q j : Nat) (hr : r≤1) (hq : q≤1)
    (hpr : (p+r)/10=0) (hc : c=p%10+(p+r)%10)
    (hj : j=(c+1)%10+(11+(c+q)/10)%10)
    (hjSet : j=9 ∨ j=10) : SixteenPhase46HeadRows p r c j := by
  have hpSet : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨
      p=6 ∨ p=7 ∨ p=8 ∨ p=9 := by omega
  have hrSet : r=0 ∨ r=1 := by omega
  have hqSet : q=0 ∨ q=1 := by omega
  rcases hpSet with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hrSet with rfl | rfl <;> rcases hqSet with rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hc
  all_goals rcases hc with rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hj
  all_goals rcases hj with rfl
  all_goals (simp [SixteenPhase46HeadRows] at hpr hjSet ⊢ <;> omega)

abbrev SixteenLateHeadFacts (V C J E S : List Nat) : Prop :=
  C=aligned V 0 1 ∧ J=sixteenInnerPhase46 11 C ∧
  E=aligned J 0 1 ∧ sixteenInnerPhase48 E=S++[4] ∧
  SixteenPhase46HeadRows (V.headD 0) (exitCarry V.tail.reverse 1)
    (C.headD 0) (J.headD 0) ∧
  SixteenPhase48HeadRows (J.headD 0) (exitCarry J.tail.reverse 1)
    (E.headD 0) (S.headD 0) (exitCarry E.tail.reverse 0) ∧
  (V.headD 0=3 ∨ V.headD 0=4 ∨ V.headD 0=8)

/-- Complete actual phase46/48 maps, with the true low and reverse inlets,
restrict the same phase45 suffix head. No target width is assumed. -/
theorem sixteen_phase46_phase48_head_sources
    (V C J E S : List Nat)
    (hV : bounded V) (hC : bounded C) (hJ : bounded J) (hE : bounded E)
    (hVne : V≠[]) (hJne : J≠[]) (hSne : S≠[])
    (hVr : exitCarry V.reverse 1=0) (hJr : exitCarry J.reverse 1=1)
    (hCword : C=aligned V 0 1)
    (hJword : J=sixteenInnerPhase46 11 C)
    (hEword : E=aligned J 0 1)
    (h48 : sixteenInnerPhase48 E=S++[4]) (hS9 : S.headD 0≤9) :
    SixteenLateHeadFacts V C J E S := by
  obtain ⟨p,R,hVword⟩ := List.exists_cons_of_ne_nil hVne
  have hR : bounded R := fun x hx =>
    hV x (by rw [hVword]; exact List.mem_cons_of_mem p hx)
  have hr : exitCarry R.reverse 1≤1 := exit_bound R.reverse 1 (by decide)
    (fun x hx => hR x (List.mem_reverse.mp hx))
  have hpr : (p+exitCarry R.reverse 1)/10=0 := by
    simpa only [hVword,List.reverse_cons,exit_append,exitCarry] using hVr
  let c := p%10+(p+exitCarry R.reverse 1)%10
  let D := aligned R (p/10) 1
  have hCshape : C=c::D := by
    simpa only [hVword,aligned_cons,Nat.add_zero,c,D] using hCword
  have hD : bounded D := fun x hx =>
    hC x (by rw [hCshape]; exact List.mem_cons_of_mem c hx)
  have hq : exitCarry D.reverse 1≤1 := exit_bound D.reverse 1 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  obtain ⟨j,K,hJshape⟩ := List.exists_cons_of_ne_nil hJne
  have hK : bounded K := fun x hx =>
    hJ x (by rw [hJshape]; exact List.mem_cons_of_mem j hx)
  have ht : exitCarry K.reverse 1≤1 := exit_bound K.reverse 1 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hjr : (j+exitCarry K.reverse 1)/10=1 := by
    simpa only [hJshape,List.reverse_cons,exit_append,exitCarry] using hJr
  have hj : j=(c+1)%10+(11+(c+exitCarry D.reverse 1)/10)%10 := by
    simpa only [hJshape,hCshape,sixteenInnerPhase46,digits,exitCarry,
      List.reverse_cons,exit_append,List.cons_append,List.zipWith_cons_cons,
      List.headD_cons,Nat.reduceDiv] using
      congrArg (fun X : List Nat => X.headD 0) hJword
  have hp10 : p<10 := by omega
  have hpr10 : p+exitCarry R.reverse 1<10 := by omega
  have hc18 : c≤18 := by
    dsimp only [c]
    rw [Nat.mod_eq_of_lt hp10,Nat.mod_eq_of_lt hpr10]
    omega
  have hcq1 : (c+exitCarry D.reverse 1)/10≤1 := by omega
  have hcdigit : (c+1)%10<10 := Nat.mod_lt _ (by decide)
  have hhigh : (11+(c+exitCarry D.reverse 1)/10)%10≤2 := by omega
  have hj11 : j≤11 := by omega
  let e := j%10+(j+exitCarry K.reverse 1)%10
  let F := aligned K (j/10) 1
  have hEshape : E=e::F := by
    simpa only [hJshape,aligned_cons,Nat.add_zero,e,F] using hEword
  have hF : bounded F := fun x hx =>
    hE x (by rw [hEshape]; exact List.mem_cons_of_mem e hx)
  have hu : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  obtain ⟨n,T,hSshape⟩ := List.exists_cons_of_ne_nil hSne
  have hn : n=(e+1)%10+(7+(e+exitCarry F.reverse 0)/10) := by
    have hh := congrArg (fun X : List Nat => X.headD 0) h48
    simpa only [hEshape,hSshape,sixteenInnerPhase48,digits,exitCarry,
      List.reverse_cons,exit_append,List.cons_append,List.zipWith_cons_cons,
      List.headD_cons] using hh.symm
  have hn9 : n≤9 := by simpa only [hSshape,List.headD_cons] using hS9
  have hLate : SixteenPhase48HeadRows j (exitCarry K.reverse 1) e n
      (exitCarry F.reverse 0) :=
    phase48_small_source_scalar j (exitCarry K.reverse 1) e
      (exitCarry F.reverse 0) n ht hu hjr hj11 rfl hn hn9
  have hjSet : j=9 ∨ j=10 := by
    rcases hLate with h9 | h10
    · exact Or.inl h9.1
    · exact Or.inr h10.1
  have hFirst : SixteenPhase46HeadRows p (exitCarry R.reverse 1) c j :=
    phase46_eleven_low_zero_scalar p (exitCarry R.reverse 1) c
      (exitCarry D.reverse 1) j hr hq hpr rfl hj hjSet
  have hpSet : p=3 ∨ p=4 ∨ p=8 := by
    rcases hFirst with h3 | h4 | h80 | h81
    · exact Or.inl h3.1
    · exact Or.inr (Or.inl h4.1)
    · exact Or.inr (Or.inr h80.1)
    · exact Or.inr (Or.inr h81.1)
  refine ⟨hCword,hJword,hEword,h48,?_,?_,?_⟩
  · simpa only [hVword,hCshape,hJshape,List.headD_cons,List.tail_cons] using hFirst
  · simpa only [hJshape,hEshape,hSshape,List.headD_cons,List.tail_cons] using hLate
  · simpa only [hVword,List.headD_cons] using hpSet

abbrev SixteenLateOpeningActual (Q : Nat → List Nat) : Prop :=
  ∃ V C J E S : List Nat,
    Q 45=8::9::5::13::5::V ∧
    Q 46=(18::11::6::11::C)++[14] ∧
    Q 47=16::11::8::8::J ∧ Q 48=14::3::17::17::E ∧
    Q 49=7::8::11::16::S ∧
    V=(Q 45).tail.tail.tail.tail.tail ∧
    C++[14]=(Q 46).tail.tail.tail.tail ∧
    J=(Q 47).tail.tail.tail.tail ∧ E=(Q 48).tail.tail.tail.tail ∧
    S=(Q 49).tail.tail.tail.tail ∧
    bounded V ∧ bounded C ∧ bounded J ∧ bounded E ∧ bounded S ∧
    V≠[] ∧ C≠[] ∧ J≠[] ∧ E≠[] ∧ S≠[] ∧
    exitCarry V 0=1 ∧ exitCarry V.reverse 1=0 ∧
    exitCarry J 0=1 ∧ exitCarry J.reverse 1=1 ∧
    exitCarry S 1=0 ∧ exitCarry S.reverse 0=0 ∧
    7≤S.headD 0 ∧ S.headD 0≤9 ∧ SixteenLateHeadFacts V C J E S

abbrev SixteenElevenLateOpeningTrace (Q : Nat → List Nat) : Prop :=
  SixteenElevenTenFifteenTrace Q ∧ SixteenLateOpeningActual Q

/-- The entire earlier third11 trace is retained; the late maps use the
identical suffixes selected by the accepted t16 producer. -/
theorem sixteen_eleven_late_opening_sources
    (Q : Nat → List Nat) (hTrace : SixteenElevenTenFifteenTrace Q) :
    SixteenElevenLateOpeningTrace Q := by
  have hTraceKeep := hTrace
  have hOpening : SixteenElevenThirteenOpeningTrace Q := hTrace.1
  have hThirteen : SixteenElevenThirteenTrace Q := hOpening.1
  have hOnly : SixteenThirteenOnlyTrace Q := hThirteen.1
  have hRemaining : ElevenOneSixteenRemainingJoinedTrace Q := hOnly.1.1
  have hDeep : SixteenRemainingTrace Q := hRemaining.2
  have hFive : MiddleThirteenElevenFiveTrace Q := hThirteen.2.2.1
  obtain ⟨R0,E0,P0,Y0,h42five,h43five,h44five,h45five,hRestFive⟩ := hFive
  obtain ⟨o,t,a,b,V,C,J,E,S,h45,h46,h47,h48word,h49,
    hV,hC,hJ,hE,hS,hVne,hCne,hJne,hEne,hSne,hRows,
    hCword,hVf,hJword,hEword,hJf,hJr,h48,hSf,hSr,hS7,hS9⟩ := hDeep
  have hOT : o=13 ∧ t=5 ∧ V=P0 := by
    simpa only [List.cons.injEq] using h45.symm.trans h45five
  have ho13 : o=13 := hOT.1
  have ht5 : t=5 := hOT.2.1
  have hSelected : a=6 ∧ b=11 ∧ exitCarry V.reverse 1=0 := by
    rcases hRows with h0 | h5 | h10 | h15
    · have ht0 : t=0 := h0.2.1
      omega
    · exact ⟨h5.2.2.2.2,h5.2.2.2.1,h5.2.2.1⟩
    · have ho17 : o=17 := h10.1
      omega
    · have ho17 : o=17 := h15.1
      omega
  have h45new : Q 45=8::9::5::13::5::V := by
    simpa only [ho13,ht5] using h45
  have h46new : Q 46=(18::11::6::11::C)++[14] := by
    simpa only [hSelected.1,hSelected.2.1] using h46
  have hCnew : C=aligned V 0 1 := by
    simpa only [ht5,Nat.reduceAdd,Nat.reduceDiv] using hCword
  have hVf0 : exitCarry V 0=1 := by
    simpa only [ht5,Nat.reduceAdd,Nat.reduceDiv] using hVf
  have hJnew : J=sixteenInnerPhase46 11 C := by
    simpa only [hSelected.2.1] using hJword
  have hRaw := sixteen_phase46_phase48_head_sources V C J E S
    hV hC hJ hE hVne hJne hSne hSelected.2.2 hJr
    hCnew hJnew hEword h48 hS9
  refine ⟨hTraceKeep,V,C,J,E,S,h45new,h46new,h47,h48word,h49,
    ?_,?_,?_,?_,?_,hV,hC,hJ,hE,hS,hVne,hCne,hJne,hEne,hSne,
    hVf0,hSelected.2.2,hJf,hJr,hSf,hSr,hS7,hS9,hRaw⟩
  · simp only [h45new,List.tail_cons]
  · simp only [h46new,List.cons_append,List.tail_cons]
  · simp only [h47,List.tail_cons]
  · simp only [h48word,List.tail_cons]
  · simp only [h49,List.tail_cons]

theorem returning_phase43_seven_eight_sixteen_eleven_late_opening_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    ((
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
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateOpeningTrace Q) := by
  have hKeep := returning_phase43_seven_eight_sixteen_eleven_ten_fifteen_sources Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16 h39
  exact sixteen_eleven_late_opening_sources Q (hKeep.2 h11 hone h16 h39)

theorem returning_phase12_two_second9_seven_eight_sixteen_eleven_late_opening_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    ((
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
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateOpeningTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_sixteen_eleven_ten_fifteen_sources Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16 h39
  exact sixteen_eleven_late_opening_sources Q (hKeep.2 h11 hone h16 h39)

#print axioms sixteen_phase46_phase48_head_sources
#print axioms sixteen_eleven_late_opening_sources
#print axioms returning_phase43_seven_eight_sixteen_eleven_late_opening_sources
#print axioms returning_phase12_two_second9_seven_eight_sixteen_eleven_late_opening_sources
end PhaseFortyThreeSevenEightSixteenLateOpeningSources
end UniformCapLeftTailDynamics
