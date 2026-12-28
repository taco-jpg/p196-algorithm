import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenTenOnly

/-! Same-Q phase44 and phase46/48 restrictions in the remaining third10 arm.
All complete physical words and terminal cuts are retained. The old late head
classifier is reused; only its actual-parent application and the new phase44
head join are proved here. All pending suppliers remain conditional. -/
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

namespace PhaseFortyThreeSevenEightSixteenTenLateSources


def tenPhase44TwoRemainder (E : List Nat) : List Nat :=
  List.zipWith (·+·) (digits E 0++[8+exitCarry E 0])
    ((2+exitCarry E.reverse 0)::(digits E.reverse 0).reverse)

theorem thirteen_phase44_two_complete_factor
    (E : List Nat) (hE : bounded E) :
    thirteenPhase44Tail (2::E)=5::tenPhase44TwoRemainder E := by
  have hr : exitCarry E.reverse 0≤1 := exit_bound E.reverse 0 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have hdiv : (2+exitCarry E.reverse 0)/10=0 :=
    Nat.div_eq_of_lt (by omega)
  have hmod : (2+exitCarry E.reverse 0)%10=2+exitCarry E.reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  unfold thirteenPhase44Tail tenPhase44TwoRemainder
  rw [ffba_seven_eight_reverse_digits_cons 2 E 0]
  simp only [digits,exitCarry,List.reverse_cons,exit_append,hdiv,hmod,
    List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,
    Nat.reduceMod,Nat.add_zero]

def TenPhase44HighRows (r t e p : Nat) : Prop :=
  (r=10 ∧ t=0 ∧ e=1 ∧ p=3) ∨
  (r=10 ∧ t=1 ∧ e=2 ∧ p=4) ∨
  (r=12 ∧ t=1 ∧ e=6 ∧ p=8) ∨
  (r=14 ∧ t=1 ∧ e=10 ∧ p=3) ∨
  (r=15 ∧ t=0 ∧ e=11 ∧ p=4) ∨
  (r=17 ∧ t=0 ∧ e=15 ∧ p=8)

def TenPhase44LowRows (r t e p : Nat) : Prop :=
  (r=0 ∧ t=0 ∧ e=1 ∧ p=3) ∨
  (r=0 ∧ t=1 ∧ e=2 ∧ p=4) ∨
  (r=2 ∧ t=1 ∧ e=6 ∧ p=8) ∨
  (r=4 ∧ t=1 ∧ e=10 ∧ p=3) ∨
  (r=5 ∧ t=0 ∧ e=11 ∧ p=4) ∨
  (r=7 ∧ t=0 ∧ e=15 ∧ p=8)


def TenPhase44SmallHighRows (r t e p : Nat) : Prop :=
  (r=10 ∧ t=0 ∧ e=1 ∧ p=3) ∨
  (r=10 ∧ t=1 ∧ e=2 ∧ p=4) ∨
  (r=12 ∧ t=1 ∧ e=6 ∧ p=8)

private theorem ten_phase44_high_small (r t e p : Nat)
    (hRows : TenPhase44HighRows r t e p) (hr : r≤12) :
    TenPhase44SmallHighRows r t e p := by
  rcases hRows with h0 | h1 | h2 | h3 | h4 | h5
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h2)
  · have h14 : r=14 := h3.1
    omega
  · have h15 : r=15 := h4.1
    omega
  · have h17 : r=17 := h5.1
    omega

private theorem ten_phase44_high_scalar (r t q e p : Nat)
    (hr : r≤18) (ht : t≤1) (hq : q≤1)
    (hquot : (r+t)/10=1)
    (he : e=(r+1)%10+(r+t)%10)
    (hp : p=e%10+2+(e+q)/10)
    (hSmall : p=3 ∨ p=4 ∨ p=8) :
    TenPhase44HighRows r t e p := by
  have hrCases : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 := by omega
  have htCases : t=0 ∨ t=1 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  subst e
  subst p
  rcases hrCases with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr <;> subst r <;>
    rcases htCases with ht | ht <;> subst t <;>
    rcases hqCases with hq | hq <;> subst q <;>
    simp only [TenPhase44HighRows,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hquot hSmall ⊢ <;>
    (first | decide | omega)

private theorem ten_phase44_low_scalar (r t q e p : Nat)
    (hr : r≤18) (ht : t≤1) (hq : q≤1)
    (hquot : (r+t)/10=0)
    (he : e=(r+1)%10+(r+t)%10)
    (hp : p=(e+1)%10+1+(e+q)/10)
    (hSmall : p=3 ∨ p=4 ∨ p=8) :
    TenPhase44LowRows r t e p := by
  have hrCases : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 := by omega
  have htCases : t=0 ∨ t=1 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  subst e
  subst p
  rcases hrCases with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr <;> subst r <;>
    rcases htCases with ht | ht <;> subst t <;>
    rcases hqCases with hq | hq <;> subst q <;>
    simp only [TenPhase44LowRows,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hquot hSmall ⊢ <;>
    (first | decide | omega)

theorem ten_phase44_two_head_rows
    (R E S : List Nat) (hR : bounded R) (hE : bounded E)
    (hRne : R≠[]) (hSne : S≠[])
    (hRr : exitCarry R.reverse 0=1)
    (hEword : E=aligned R 1 0)
    (h44 : thirteenPhase44Tail (2::E)=(5::S)++[16])
    (hSmall : S.headD 0=3 ∨ S.headD 0=4 ∨ S.headD 0=8) :
    TenPhase44HighRows (R.headD 0) (exitCarry R.tail.reverse 0)
      (E.headD 0) (S.headD 0) := by
  obtain ⟨r,A,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hr : r≤18 := hR r (by rw [hRshape]; exact List.mem_cons_self)
  have hA : bounded A := fun x hx =>
    hR x (by rw [hRshape]; exact List.mem_cons_of_mem r hx)
  have ht : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hquot : (r+exitCarry A.reverse 0)/10=1 := by
    simpa only [hRshape,List.reverse_cons,exit_append,exitCarry] using hRr
  let e := (r+1)%10+(r+exitCarry A.reverse 0)%10
  let D := aligned A ((r+1)/10) 0
  have hEshape : E=e::D := by
    simpa only [hRshape,aligned_cons,e,D] using hEword
  have hD : bounded D := fun x hx =>
    hE x (by rw [hEshape]; exact List.mem_cons_of_mem e hx)
  have hq : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hCut : tenPhase44TwoRemainder E=S++[16] := by
    have hh := congrArg List.tail
      ((thirteen_phase44_two_complete_factor E hE).symm.trans h44)
    simpa only [List.cons_append,List.tail_cons] using hh
  obtain ⟨p,T,hSshape⟩ := List.exists_cons_of_ne_nil hSne
  have hp : p=e%10+2+(e+exitCarry D.reverse 0)/10 := by
    simpa only [hEshape,hSshape,tenPhase44TwoRemainder,digits,
      List.cons_append,List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,Nat.add_zero,Nat.add_assoc] using
      (congrArg (fun X : List Nat => X.headD 0) hCut).symm
  have hSmallP : p=3 ∨ p=4 ∨ p=8 := by
    simpa only [hSshape,List.headD_cons] using hSmall
  have hRows := ten_phase44_high_scalar r (exitCarry A.reverse 0)
    (exitCarry D.reverse 0) e p hr ht hq hquot rfl hp hSmallP
  simpa only [hRshape,hEshape,hSshape,List.headD_cons,List.tail_cons] using hRows

theorem ten_phase44_eleven_head_rows
    (R E S : List Nat) (hR : bounded R) (hE : bounded E)
    (hRne : R≠[]) (hSne : S≠[])
    (hRr : exitCarry R.reverse 0=0)
    (hEword : E=aligned R 1 0)
    (h44 : thirteenPhase44Tail (11::E)=(5::S)++[16])
    (hSmall : S.headD 0=3 ∨ S.headD 0=4 ∨ S.headD 0=8) :
    TenPhase44LowRows (R.headD 0) (exitCarry R.tail.reverse 0)
      (E.headD 0) (S.headD 0) := by
  obtain ⟨r,A,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hr : r≤18 := hR r (by rw [hRshape]; exact List.mem_cons_self)
  have hA : bounded A := fun x hx =>
    hR x (by rw [hRshape]; exact List.mem_cons_of_mem r hx)
  have ht : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hquot : (r+exitCarry A.reverse 0)/10=0 := by
    simpa only [hRshape,List.reverse_cons,exit_append,exitCarry] using hRr
  let e := (r+1)%10+(r+exitCarry A.reverse 0)%10
  let D := aligned A ((r+1)/10) 0
  have hEshape : E=e::D := by
    simpa only [hRshape,aligned_cons,e,D] using hEword
  have hD : bounded D := fun x hx =>
    hE x (by rw [hEshape]; exact List.mem_cons_of_mem e hx)
  have hq : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hCut : thirteenElevenPhase44Tail E=S++[16] := by
    have hh := congrArg List.tail
      ((thirteen_phase44_eleven_complete_factor E hE).symm.trans h44)
    simpa only [List.cons_append,List.tail_cons] using hh
  obtain ⟨p,T,hSshape⟩ := List.exists_cons_of_ne_nil hSne
  have hp : p=(e+1)%10+1+(e+exitCarry D.reverse 0)/10 := by
    simpa only [hEshape,hSshape,thirteenElevenPhase44Tail,digits,
      List.cons_append,List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,Nat.add_assoc] using
      (congrArg (fun X : List Nat => X.headD 0) hCut).symm
  have hSmallP : p=3 ∨ p=4 ∨ p=8 := by
    simpa only [hSshape,List.headD_cons] using hSmall
  have hRows := ten_phase44_low_scalar r (exitCarry A.reverse 0)
    (exitCarry D.reverse 0) e p hr ht hq hquot rfl hp hSmallP
  simpa only [hRshape,hEshape,hSshape,List.headD_cons,List.tail_cons] using hRows

theorem sixteen_thirteen_late_opening_actual
    (Q : Nat → List Nat) (hOnly : SixteenThirteenOnlyTrace Q) :
    SixteenThirteenOnlyTrace Q ∧ SixteenLateOpeningActual Q := by
  have hDeep : SixteenRemainingTrace Q := hOnly.1.1.2
  obtain ⟨o,t,a,b,V,C,J,E,S,h45,h46,h47,h48word,h49,
    hV,hC,hJ,hE,hS,hVne,hCne,hJne,hEne,hSne,hRows,
    hCword,hVf,hJword,hEword,hJf,hJr,h48,hSf,hSr,hS7,hS9⟩ := hDeep
  have ho13 : o=13 := by
    simpa only [h45,List.tail_cons,List.headD_cons] using hOnly.2.2.2.1
  have ht5 : t=5 := by
    simpa only [h45,List.tail_cons,List.headD_cons] using hOnly.2.2.2.2.1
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
  refine ⟨hOnly,V,C,J,E,S,h45new,h46new,h47,h48word,h49,
    ?_,?_,?_,?_,?_,hV,hC,hJ,hE,hS,hVne,hCne,hJne,hEne,hSne,
    hVf0,hSelected.2.2,hJf,hJr,hSf,hSr,hS7,hS9,hRaw⟩
  · simp only [h45new,List.tail_cons]
  · simp only [h46new,List.cons_append,List.tail_cons]
  · simp only [h47,List.tail_cons]
  · simp only [h48word,List.tail_cons]
  · simp only [h49,List.tail_cons]

theorem sixteen_late_opening_actual_head_set
    (Q : Nat → List Nat) (hActual : SixteenLateOpeningActual Q) :
    (Q 45).tail.tail.tail.tail.tail.headD 0=3 ∨
      (Q 45).tail.tail.tail.tail.tail.headD 0=4 ∨
      (Q 45).tail.tail.tail.tail.tail.headD 0=8 := by
  obtain ⟨V,C,J,E,S,h45,h46,h47,h48,h49,
    hVactual,hCactual,hJactual,hEactual,hSactual,
    hV,hC,hJ,hE,hS,hVne,hCne,hJne,hEne,hSne,
    hVf,hVr,hJf,hJr,hSf,hSr,hS7,hS9,hRaw⟩ := hActual
  simpa only [h45,List.tail_cons] using hRaw.2.2.2.2.2.2


theorem phase42_kten_remainder_head_upper
    (H R : List Nat) (m : Nat) (hH : bounded H) (hRne : R≠[])
    (hm : m=2 ∨ m=11)
    (hMap : phase42EightTenRemainder H m=R++[4]) :
    R.headD 0≤12 ∧ (m=11 → R.headD 0≤11) := by
  obtain ⟨r,T,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hMapR : phase42EightTenRemainder H m=(r::T)++[4] := by
    simpa only [hRshape] using hMap
  cases H with
  | nil =>
      have hr4 : r=4 := by
        rcases hm with rfl | rfl
        · exact (congrArg (fun X : List Nat => X.headD 0) hMapR).symm
        · exact (congrArg (fun X : List Nat => X.headD 0) hMapR).symm
      refine ⟨?_,?_⟩
      · simpa only [hRshape,List.headD_cons,hr4] using (show (4:Nat)≤12 by decide)
      · intro h11
        simpa only [hRshape,List.headD_cons,hr4] using (show (4:Nat)≤11 by decide)
  | cons a A =>
      have hq : exitCarry (a::A).reverse 0≤1 :=
        exit_bound (a::A).reverse 0 (by decide)
          (fun x hx => hH x (List.mem_reverse.mp hx))
      have hqCases : exitCarry (a::A).reverse 0=0 ∨
          exitCarry (a::A).reverse 0=1 := by omega
      have hrHead : r=(a+(m+1)/10)%10+
          (m+exitCarry (a::A).reverse 0)%10 := by
        simpa only [phase42EightTenRemainder,digits,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons] using
          (congrArg (fun X : List Nat => X.headD 0) hMapR).symm
      have hd : (a+(m+1)/10)%10<10 := Nat.mod_lt _ (by decide)
      have hpad3 : (m+exitCarry (a::A).reverse 0)%10≤3 := by
        rcases hm with rfl | rfl <;>
          rcases hqCases with hq | hq <;> rw [hq] <;> decide
      have hr12 : r≤12 := by omega
      refine ⟨?_,?_⟩
      · simpa only [hRshape,List.headD_cons] using hr12
      · intro hm11
        have hpad2 : (m+exitCarry (a::A).reverse 0)%10≤2 := by
          rw [hm11]
          rcases hqCases with hq | hq <;> rw [hq] <;> decide
        have hr11 : r≤11 := by omega
        simpa only [hRshape,List.headD_cons] using hr11

abbrev TenKTenUpperFacts (Q : Nat → List Nat) : Prop :=
  (Q 43).tail.tail.tail.tail.headD 0=10 →
    (Q 43).tail.tail.tail.tail.tail.headD 0≤12 ∧
    ((Q 43).tail.tail.tail.tail.tail.headD 0=12 →
      (Q 39).tail.tail.tail.tail.headD 0=6)

theorem sixteen_ten_kten_actual_upper
    (Q : Nat → List Nat) (hTen : SixteenTenOnlyTrace Q) :
    TenKTenUpperFacts Q := by
  intro h10
  have hKTen : MiddleThirteenTenKTenTrace Q := hTen.1.2.2.2.2.2 h10
  obtain ⟨R38,u,b,y,m,V,F,Z,H,R,E,S,h38,h39,h40,h41,h42,h43,h44,h45,
    hR38,hV,hF,hZ,hH,hR,hE,hS,hVr,hFword,hHword,hRows,
    h38map,h40map,h42map,hRr,hRf,hRne,hEword,hSf,hSr,hSne,h44map⟩ := hKTen
  have hm : m=2 ∨ m=11 := by
    rcases hRows with h6 | h8
    · exact Or.inl h6.2.2.2.2
    · exact Or.inr h8.2.2.2.2
  have hUpper := phase42_kten_remainder_head_upper H R m hH hRne hm h42map
  refine ⟨?_,?_⟩
  · simpa only [h43,List.tail_cons] using hUpper.1
  · intro h12
    have hr12 : R.headD 0=12 := by
      simpa only [h43,List.tail_cons] using h12
    rcases hRows with h6 | h8
    · simpa only [h39,List.tail_cons,List.headD_cons] using h6.1
    · have hr11 : R.headD 0≤11 := hUpper.2 h8.2.2.2.2
      omega

def TenPhase44ActualRows (Q : Nat → List Nat) : Prop :=
  ((Q 43).tail.tail.tail.tail.headD 0=10 ∧
    TenPhase44SmallHighRows ((Q 43).tail.tail.tail.tail.tail.headD 0)
      (exitCarry (Q 43).tail.tail.tail.tail.tail.tail.reverse 0)
      ((Q 44).tail.tail.tail.tail.tail.headD 0)
      ((Q 45).tail.tail.tail.tail.tail.headD 0)) ∨
  ((Q 43).tail.tail.tail.tail.headD 0=15 ∧
    TenPhase44LowRows ((Q 43).tail.tail.tail.tail.tail.headD 0)
      (exitCarry (Q 43).tail.tail.tail.tail.tail.tail.reverse 0)
      ((Q 44).tail.tail.tail.tail.tail.headD 0)
      ((Q 45).tail.tail.tail.tail.tail.headD 0))

abbrev SixteenTenLateTrace (Q : Nat → List Nat) : Prop :=
  SixteenTenOnlyTrace Q ∧ SixteenLateOpeningActual Q ∧
    TenPhase44ActualRows Q ∧ TenKTenUpperFacts Q

theorem sixteen_ten_late_sources
    (Q : Nat → List Nat) (hTen : SixteenTenOnlyTrace Q) :
    SixteenTenLateTrace Q := by
  have hOnly : SixteenThirteenOnlyTrace Q := hTen.1.1
  have hLate : SixteenLateOpeningActual Q :=
    (sixteen_thirteen_late_opening_actual Q hOnly).2
  have hSmall := sixteen_late_opening_actual_head_set Q hLate
  have hSources : MiddleThirteenTenSourceTrace Q := hTen.1.2.1
  have hUpper : TenKTenUpperFacts Q := sixteen_ten_kten_actual_upper Q hTen
  refine ⟨hTen,hLate,?_,hUpper⟩
  obtain ⟨P,D,X,N,K,A,S,R,E,k,a,h39,h40,h41,h42,h43,h44word,h45,
    hKword,hAword,hP,hD,hX,hN,hK,hA,hS,hR,hE,
    hDword,hPr,h40map,hNword,hXr,h42map,hKf,hKr,hAalign,hEword,
    hRne,hRf,hSf,hSr,hSne,hRows,h44⟩ := hSources
  have hSmallS : S.headD 0=3 ∨ S.headD 0=4 ∨ S.headD 0=8 := by
    simpa only [h45,List.tail_cons] using hSmall
  rcases hRows with h10 | h15
  · have h44cut : thirteenPhase44Tail (2::E)=(5::S)++[16] := by
      simpa only [h10.2.2] using h44
    have hHeads := ten_phase44_two_head_rows R E S hR hE hRne hSne
      h10.2.1 hEword h44cut hSmallS
    have hK10 : (Q 43).tail.tail.tail.tail.headD 0=10 := by
      simpa only [h43,hKword,List.tail_cons,List.headD_cons] using h10.1
    have hR12 : R.headD 0≤12 := by
      simpa only [h43,hKword,List.tail_cons] using (hUpper hK10).1
    have hSmallHeads := ten_phase44_high_small (R.headD 0)
      (exitCarry R.tail.reverse 0) (E.headD 0) (S.headD 0) hHeads hR12
    refine Or.inl ⟨hK10,?_⟩
    simpa only [h43,hKword,h44word,hAword,h45,List.tail_cons,List.headD_cons] using hSmallHeads
  · have h44cut : thirteenPhase44Tail (11::E)=(5::S)++[16] := by
      simpa only [h15.2.2] using h44
    have hHeads := ten_phase44_eleven_head_rows R E S hR hE hRne hSne
      h15.2.1 hEword h44cut hSmallS
    refine Or.inr ⟨?_,?_⟩
    · simpa only [h43,hKword,List.tail_cons,List.headD_cons] using h15.1
    · simpa only [h43,hKword,h44word,hAword,h45,List.tail_cons,List.headD_cons] using hHeads

theorem returning_phase43_seven_eight_sixteen_ten_late
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    (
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
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenLateTrace Q) := by
  have hKeep :=
    PhaseFortyThreeSevenEightSixteenTenOnly.returning_phase43_seven_eight_sixteen_ten_only Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16
  exact sixteen_ten_late_sources Q (hKeep.2 h11 hone h16)

theorem returning_phase12_two_second9_seven_eight_sixteen_ten_late
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    (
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
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenLateTrace Q) := by
  have hKeep :=
    PhaseFortyThreeSevenEightSixteenTenOnly.returning_phase12_two_second9_seven_eight_sixteen_ten_only Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16
  exact sixteen_ten_late_sources Q (hKeep.2 h11 hone h16)

#print axioms thirteen_phase44_two_complete_factor
#print axioms ten_phase44_two_head_rows
#print axioms ten_phase44_eleven_head_rows
#print axioms sixteen_thirteen_late_opening_actual
#print axioms sixteen_late_opening_actual_head_set
#print axioms phase42_kten_remainder_head_upper
#print axioms sixteen_ten_kten_actual_upper
#print axioms sixteen_ten_late_sources
#print axioms returning_phase43_seven_eight_sixteen_ten_late
#print axioms returning_phase12_two_second9_seven_eight_sixteen_ten_late

end PhaseFortyThreeSevenEightSixteenTenLateSources
end UniformCapLeftTailDynamics
