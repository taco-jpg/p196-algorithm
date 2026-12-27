import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightFollowingSources
import Lean.PrivateName

/-! The actual second8 word retains a leading17 phase50 cut with low1.
Its same following word enters phase52 with aligned inlets1/1. The full
terminal16/10 equations remove the two boundary port configurations.
All original physical producers remain literal. This source is uncompiled. -/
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
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "ffba_seven_eight_leading_phase52_factor" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeFiveFollowing
    `UniformCapLeftTailDynamics.PhaseFortyThreeThreeFiveFollowing.phase52_nine_zero_factor))

namespace PhaseFortyThreeSevenEightLeadingSources

def eightPhase50Inner (E : List Nat) : List Nat :=
  List.zipWith (·+·) (digits E 1++[8+exitCarry E 1])
    ((7+exitCarry E.reverse 0)::(digits E.reverse 0).reverse)

def EightLeadingRows (r c x u z f s d : Nat) : Prop :=
  (r=10 ∧ c=1 ∧ x=1 ∧ u=9 ∧ z=1 ∧ f=0 ∧ s=10) ∨
  (r=11 ∧ c=0 ∧ x=2 ∧ u=10 ∧ z=0 ∧ f=1 ∧ s=11) ∨
  (r=11 ∧ c=0 ∧ x=2 ∧ u=10 ∧ z=1 ∧ f=2 ∧ s=12) ∨
  (r=11 ∧ c=1 ∧ x=3 ∧ u=11 ∧ z=0 ∧ f=3 ∧ s=13) ∨
  (r=11 ∧ c=1 ∧ x=3 ∧ u=11 ∧ z=1 ∧ f=4 ∧ s=14) ∨
  (r=12 ∧ c=0 ∧ x=4 ∧ u=12 ∧ z=0 ∧ f=5 ∧ s=15) ∨
  (r=12 ∧ c=0 ∧ x=4 ∧ u=12 ∧ z=1 ∧ f=6 ∧ s=16) ∨
  (r=12 ∧ c=1 ∧ x=5 ∧ u=13 ∧ z=0 ∧ f=7 ∧ s=17) ∨
  (r=12 ∧ c=1 ∧ x=5 ∧ u=13 ∧ z=1 ∧ f=8 ∧ s=18) ∨
  (r=13 ∧ c=0 ∧ x=6 ∧ u=14 ∧ z=0 ∧ f=9 ∧ s=9 ∧ d=0)

private theorem source_interval_arithmetic (r c : Nat)
    (hrlo : 10≤r) (hrhi : r≤13) (hc : c≤1) :
    r/10=1 ∧ r%10+(r+c)%10=2*(r-10)+c ∧ 2*(r-10)+c≤7 := by
  constructor
  · omega
  · constructor <;> omega

private theorem seventeen_padding (e : Nat) (he : e≤1) :
    (17+e)/10=1 ∧ (17+e)%10=7+e := by
  constructor <;> omega

private theorem small_reverse_quotient (x e : Nat) (hx : x≤7) (he : e≤1) :
    (x+e)/10=0 := by omega

private theorem small_residual_head (x : Nat) (hx : x≤7) :
    (x+1)%10+7=x+8 := by omega

private theorem fourteen_sixty_selected (y s e : Nat)
    (h : ThreeSixtyPhase52Rows 14 1 y s e) :
    y=9 ∧ s=5 ∧ e=0 := by
  rcases h with h9 | h10 | h14 | h15
  all_goals exact ⟨by omega,by omega,by omega⟩

private theorem eight_leading_scalar (r c x u z f s d : Nat)
    (hrlo : 10≤r) (hrhi : r≤13) (hc : c≤1) (hz : z≤1)
    (hx : x=2*(r-10)+c) (hu : u=x+8)
    (hU : (u+z)/10=1)
    (hf : f=(u+1)%10+(u+z)%10)
    (hF : (f+d)/10=0) (hs : s=(f+1)%10+9) :
    EightLeadingRows r c x u z f s d := by
  have hrset : r=10 ∨ r=11 ∨ r=12 ∨ r=13 := by omega
  have hcset : c=0 ∨ c=1 := by omega
  have hzset : z=0 ∨ z=1 := by omega
  rcases hrset with rfl | rfl | rfl | rfl
  all_goals rcases hcset with rfl | rfl
  all_goals simp only [Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] at hx
  all_goals subst x
  all_goals simp only [Nat.reduceAdd] at hu
  all_goals subst u
  all_goals rcases hzset with rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod] at hf
  all_goals subst f
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod] at hs
  all_goals subst s
  all_goals (simp [EightLeadingRows] <;> omega)

private theorem eight_leading_port_projection (r c x u z f s d : Nat)
    (h : EightLeadingRows r c x u z f s d) :
    (r=10 → c=1) ∧ (r=13 → c=0) := by
  rcases h with h | h | h | h | h | h | h | h | h | h
  all_goals constructor <;> intro hrc <;> omega

/-- Peeling the literal17 retains low1, reverse inlet0 and the entire
terminal8+actual forward outlet. The suffix may be empty. -/
theorem phase50_seventeen_inner_factor
    (E : List Nat) (hE : bounded E) :
    phase50SevenResidual (17::E) 15=14::eightPhase50Inner E := by
  have he : exitCarry E.reverse 0≤1 := exit_bound E.reverse 0 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have hbit := seventeen_padding (exitCarry E.reverse 0) he
  unfold phase50SevenResidual eightPhase50Inner
  rw [ffba_seven_six_zero_reverse_digits_cons 17 E 0]
  simp only [digits,List.reverse_cons,exit_append,exitCarry,hbit.1,hbit.2,
    List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,
    Nat.reduceMod,Nat.add_zero]

/-- The source R.tail has actual forward inlet1. The complete terminal16
map establishes the same U is nonempty before its first cell is used. -/
theorem phase50_eight_leading_complete
    (R X J : List Nat) (hR : bounded R) (hX : bounded X) (hJ : bounded J)
    (hRne : R≠[]) (hJne : J≠[])
    (hrlo : 10≤R.headD 0) (hrhi : R.headD 0≤13)
    (hRf : exitCarry R 0=0) (hRr : exitCarry R.reverse 0=1)
    (hXdef : X=aligned (8::R) 0 0)
    (hmap : phase50SevenResidual X 15=J++[16])
    (hJhead : J.headD 0=14) (hJtail : exitCarry J.tail.reverse 1=1) :
    ∃ (r x : Nat) (T B U : List Nat),
      R=r::T ∧ x=2*(r-10)+exitCarry T.reverse 0 ∧
      B=aligned T 1 0 ∧ X=17::x::B ∧ J=14::U ∧
      bounded T ∧ bounded B ∧ bounded U ∧
      T≠[] ∧ B≠[] ∧ U≠[] ∧
      10≤r ∧ r≤13 ∧ x≤7 ∧
      exitCarry T 1=0 ∧ exitCarry U.reverse 1=1 ∧
      exitCarry (x::B).reverse 0=0 ∧
      B.length=T.length ∧ U.length=B.length+1 ∧
      eightPhase50Inner (x::B)=U++[16] ∧ U.headD 0=x+8 := by
  obtain ⟨r,T,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hT : bounded T := by
    intro a ha
    apply hR a
    rw [hRshape]
    exact List.mem_cons_of_mem r ha
  have hrlo' : 10≤r := by simpa only [hRshape,List.headD_cons] using hrlo
  have hrhi' : r≤13 := by simpa only [hRshape,List.headD_cons] using hrhi
  have hc : exitCarry T.reverse 0≤1 := exit_bound T.reverse 0 (by decide)
    (fun a ha => hT a (List.mem_reverse.mp ha))
  have hcalc := source_interval_arithmetic r (exitCarry T.reverse 0)
    hrlo' hrhi' hc
  let x := 2*(r-10)+exitCarry T.reverse 0
  let B := aligned T 1 0
  have hx : x≤7 := hcalc.2.2
  have hcell : r%10+(r+exitCarry T.reverse 0)%10=x := hcalc.2.1
  have hRaligned : aligned R 0 0=x::B := by
    have hh := aligned_cons r T 0 0
    simpa only [hRshape,Nat.add_zero,hcalc.1,hcell,B] using hh
  have hXword : X=17::x::B := by
    have hh := hXdef.trans (aligned_cons 8 R 0 0)
    simpa only [hRr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hRaligned] using hh
  have hE : bounded (x::B) := by
    intro a ha
    apply hX a
    rw [hXword]
    exact List.mem_cons_of_mem 17 ha
  have hB : bounded B := by
    intro a ha
    exact hE a (List.mem_cons_of_mem x ha)
  have hTf : exitCarry T 1=0 := by
    simpa only [hRshape,exitCarry,Nat.add_zero,hcalc.1] using hRf
  have hTne : T≠[] := by
    intro hn
    exact (by decide : ¬ ((1:Nat)=0)) (by simpa only [hn,exitCarry] using hTf)
  have hBT : B.length=T.length := by
    simp only [B,N152CarrySeparation.NeutralRunInverse.aligned,
      List.length_zipWith,List.length_reverse,digits_length,Nat.min_self]
  have hBne : B≠[] := by
    intro hn
    apply hTne
    apply List.length_eq_zero.mp
    simpa only [hn,List.length_nil] using hBT.symm
  obtain ⟨j,U,hJshape⟩ := List.exists_cons_of_ne_nil hJne
  have hj14 : j=14 := by simpa only [hJshape,List.headD_cons] using hJhead
  have hJword : J=14::U := by simpa only [hj14] using hJshape
  have hU : bounded U := by
    intro a ha
    apply hJ a
    rw [hJword]
    exact List.mem_cons_of_mem 14 ha
  have hUr : exitCarry U.reverse 1=1 := by
    simpa only [hJword,List.tail_cons] using hJtail
  have hb : exitCarry B.reverse 0≤1 := exit_bound B.reverse 0 (by decide)
    (fun a ha => hB a (List.mem_reverse.mp ha))
  have hEr : exitCarry (x::B).reverse 0=0 := by
    have hh := small_reverse_quotient x (exitCarry B.reverse 0) hx hb
    simpa only [List.reverse_cons,exit_append,exitCarry] using hh
  have hcut : eightPhase50Inner (x::B)=U++[16] := by
    have hfull : phase50SevenResidual (17::x::B) 15=(14::U)++[16] := by
      simpa only [hXword,hJword] using hmap
    have hh : 14::eightPhase50Inner (x::B)=14::(U++[16]) := by
      simpa only [List.cons_append] using
        (phase50_seventeen_inner_factor (x::B) hE).symm.trans hfull
    exact (List.cons.inj hh).2
  have hEU : (x::B).length=U.length := by
    have hh : (x::B).length+1=U.length+1 := by
      simpa only [eightPhase50Inner,List.length_zipWith,List.length_append,
        List.length_cons,List.length_nil,digits_length,List.length_reverse,
        Nat.min_self,Nat.reduceAdd] using congrArg List.length hcut
    exact Nat.add_right_cancel hh
  have hUB : U.length=B.length+1 := by
    simpa only [List.length_cons] using hEU.symm
  have hUne : U≠[] := by
    intro hn
    have hnil : (x::B)=[] := List.length_eq_zero.mp
      (by simpa only [hn,List.length_nil] using hEU)
    cases hnil
  have hUhead : U.headD 0=x+8 := by
    have hh := ffba_seven_even_padded_head (x::B) U 1 0
      (7+exitCarry (x::B).reverse 0) (8+exitCarry (x::B) 1) 16
      (by intro hn; cases hn) hUne hcut
    simpa only [List.headD_cons,hEr,Nat.add_zero,small_residual_head x hx] using hh.symm
  exact ⟨r,x,T,B,U,hRshape,rfl,rfl,hXword,hJword,hT,hB,hU,
    hTne,hBne,hUne,hrlo',hrhi',hx,hTf,hUr,hEr,hBT,hUB,hcut,hUhead⟩

/-- Reuse the accepted complete phase52 factor on the same F and V.
Here F=aligned U1 1, so the source low inlet differs from the second6 cut. -/
theorem phase52_eight_following_cut
    (U F V : List Nat) (hF : bounded F) (hV : bounded V)
    (hUne : U≠[]) (hFdef : F=aligned U 1 1)
    (hmap : phase52FifteenResidual (9::F)=(5::V)++[10]) :
    F≠[] ∧ V≠[] ∧ exitCarry F.reverse 1=0 ∧
      exitCarry V.reverse 1=1 ∧ F.length=U.length ∧ V.length=F.length ∧
      (List.zipWith (·+·) (digits F 1++[4+exitCarry F 1])
        (9::(digits F.reverse 1).reverse)=V++[10]) ∧
      F.headD 0=(U.headD 0+1)%10+(U.headD 0+exitCarry U.tail.reverse 1)%10 ∧
      V.headD 0=(F.headD 0+1)%10+9 := by
  have hFU : F.length=U.length := by
    simp only [hFdef,N152CarrySeparation.NeutralRunInverse.aligned,
      List.length_zipWith,List.length_reverse,digits_length,Nat.min_self]
  have hFne : F≠[] := by
    intro hn
    apply hUne
    apply List.length_eq_zero.mp
    simpa only [hn,List.length_nil] using hFU.symm
  have hraw := phase52_nine_five_following F V hF hV hmap
  have hcut : List.zipWith (·+·) (digits F 1++[4+exitCarry F 1])
      (9::(digits F.reverse 1).reverse)=V++[10] := by
    have hh : 5::List.zipWith (·+·) (digits F 1++[4+exitCarry F 1])
        (9::(digits F.reverse 1).reverse)=5::(V++[10]) := by
      simpa only [List.cons_append] using
        (ffba_seven_eight_leading_phase52_factor F hraw.2.1).symm.trans hmap
    exact (List.cons.inj hh).2
  have hFV : F.length=V.length := by
    have hh : F.length+1=V.length+1 := by
      simpa only [List.length_zipWith,List.length_append,List.length_cons,
        List.length_nil,digits_length,List.length_reverse,Nat.min_self,
        Nat.reduceAdd] using congrArg List.length hcut
    exact Nat.add_right_cancel hh
  have hVne : V≠[] := by
    intro hn
    apply hFne
    apply List.length_eq_zero.mp
    simpa only [hn,List.length_nil] using hFV
  have hFhead := ffba_seven_even_aligned_head U F 1 1 hUne hFdef
  have hVhead : V.headD 0=(F.headD 0+1)%10+9 :=
    (ffba_seven_even_padded_head F V 1 1 9
      (4+exitCarry F 1) 10 hFne hVne hcut).symm
  exact ⟨hFne,hVne,hraw.2.1,hraw.2.2,hFU,hFV.symm,hcut,hFhead,hVhead⟩

abbrev SevenEightLeadingTrace (Q : Nat → List Nat) : Prop :=
  ∃ (r x : Nat) (T B U F V : List Nat),
    Q 49=7::8::r::T ∧ Q 50=15::17::x::B ∧
    Q 51=7::14::U ∧ Q 52=15::9::F ∧ Q 53=9::5::V ∧
    B=aligned T 1 0 ∧ F=aligned U 1 1 ∧
    bounded T ∧ bounded B ∧ bounded U ∧ bounded F ∧ bounded V ∧
    T≠[] ∧ B≠[] ∧ U≠[] ∧ F≠[] ∧ V≠[] ∧
    10≤r ∧ r≤13 ∧ x≤7 ∧
    x=2*(r-10)+exitCarry T.reverse 0 ∧ U.headD 0=x+8 ∧
    exitCarry (r::T) 0=0 ∧ exitCarry (r::T).reverse 0=1 ∧
    exitCarry T 1=0 ∧ exitCarry U.reverse 1=1 ∧
    exitCarry (x::B).reverse 0=0 ∧ exitCarry F.reverse 1=0 ∧
    exitCarry V.reverse 1=1 ∧ exitCarry V 0=1 ∧
    B.length=T.length ∧ U.length=B.length+1 ∧
    F.length=U.length ∧ V.length=F.length ∧
    phase50SevenResidual (17::x::B) 15=(14::U)++[16] ∧
    phase52FifteenResidual (9::F)=(5::V)++[10] ∧
    eightPhase50Inner (x::B)=U++[16] ∧
    (List.zipWith (·+·) (digits F 1++[4+exitCarry F 1])
      (9::(digits F.reverse 1).reverse)=V++[10]) ∧
    F.headD 0=(U.headD 0+1)%10+(U.headD 0+exitCarry U.tail.reverse 1)%10 ∧
    V.headD 0=(F.headD 0+1)%10+9 ∧
    EightLeadingRows r (exitCarry T.reverse 0) x (U.headD 0)
      (exitCarry U.tail.reverse 1) (F.headD 0) (V.headD 0)
      (exitCarry F.tail.reverse 1)

abbrev SevenEightFollowingPortFacts (Q : Nat → List Nat) : Prop :=
  ((Q 49).tail.tail.headD 0=10 →
    exitCarry (Q 49).tail.tail.tail.reverse 0=1) ∧
  ((Q 49).tail.tail.headD 0=13 →
    exitCarry (Q 49).tail.tail.tail.reverse 0=0)

/-- The new row restrictions use only the original actual words.
Both complete generic parents, all earlier maps, and the exact following
head bound remain before the two new records. -/
theorem seven_eight_leading_sources
    (Q : Nat → List Nat) (hEarlier : SevenSevenEarlierTrace Q)
    (hSame : SevenSevenSameJTrace Q) (hSixty : ThreeSixtySourceTrace Q)
    (h8 : (Q 49).tail.headD 0=8) :
    ((SevenSevenEarlierTrace Q ∧ SevenSevenSameJTrace Q ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      ThreeSixtySourceTrace Q ∧ SevenEightLeadingTrace Q ∧
      SevenEightFollowingPortFacts Q := by
  have hKeep := seven_eight_following_head_bounds Q hEarlier hSame h8
  have hSixtyKeep := hSixty
  have hEven : SevenEvenOpeningTrace Q := hKeep.1.2.2.2.1
  obtain ⟨w,q,n,rk,y,e,h,P,A,K,D,R0,hQ45,hQ46,hQ47,hQ48,hQ49,
    hP,hA,hK,hD,hR0b,hPne,hAne,hKne,hDne,hR0ne,hqdef,hrdef,hedef,
    hqb,hrb,heb,hPf,hKf,hRf0,hAdef,hDdef,hMap46,hMap48,
    hAP,hKP,hDK,hRK,hEvenRows⟩ := hEven
  obtain ⟨z,R,X,J,Y,S,h49s,h50s,h51s,h52s,h53s,
    hR,hRne,hX,hJ,hJne,hY,hYne,hS,hSne,hz4,hJf,hJr,hSr,hzr,
    hXdef,hYdef,hfull50,hfull52,hmap50,hmap52,hrows52,hrows50,hS9⟩ := hSame
  have hz : z=8 := by
    simpa only [h49s,List.tail_cons,List.headD_cons] using h8
  have hR0 : R0=R :=
    (List.cons.inj (List.cons.inj (hQ49.symm.trans h49s)).2).2
  have hRf : exitCarry R 0=0 := by simpa only [hR0] using hRf0
  have hEightRows : SevenTailSourceRows 8 (exitCarry R.reverse 0)
      (X.headD 0) (J.headD 0) (exitCarry J.tail.reverse 1) := by
    simpa only [hz] using hrows50
  have hEight := ffba_seven_eight_following_row (exitCarry R.reverse 0)
    (X.headD 0) (J.headD 0) (exitCarry J.tail.reverse 1) hEightRows
  have hXword : X=aligned (8::R) 0 0 := by
    simpa only [hz] using hXdef
  have hBounds : 10≤R.headD 0 ∧ R.headD 0≤13 ∧ R.headD 0≠9 := by
    simpa only [SevenEightFollowingHeadFacts,h49s,List.tail_cons,List.headD_cons]
      using hKeep.2
  obtain ⟨r,x,T,B,U,hRshape,hx,hBdef,hXshape,hJshape,hT,hB,hU,
    hTne,hBne,hUne,hrlo,hrhi,hx7,hTf,hUr,hEr,hBT,hUB,hcut50,hUhead⟩ :=
      phase50_eight_leading_complete R X J hR hX hJ hRne hJne
        hBounds.1 hBounds.2.1 hRf hEight.1 hXword hmap50
        hEight.2.2.1 hEight.2.2.2
  obtain ⟨z60,s60,t60,q60,a60,d60,R60,X60,J60,Y60,S60,T60,V60,B60,
    h49c,h50c,h51c,h52c,h53c,hSTc,h54c,h55c,h56c,
    hRc,hXc,hJc,hYc,hSc,hTc,hTnec,hVc,hBc,hBnec,
    htc,hqc,hSrc,hTfc,hBfc,hVdefc,hac,hdc,h54mapc,hBlenc,
    h50mapc,h52mapc,hrow60,hrow52,hrow50⟩ := hSixty
  have hJ60 : J60=J := (List.cons.inj (h51c.symm.trans h51s)).2
  have hY60 : Y60=Y := (List.cons.inj (h52c.symm.trans h52s)).2
  have hS60 : S60=S := (List.cons.inj (h53c.symm.trans h53s)).2
  have h52rows : ThreeSixtyPhase52Rows 14 1 (Y.headD 0) s60
      (exitCarry Y.tail.reverse 1) := by
    simpa only [hJ60,hY60,hEight.2.2.1,hEight.2.2.2] using hrow52
  have hselected := fourteen_sixty_selected (Y.headD 0) s60
    (exitCarry Y.tail.reverse 1) h52rows
  have hS5 : S.headD 0=5 := by
    have hh : S.headD 0=s60 := by
      simpa only [hS60,List.headD_cons] using
        congrArg (fun W : List Nat => W.headD 0) hSTc
    exact hh.trans hselected.2.1
  let F := aligned U 1 1
  have hYword : Y=9::F := by
    have hh := hYdef
    rw [hJshape,aligned_cons] at hh
    simpa only [hUr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,F] using hh
  obtain ⟨s,V,hSshape⟩ := List.exists_cons_of_ne_nil hSne
  have hs5 : s=5 := by simpa only [hSshape,List.headD_cons] using hS5
  have hSword : S=5::V := by simpa only [hs5] using hSshape
  have hT60 : T60=V := by
    have hh : 5::V=5::T60 := by
      simpa only [hS60,hSword,hselected.2.1] using hSTc
    exact (List.cons.inj hh).2.symm
  have hVf : exitCarry V 0=1 := by simpa only [hT60] using hTfc
  have hF : bounded F := by
    intro a ha
    apply hY a
    rw [hYword]
    exact List.mem_cons_of_mem 9 ha
  have hV : bounded V := by
    intro a ha
    apply hS a
    rw [hSword]
    exact List.mem_cons_of_mem 5 ha
  have h52 : phase52FifteenResidual (9::F)=(5::V)++[10] := by
    simpa only [hYword,hSword] using hmap52
  have hPost := phase52_eight_following_cut U F V hF hV hUne rfl h52
  have hc : exitCarry T.reverse 0≤1 := exit_bound T.reverse 0 (by decide)
    (fun a ha => hT a (List.mem_reverse.mp ha))
  have hzU := ffba_seven_even_tail_bound U 1 hU (by decide)
  have hUquot : (U.headD 0+exitCarry U.tail.reverse 1)/10=1 :=
    (ffba_seven_even_reverse_head U 1 hUne).symm.trans hUr
  have hFquot : (F.headD 0+exitCarry F.tail.reverse 1)/10=0 :=
    (ffba_seven_even_reverse_head F 1 hPost.1).symm.trans hPost.2.2.1
  have hRows := eight_leading_scalar r (exitCarry T.reverse 0) x
    (U.headD 0) (exitCarry U.tail.reverse 1)
    (F.headD 0) (V.headD 0) (exitCarry F.tail.reverse 1)
    hrlo hrhi hc hzU hx hUhead hUquot
    hPost.2.2.2.2.2.2.2.1 hFquot hPost.2.2.2.2.2.2.2.2
  have hPorts := eight_leading_port_projection r (exitCarry T.reverse 0) x
    (U.headD 0) (exitCarry U.tail.reverse 1)
    (F.headD 0) (V.headD 0) (exitCarry F.tail.reverse 1) hRows
  have h50 : phase50SevenResidual (17::x::B) 15=(14::U)++[16] := by
    simpa only [hXshape,hJshape] using hmap50
  have hRfword : exitCarry (r::T) 0=0 := by simpa only [hRshape] using hRf
  have hRrword : exitCarry (r::T).reverse 0=1 := by
    simpa only [hRshape] using hEight.1
  have hNew : SevenEightLeadingTrace Q := by
    refine ⟨r,x,T,B,U,F,V,?_,?_,?_,?_,?_,hBdef,rfl,hT,hB,hU,hF,hV,
      hTne,hBne,hUne,hPost.1,hPost.2.1,hrlo,hrhi,hx7,hx,hUhead,
      hRfword,hRrword,hTf,hUr,hEr,hPost.2.2.1,hPost.2.2.2.1,hVf,
      hBT,hUB,hPost.2.2.2.2.1,hPost.2.2.2.2.2.1,h50,h52,hcut50,
      hPost.2.2.2.2.2.2.1,hPost.2.2.2.2.2.2.2.1,
      hPost.2.2.2.2.2.2.2.2,hRows⟩
    · simpa only [hz,hRshape] using h49s
    · simpa only [hXshape] using h50s
    · simpa only [hJshape] using h51s
    · simpa only [hYword] using h52s
    · simpa only [hSword] using h53s
  refine ⟨hKeep,hSixtyKeep,hNew,?_⟩
  simpa only [SevenEightFollowingPortFacts,h49s,hRshape,List.tail_cons,
    List.headD_cons] using hPorts

/-- Preserve the complete physical producer before the new same-word cut. -/
theorem returning_phase43_seven_eight_leading_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
     ((((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q := by
  have hKeep := returning_phase43_seven_eight_following_heads Q h hsix hp hk7 h8
  have hSixty : ThreeSixtySourceTrace Q := hKeep.1.1.2.2.2
  have hNew := seven_eight_leading_sources Q
    hKeep.1.1.1.1.1.2 hKeep.1.1.1.1.2 hSixty h8
  exact ⟨hKeep,hNew.2.2⟩

/-- Retain the original terminal2 witness and second9 hypothesis literally. -/
theorem returning_phase12_two_second9_seven_eight_leading_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
     ((((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q := by
  have hKeep := returning_phase12_two_second9_seven_eight_following_heads Q h P hrow12 h9 hk7 h8
  have hSixty : ThreeSixtySourceTrace Q := hKeep.1.1.2.2.2
  have hNew := seven_eight_leading_sources Q
    hKeep.1.1.1.1.1.2 hKeep.1.1.1.1.2 hSixty h8
  exact ⟨hKeep,hNew.2.2⟩

#print axioms phase50_seventeen_inner_factor
#print axioms phase50_eight_leading_complete
#print axioms phase52_eight_following_cut
#print axioms seven_eight_leading_sources
#print axioms returning_phase43_seven_eight_leading_sources
#print axioms returning_phase12_two_second9_seven_eight_leading_sources
end PhaseFortyThreeSevenEightLeadingSources
end UniformCapLeftTailDynamics
