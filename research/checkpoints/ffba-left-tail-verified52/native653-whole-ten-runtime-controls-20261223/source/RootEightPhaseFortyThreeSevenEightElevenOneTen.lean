import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneThirteen

/-! The actual t10 arm retains complete terminal16/10 residuals and both
physical parents. This is uncompiled source; no branch exclusion is claimed. -/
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

namespace PhaseFortyThreeSevenEightElevenOneTen

def TenRows (c b a q g v : Nat) : Prop :=
  (c=0 ∧ b=1 ∧ a=4 ∧ q=1 ∧ g=10 ∧ v=4) ∨
  (c=1 ∧ b=2 ∧ a=5 ∧ q=0 ∧ g=11 ∧ v=5) ∨
  (c=1 ∧ b=2 ∧ a=5 ∧ q=1 ∧ g=12 ∧ v=6)

def tenPhase50Tail (b : Nat) (D : List Nat) : List Nat :=
  List.zipWith (·+·) (digits D 0++[8+exitCarry D 0])
    ((b+exitCarry D.reverse 0)::(digits D.reverse 0).reverse)

def tenPhase52Tail (g : Nat) (F : List Nat) : List Nat :=
  List.zipWith (·+·) (digits F 1++[4+exitCarry F 1])
    ((g-10+exitCarry F.reverse 1)::(digits F.reverse 1).reverse)

private theorem small_head_arithmetic (b c : Nat) (hb : b≤2) (hc : c≤1) :
    b/10=0 ∧ b%10=b ∧ (b+c)/10=0 ∧ (b+c)%10=b+c := by
  constructor
  · omega
  constructor
  · omega
  constructor <;> omega

private theorem high_head_arithmetic (g c : Nat)
    (hg10 : 10≤g) (hg12 : g≤12) (hc : c≤1) :
    g/10=1 ∧ g%10+4=g-6 ∧
      (g+c)/10=1 ∧ (g+c)%10=g-10+c := by
  constructor
  · omega
  constructor
  · omega
  constructor <;> omega

private theorem small_forward_inlet (a : Nat) (ha : a≤8) :
    (a+1)/10=0 := by omega

/-- Only Nat values enter this case split; all physical ports are supplied
by the actual-word consumer below. -/
theorem ten_inner_scalar
    (c b a d q g k v : Nat) (hc : c≤1) (hq : q≤1) (hk : k≤1)
    (hb : b=(10+1)%10+(10+c)%10)
    (ha : (b≤6 ∧ d=0 ∧ a=b+3) ∨ (10≤b ∧ b≤15 ∧ d=1 ∧ a+6=b))
    (hg : g=(a+1)%10+(a+q)%10)
    (hv : v=g%10+3+(g+k)/10) (hv10 : v≤10) :
    d=0 ∧ 1≤b ∧ b≤2 ∧ a=b+3 ∧ a≤5 ∧
      10≤g ∧ g≤12 ∧ v=g-6 ∧ v≤6 ∧ TenRows c b a q g v := by
  have hblinear : b=1+c := by omega
  have had : d=0 ∧ a=b+3 := by
    rcases ha with hlo | hhi
    · exact ⟨hlo.2.1,hlo.2.2⟩
    · omega
  have hrows : TenRows c b a q g v := by
    unfold TenRows
    by_cases hc0 : c=0
    · have hq1 : q=1 := by omega
      exact Or.inl ⟨hc0,by omega,by omega,hq1,by omega,by omega⟩
    · have hc1 : c=1 := by omega
      apply Or.inr
      by_cases hq0 : q=0
      · exact Or.inl ⟨hc1,by omega,by omega,hq0,by omega,by omega⟩
      · exact Or.inr ⟨hc1,by omega,by omega,by omega,by omega,by omega⟩
  have hsummary : 1≤b ∧ b≤2 ∧ a≤5 ∧ 10≤g ∧ g≤12 ∧ v=g-6 ∧ v≤6 := by
    rcases hrows with h | h | h <;>
      rcases h with ⟨hc',hb',ha',hq',hg',hv'⟩ <;>
      simp only [hb',ha',hg',hv'] <;> decide
  exact ⟨had.1,hsummary.1,hsummary.2.1,had.2,
    hsummary.2.2.1,hsummary.2.2.2.1,hsummary.2.2.2.2.1,
    hsummary.2.2.2.2.2.1,hsummary.2.2.2.2.2.2,hrows⟩

/-- The low forward inlet remains0 after the actual b1/2 head.
The empty D border is part of the same complete equation. -/
theorem phase50_ten_complete_factor (b : Nat) (D : List Nat)
    (hb : b≤2) (hD : bounded D) :
    eightElevenOnePhase50Tail (b::D)=(b+3)::tenPhase50Tail b D := by
  have he : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hs := small_head_arithmetic b (exitCarry D.reverse 0) hb he
  have hr : exitCarry (b::D).reverse 0=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hs.2.2.1
  unfold eightElevenOnePhase50Tail tenPhase50Tail
  rw [hr,ffba_seven_six_zero_reverse_digits_cons b D 0]
  simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,
    Nat.add_zero,Nat.zero_add,hs.1,hs.2.1,hs.2.2.2]

/-- The actual g10/11/12 head passes forward1 into F.
The reflected inlet remains1, and the terminal10 equation is complete. -/
theorem phase52_ten_complete_factor (g : Nat) (F : List Nat)
    (hg10 : 10≤g) (hg12 : g≤12) (hF : bounded F) :
    eightElevenOnePhase52Tail (g::F)=(g-6)::tenPhase52Tail g F := by
  have he : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hs := high_head_arithmetic g (exitCarry F.reverse 1) hg10 hg12 he
  have hr : exitCarry (g::F).reverse 1=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hs.2.2.1
  unfold eightElevenOnePhase52Tail tenPhase52Tail
  rw [hr,ffba_seven_six_zero_reverse_digits_cons g F 1]
  simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,
    Nat.add_zero,Nat.reduceAdd,hs.1,hs.2.1,hs.2.2.2]

abbrev ElevenOneTenTrace (Q : Nat → List Nat) : Prop :=
  ∃ (c b a q g v : Nat) (E D C F H : List Nat),
    Q 49=7::8::11::10::E ∧ Q 50=15::17::3::b::D ∧
    Q 51=7::14::11::a::C ∧ Q 52=15::9::3::g::F ∧
    Q 53=9::5::13::v::H ∧
    D=aligned E 1 0 ∧ F=aligned C 0 1 ∧
    bounded E ∧ bounded D ∧ bounded C ∧ bounded F ∧ bounded H ∧
    E≠[] ∧ D≠[] ∧ C≠[] ∧ F≠[] ∧ H≠[] ∧
    c=exitCarry E.reverse 0 ∧ q=exitCarry C.reverse 1 ∧
    exitCarry E 1=0 ∧ exitCarry C 0=1 ∧ exitCarry H 0=1 ∧
    TenRows c b a q g v ∧
    D.length=E.length ∧ C.length=D.length ∧
    F.length=C.length ∧ H.length=F.length ∧
    eightElevenOnePhase50Tail (b::D)=(a::C)++[16] ∧
    tenPhase50Tail b D=C++[16] ∧
    eightElevenOnePhase52Tail (g::F)=(v::H)++[10] ∧
    tenPhase52Tail g F=H++[10]

/-- All three alternatives refer to the same supplied E/D/C/F/H.
The original full terminal maps and the same-J forward port are retained. -/
theorem eleven_one_ten_inner_sources
    (Q : Nat → List Nat) (hOne : SevenEightElevenOneFollowingTrace Q)
    (hSameJ : SevenSevenSameJTrace Q)
    (hv10 : (Q 53).tail.tail.tail.headD 0≤10)
    (ht10actual : (Q 49).tail.tail.tail.headD 0=10) :
    SevenEightElevenOneFollowingTrace Q ∧ SevenSevenSameJTrace Q ∧
      ElevenOneTenTrace Q := by
  have hOneKeep := hOne
  have hSameJKeep := hSameJ
  obtain ⟨t,b,T,E,B,D,A,G,V,hQ49,hQ50,hQ51,hQ52,hQ53,
    hTshape,hBshape,hBdef,hDdef,hGdef,hT,hE,hB,hD,hA,hG,hV,
    hTne,hEne,hBne,hDne,hAne,hGne,hVne,hTr,hTf,hEf,hAr,
    ht9,ht17,ht13,htdiv,hb,htbRows,hAlo,hAhi,hBRows,
    hGhead,hVhead,hVlo,hVhi,hV13,hVf,
    hAB,hGA,hVG,hDE,hCut50actual,hTail50,hCut52actual,hTail52⟩ := hOne
  have ht : t=10 := by
    simpa only [hQ49,hTshape,List.tail_cons,List.headD_cons] using ht10actual
  obtain ⟨a,C,hAshape⟩ := List.exists_cons_of_ne_nil hAne
  obtain ⟨g,F,hGshape⟩ := List.exists_cons_of_ne_nil hGne
  obtain ⟨v,H,hVshape⟩ := List.exists_cons_of_ne_nil hVne
  have hC : bounded C := by
    intro x hx
    apply hA x
    rw [hAshape]
    exact List.mem_cons_of_mem a hx
  have hF : bounded F := by
    intro x hx
    apply hG x
    rw [hGshape]
    exact List.mem_cons_of_mem g hx
  have hH : bounded H := by
    intro x hx
    apply hV x
    rw [hVshape]
    exact List.mem_cons_of_mem v hx
  have hc : exitCarry E.reverse 0≤1 := exit_bound E.reverse 0 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have hq : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  have hk : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hb10 : b=(10+1)%10+(10+exitCarry E.reverse 0)%10 := by
    simpa only [ht] using hb
  have haRows :
      (b≤6 ∧ exitCarry B.reverse 0=0 ∧ a=b+3) ∨
      (10≤b ∧ b≤15 ∧ exitCarry B.reverse 0=1 ∧ a+6=b) := by
    simpa only [hAshape,List.headD_cons] using hBRows
  have hgactual : g=(a+1)%10+(a+exitCarry C.reverse 1)%10 := by
    simpa only [hAshape,hGshape,List.headD_cons,List.tail_cons] using hGhead
  have hGr := ffba_seven_even_reverse_head G 1 hGne
  have hvactual : v=g%10+3+(g+exitCarry F.reverse 1)/10 := by
    simpa only [hGr,hVshape,hGshape,List.headD_cons,List.tail_cons,
      List.reverse_cons,exit_append,exitCarry] using hVhead
  have hvbound : v≤10 := by
    simpa only [hQ53,hVshape,List.tail_cons,List.headD_cons] using hv10
  obtain ⟨hBr,hb1,hb2,haeq,ha5,hg10,hg12,hveq,hv6,hrows⟩ :=
    ten_inner_scalar (exitCarry E.reverse 0) b a (exitCarry B.reverse 0)
      (exitCarry C.reverse 1) g (exitCarry F.reverse 1) v
      hc hq hk hb10 haRows hgactual hvactual hvbound
  have haDiv : (a+1)/10=0 :=
    small_forward_inlet a (Nat.le_trans ha5 (by decide))
  have hvDiv : (v+1)/10=0 :=
    small_forward_inlet v (Nat.le_trans hv6 (by decide))
  have hFdef : F=aligned C 0 1 := by
    have hgSource : G=aligned (a::C) 1 1 := by
      simpa only [hAshape] using hGdef
    have hh := hgSource.trans (aligned_cons a C 1 1)
    have hfull : G=g::aligned C 0 1 := by
      simpa only [←hgactual,haDiv] using hh
    exact (List.cons.inj (hGshape.symm.trans hfull)).2
  have hCD : C.length=D.length := by
    have hh : C.length+1=D.length+1 := by
      simpa only [hAshape,hBshape,List.length_cons] using hAB
    exact Nat.add_right_cancel hh
  have hFC : F.length=C.length := by
    have hh : F.length+1=C.length+1 := by
      simpa only [hGshape,hAshape,List.length_cons] using hGA
    exact Nat.add_right_cancel hh
  have hHF : H.length=F.length := by
    have hh : H.length+1=F.length+1 := by
      simpa only [hVshape,hGshape,List.length_cons] using hVG
    exact Nat.add_right_cancel hh
  have hCne : C≠[] := by
    intro hz
    have hd0 : D.length=0 := by simpa only [hz,List.length_nil] using hCD.symm
    exact hDne (List.length_eq_zero.mp hd0)
  have hFne : F≠[] := by
    intro hz
    have hc0 : C.length=0 := by simpa only [hz,List.length_nil] using hFC.symm
    exact hCne (List.length_eq_zero.mp hc0)
  have hHne : H≠[] := by
    intro hz
    have hf0 : F.length=0 := by simpa only [hz,List.length_nil] using hHF.symm
    exact hFne (List.length_eq_zero.mp hf0)
  have hHf : exitCarry H 0=1 := by
    simpa only [hVshape,exitCarry,hvDiv] using hVf
  have hCut50 : eightElevenOnePhase50Tail (b::D)=(a::C)++[16] := by
    simpa only [hBshape,hAshape] using hTail50
  have hTen50 : tenPhase50Tail b D=C++[16] := by
    have hh := hCut50
    rw [phase50_ten_complete_factor b D hb2 hD] at hh
    simpa only [List.cons_append,List.tail_cons] using congrArg List.tail hh
  have hCut52 : eightElevenOnePhase52Tail (g::F)=(v::H)++[10] := by
    simpa only [hGshape,hVshape] using hTail52
  have hTen52 : tenPhase52Tail g F=H++[10] := by
    have hh := hCut52
    rw [phase52_ten_complete_factor g F hg10 hg12 hF] at hh
    simpa only [List.cons_append,List.tail_cons] using congrArg List.tail hh
  obtain ⟨z,R0,X0,J0,Y0,S0,h49same,h50same,h51same,h52same,h53same,
    hR0,hR0ne,hX0,hJ0,hJ0ne,hY0,hY0ne,hS0,hS0ne,hz,hJf,_⟩ := hSameJ
  have hJshape : J0=14::11::a::C := by
    have hh : 7::J0=7::14::11::a::C := by
      simpa only [hAshape] using h51same.symm.trans hQ51
    exact (List.cons.inj hh).2
  have hCf : exitCarry C 0=1 := by
    simpa only [hJshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv,haDiv] using hJf
  refine ⟨hOneKeep,hSameJKeep,exitCarry E.reverse 0,b,a,exitCarry C.reverse 1,
    g,v,E,D,C,F,H,?_,?_,?_,?_,?_,hDdef,hFdef,hE,hD,hC,hF,hH,
    hEne,hDne,hCne,hFne,hHne,rfl,rfl,hEf,hCf,hHf,hrows,
    hDE,hCD,hFC,hHF,hCut50,hTen50,hCut52,hTen52⟩
  · simpa only [hTshape,ht] using hQ49
  · simpa only [hBshape] using hQ50
  · simpa only [hAshape] using hQ51
  · simpa only [hGshape] using hQ52
  · simpa only [hVshape] using hQ53

abbrev ElevenOneTenJoinedTrace (Q : Nat → List Nat) : Prop :=
  ElevenOneThirteenJoinedTrace Q ∧ SevenSevenSameJTrace Q ∧ ElevenOneTenTrace Q

theorem eleven_one_ten_sources
    (Q : Nat → List Nat) (hJoin : ElevenOneThirteenJoinedTrace Q)
    (hSameJ : SevenSevenSameJTrace Q)
    (ht10 : (Q 49).tail.tail.tail.headD 0=10) :
    ElevenOneTenJoinedTrace Q := by
  have hActual := eleven_one_ten_inner_sources Q hJoin.1.2.2.1 hSameJ
    hJoin.2.2.2.1 ht10
  exact ⟨hJoin,hActual.2⟩

theorem returning_phase43_seven_eight_eleven_one_ten
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (  ((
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
      (Q 49).tail.tail.tail.headD 0=10 → ElevenOneTenJoinedTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_thirteen Q h hsix hp hk7 h8
  have hSameJ : SevenSevenSameJTrace Q := hKeep.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  refine ⟨hKeep,?_⟩
  intro h11 hone ht10
  exact eleven_one_ten_sources Q (hKeep.2 h11 hone) hSameJ ht10

theorem returning_phase12_two_second9_seven_eight_eleven_one_ten
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (  ((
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
      (Q 49).tail.tail.tail.headD 0=10 → ElevenOneTenJoinedTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_thirteen Q h P hrow12 h9 hk7 h8
  have hSameJ : SevenSevenSameJTrace Q := hKeep.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  refine ⟨hKeep,?_⟩
  intro h11 hone ht10
  exact eleven_one_ten_sources Q (hKeep.2 h11 hone) hSameJ ht10


end PhaseFortyThreeSevenEightElevenOneTen
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTen.ten_inner_scalar
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTen.phase50_ten_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTen.phase52_ten_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTen.eleven_one_ten_inner_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTen.eleven_one_ten_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTen.returning_phase43_seven_eight_eleven_one_ten
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTen.returning_phase12_two_second9_seven_eight_eleven_one_ten
