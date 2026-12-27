import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneThirteen

/-! The actual t16 arm retains the whole SAME-Q53 producer. It fixes
the actual next heads and both complete residual suffixes with their true
carry inlets. The suffix parameter remains the actual reverse outlet;
neither branch realization nor a t16 contradiction is asserted. -/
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

namespace PhaseFortyThreeSevenEightElevenOneSixteen

def sixteenPhase50Suffix (D : List Nat) : List Nat :=
  List.zipWith (·+·) (digits D 1++[8+exitCarry D 1])
    ((3+exitCarry D.reverse 0)::(digits D.reverse 0).reverse)

def sixteenPhase52Suffix (q : Nat) (F : List Nat) : List Nat :=
  List.zipWith (·+·) (digits F 1++[4+exitCarry F 1])
    ((5+q+exitCarry F.reverse 1)::(digits F.reverse 1).reverse)

abbrev ElevenOneSixteenTrace (Q : Nat → List Nat) : Prop :=
  ∃ (E D C F H : List Nat) (q k r : Nat),
    Q 49=7::8::11::16::E ∧ Q 50=15::17::3::13::D ∧
    Q 51=7::14::11::7::C ∧ Q 52=15::9::3::(15+q)::F ∧
    Q 53=9::5::13::(9+q)::H ∧
    bounded E ∧ bounded D ∧ bounded C ∧ bounded F ∧ bounded H ∧
    E≠[] ∧ D≠[] ∧ C≠[] ∧ F≠[] ∧ H≠[] ∧
    D=aligned E 1 0 ∧ F=aligned C 0 1 ∧
    exitCarry E.reverse 0=0 ∧ exitCarry E 1=0 ∧
    q=exitCarry C.reverse 1 ∧ k=exitCarry F.reverse 1 ∧
    r=exitCarry H.reverse 1 ∧ q≤1 ∧ k≤1 ∧ r≤1 ∧
    exitCarry (13::D).reverse 0=1 ∧
    exitCarry ((15+q)::F).reverse 1=1 ∧ exitCarry H 1=1 ∧
    D.length=E.length ∧ C.length=D.length ∧
    F.length=C.length ∧ H.length=F.length ∧
    sixteenPhase50Suffix D=C++[16] ∧
    sixteenPhase52Suffix q F=H++[10] ∧
    ((q=0 ∧ exitCarry (9::H).reverse 1=r) ∨
      (q=1 ∧ exitCarry (10::H).reverse 1=1))

private theorem sixteen_actual_scalar
    (c b a q g k v f : Nat) (hc : c≤1) (hq : q≤1) (hk : k≤1)
    (hb : b=(16+1)%10+(16+c)%10)
    (ha7 : a≤7)
    (hrows : (b≤6 ∧ f=0 ∧ a=b+3) ∨
      (10≤b ∧ b≤15 ∧ f=1 ∧ a+6=b))
    (hg : g=(a+1)%10+(a+q)%10)
    (hv : v=g%10+3+(g+k)/10) :
    c=0 ∧ b=13 ∧ a=7 ∧ f=1 ∧ g=15+q ∧ v=9+q ∧
      (g+k)/10=1 := by
  have hbl : b=13+c := by omega
  have hhigh : f=1 ∧ a+6=b := by
    rcases hrows with hlow | hhigh
    · omega
    · exact ⟨hhigh.2.2.1,hhigh.2.2.2⟩
  have hc0 : c=0 := by omega
  have hb13 : b=13 := by omega
  have ha : a=7 := by omega
  have hgeq : g=15+q := by omega
  have hgq : (g+k)/10=1 := by omega
  have hgm : g%10=5+q := by omega
  exact ⟨hc0,hb13,ha,hhigh.1,hgeq,by omega,hgq⟩

private theorem thirteen_carry_arithmetic (d : Nat) (hd : d≤1) :
    (13+d)/10=1 ∧ (13+d)%10=3+d := by
  exact ⟨by omega,by omega⟩

private theorem fifteen_sixteen_carry_arithmetic (q k : Nat)
    (hq : q≤1) (hk : k≤1) :
    (15+q+k)/10=1 ∧ (15+q+k)%10=5+q+k ∧
    (15+q+1)/10=1 ∧ (15+q)%10=5+q ∧ (15+q)/10=1 ∧
    (9+q+1)/10=1 ∧ (7+q)%10=7+q := by
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

private theorem nine_ten_reverse_rows (q r : Nat) (hq : q≤1) (hr : r≤1) :
    (q=0 ∧ (9+q+r)/10=r) ∨ (q=1 ∧ (9+q+r)/10=1) := by
  by_cases hq0 : q=0
  · exact Or.inl ⟨hq0,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩

private theorem sixteen_head_addition_forms (q : Nat) :
    8+(7+q)=15+q ∧ (5+q)+4=9+q := by
  exact ⟨by omega,by omega⟩

/-- The entire phase50 suffix retains its genuine low1/high0 inlets. -/
theorem phase50_thirteen_complete_factor (D : List Nat) (hD : bounded D) :
    eightElevenOnePhase50Tail (13::D)=7::sixteenPhase50Suffix D := by
  have hd : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hbits := thirteen_carry_arithmetic (exitCarry D.reverse 0) hd
  have hr : exitCarry (13::D).reverse 0=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hbits.1
  unfold eightElevenOnePhase50Tail sixteenPhase50Suffix
  rw [hr,ffba_seven_six_zero_reverse_digits_cons 13 D 0]
  simp only [digits,exitCarry,hbits.2,List.cons_append,List.zipWith_cons_cons,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.add_assoc]

/-- Both remaining phase52 heads have the same genuine low1/high1 cut. -/
theorem phase52_fifteen_sixteen_complete_factor (q : Nat) (F : List Nat)
    (hq : q≤1) (hF : bounded F) :
    eightElevenOnePhase52Tail ((15+q)::F)=
      (9+q)::sixteenPhase52Suffix q F := by
  have hk : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hbits := fifteen_sixteen_carry_arithmetic q (exitCarry F.reverse 1) hq hk
  have hheads := sixteen_head_addition_forms q
  have hr : exitCarry ((15+q)::F).reverse 1=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hbits.1
  unfold eightElevenOnePhase52Tail sixteenPhase52Suffix
  rw [hr,ffba_seven_six_zero_reverse_digits_cons (15+q) F 1]
  simp only [digits,exitCarry,hbits.2.1,hbits.2.2.1,hbits.2.2.2.1,
    hbits.2.2.2.2.1,List.cons_append,List.zipWith_cons_cons,
    Nat.reduceAdd,Nat.add_zero,hheads.2]

/-- The same actual t16 word fixes both next heads and retains every
old producer before its complete terminal16/10 suffixes. -/
theorem eleven_one_sixteen_sources
    (Q : Nat → List Nat) (hJoin : ElevenOneThirteenJoinedTrace Q)
    (h16 : (Q 49).tail.tail.tail.headD 0=16) :
    ElevenOneThirteenJoinedTrace Q ∧ ElevenOneSixteenTrace Q := by
  have hOne : SevenEightElevenOneFollowingTrace Q := hJoin.1.2.2.1
  obtain ⟨t,b,T,E,B,D,A,G,V,hQ49,hQ50,hQ51,hQ52,hQ53,
    hTshape,hBshape,hBdef,hDdef,hGdef,hT,hE,hB,hD,hA,hG,hV,
    hTne,hEne,hBne,hDne,hAne,hGne,hVne,hTr,hTf,hEf,hAr,
    ht9,ht17,ht13,htdiv,hb,htbRows,hAlo,hAhi,hBRows,
    hGhead,hVhead,hVlo,hVhi,hV13,hVf,
    hAB,hGA,hVG,hDE,hCut50actual,hTail50,hCut52actual,hTail52⟩ := hOne
  have ht16 : t=16 := by
    simpa only [hQ49,hTshape,List.tail_cons,List.headD_cons] using h16
  have hb16 : b=(16+1)%10+(16+exitCarry E.reverse 0)%10 := by
    simpa only [ht16] using hb
  have hA7 : A.headD 0≤7 := by
    simpa only [hQ51,List.tail_cons] using hJoin.2.2.2.2.1
  have hc : exitCarry E.reverse 0≤1 := exit_bound E.reverse 0 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  let q := exitCarry A.tail.reverse 1
  let k := exitCarry G.tail.reverse 1
  have hq : q≤1 := ffba_seven_even_tail_bound A 1 hA (by decide)
  have hk : k≤1 := ffba_seven_even_tail_bound G 1 hG (by decide)
  have hGrev := ffba_seven_even_reverse_head G 1 hGne
  have hv : V.headD 0=G.headD 0%10+3+(G.headD 0+k)/10 := by
    simpa only [hGrev,k] using hVhead
  obtain ⟨hEr,hb13,hAseven,hBr,hGheadq,hVheadq,hGquot⟩ :=
    sixteen_actual_scalar (exitCarry E.reverse 0) b (A.headD 0) q
      (G.headD 0) k (V.headD 0) (exitCarry B.reverse 0)
      hc hq hk hb16 hA7 hBRows hGhead hv
  have hB13 : B=13::D := by simpa only [hb13] using hBshape
  obtain ⟨a,C,hAcons⟩ := List.exists_cons_of_ne_nil hAne
  have ha7 : a=7 := by simpa only [hAcons,List.headD_cons] using hAseven
  have hAshape : A=7::C := by simpa only [ha7] using hAcons
  have hC : bounded C := by
    intro x hx
    apply hA x
    rw [hAshape]
    exact List.mem_cons_of_mem 7 hx
  have hqdef : q=exitCarry C.reverse 1 := by simp only [q,hAshape,List.tail_cons]
  let F := aligned C 0 1
  have hbits := fifteen_sixteen_carry_arithmetic q k hq hk
  have hheads := sixteen_head_addition_forms q
  have hGshape : G=(15+q)::F := by
    have hh : G=aligned (7::C) 1 1 := by simpa only [hAshape] using hGdef
    have hs := hh.trans (aligned_cons 7 C 1 1)
    simpa only [←hqdef,hbits.2.2.2.2.2.2,F,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hheads.1] using hs
  have hF : bounded F := by
    intro x hx
    apply hG x
    rw [hGshape]
    exact List.mem_cons_of_mem (15+q) hx
  have hkdef : k=exitCarry F.reverse 1 := by simp only [k,hGshape,List.tail_cons]
  obtain ⟨v,H,hVcons⟩ := List.exists_cons_of_ne_nil hVne
  have hvq : v=9+q := by simpa only [hVcons,List.headD_cons] using hVheadq
  have hVshape : V=(9+q)::H := by simpa only [hvq] using hVcons
  have hH : bounded H := by
    intro x hx
    apply hV x
    rw [hVshape]
    exact List.mem_cons_of_mem (9+q) hx
  have hCD : C.length=D.length := by
    have hh : C.length+1=D.length+1 := by
      simpa only [hAshape,hB13,List.length_cons] using hAB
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
    intro hn
    have hz : D.length=0 := by simpa only [hn,List.length_nil] using hCD.symm
    exact hDne (List.length_eq_zero.mp hz)
  have hFne : F≠[] := by
    intro hn
    have hz : C.length=0 := by simpa only [hn,List.length_nil] using hFC.symm
    exact hCne (List.length_eq_zero.mp hz)
  have hHne : H≠[] := by
    intro hn
    have hz : F.length=0 := by simpa only [hn,List.length_nil] using hHF.symm
    exact hFne (List.length_eq_zero.mp hz)
  have h50 : sixteenPhase50Suffix D=C++[16] := by
    have hh : eightElevenOnePhase50Tail (13::D)=(7::C)++[16] := by
      simpa only [hB13,hAshape] using hTail50
    rw [phase50_thirteen_complete_factor D hD] at hh
    simpa only [List.cons_append,List.tail_cons] using congrArg List.tail hh
  have h52 : sixteenPhase52Suffix q F=H++[10] := by
    have hh : eightElevenOnePhase52Tail ((15+q)::F)=((9+q)::H)++[10] := by
      simpa only [hGshape,hVshape] using hTail52
    rw [phase52_fifteen_sixteen_complete_factor q F hq hF] at hh
    simpa only [List.cons_append,List.tail_cons] using congrArg List.tail hh
  have hHf : exitCarry H 1=1 := by
    simpa only [hVshape,exitCarry,hbits.2.2.2.2.2.1] using hVf
  let r := exitCarry H.reverse 1
  have hr : r≤1 := exit_bound H.reverse 1 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hrow : (q=0 ∧ exitCarry (9::H).reverse 1=r) ∨
      (q=1 ∧ exitCarry (10::H).reverse 1=1) := by
    have hs := nine_ten_reverse_rows q r hq hr
    rcases hs with ⟨hq0,hcarry⟩ | ⟨hq1,hcarry⟩
    · refine Or.inl ⟨hq0,?_⟩
      simpa only [hq0,Nat.add_zero,List.reverse_cons,exit_append,exitCarry,r] using hcarry
    · refine Or.inr ⟨hq1,?_⟩
      simpa only [hq1,Nat.reduceAdd,List.reverse_cons,exit_append,exitCarry,r] using hcarry
  refine ⟨hJoin,E,D,C,F,H,q,k,r,?_,?_,?_,?_,?_,hE,hD,hC,hF,hH,
    hEne,hDne,hCne,hFne,hHne,hDdef,rfl,hEr,hEf,hqdef,hkdef,rfl,hq,hk,hr,
    ?_,?_,hHf,hDE,hCD,hFC,hHF,h50,h52,hrow⟩
  · simpa only [hTshape,ht16] using hQ49
  · simpa only [hB13] using hQ50
  · simpa only [hAshape] using hQ51
  · simpa only [hGshape] using hQ52
  · simpa only [hVshape] using hQ53
  · simpa only [hB13] using hBr
  · have hg : exitCarry G.reverse 1=1 := hGrev.trans hGquot
    simpa only [hGshape] using hg


theorem returning_phase43_seven_eight_eleven_one_sixteen
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (((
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
      ElevenOneSixteenTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_thirteen Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16
  exact (eleven_one_sixteen_sources Q (hKeep.2 h11 hone) h16).2

theorem returning_phase12_two_second9_seven_eight_eleven_one_sixteen
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (((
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
      ElevenOneSixteenTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_thirteen Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16
  exact (eleven_one_sixteen_sources Q (hKeep.2 h11 hone) h16).2

end PhaseFortyThreeSevenEightElevenOneSixteen
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteen.phase50_thirteen_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteen.phase52_fifteen_sixteen_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteen.eleven_one_sixteen_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteen.returning_phase43_seven_eight_eleven_one_sixteen
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteen.returning_phase12_two_second9_seven_eight_eleven_one_sixteen
