import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneThirteen

/-! The t9 specialization preserves the actual low1 source alignment and
both complete terminal16/10 residuals. Every parent producer remains.
This is uncompiled source; no physical realization or exclusion is claimed. -/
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
open PhaseFortyThreeSevenEightElevenOneThirteen
open PhaseFortyThreeSevenSixZeroLateThirteen
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenEightElevenOneNine

def ninePhase50Tail (D : List Nat) : List Nat :=
  List.zipWith (·+·) (digits D 0++[8+exitCarry D 0])
    (exitCarry D.reverse 0::(digits D.reverse 0).reverse)

def ninePhase52Tail (F : List Nat) : List Nat :=
  List.zipWith (·+·) (digits F 0++[4+exitCarry F 0])
    ((7+exitCarry F.reverse 1)::(digits F.reverse 1).reverse)

private theorem small_carry (c : Nat) (hc : c≤1) :
    c/10=0 ∧ c%10=c ∧ (7+c)/10=0 ∧ (7+c)%10=7+c ∧
      (10+c)/10=1 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Only actual scalar ports enter this specialization of the t9 row. -/
private theorem nine_inner_scalar
    (c b a d q g k v : Nat) (hc : c≤1) (hq : q≤1) (hk : k≤1)
    (htr : (9+c)/10=1)
    (hb : b=(9+1)%10+(9+c)%10)
    (ha : (b≤6 ∧ d=0 ∧ a=b+3) ∨ (10≤b ∧ b≤15 ∧ d=1 ∧ a+6=b))
    (hg : g=(a+1)%10+(a+q)%10)
    (hv : v=g%10+3+(g+k)/10) (hv10 : v≤10) :
    c=1 ∧ b=0 ∧ a=3 ∧ d=0 ∧ q=0 ∧ g=7 ∧ v=10 := by
  have hc1 : c=1 := by omega
  have hb0 : b=0 := by omega
  have had : a=3 ∧ d=0 := by
    rcases ha with hlo | hhi
    · constructor <;> omega
    · omega
  have hq0 : q=0 := by omega
  exact ⟨hc1,hb0,had.1,had.2,hq0,by omega,by omega⟩

/-- The complete factor permits an empty D and retains its final border. -/
theorem phase50_zero_complete_factor (D : List Nat) (hD : bounded D) :
    eightElevenOnePhase50Tail (0::D)=3::ninePhase50Tail D := by
  have he : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hs := small_carry (exitCarry D.reverse 0) he
  have hr : exitCarry (0::D).reverse 0=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,Nat.zero_add] using hs.1
  unfold eightElevenOnePhase50Tail ninePhase50Tail
  rw [hr,ffba_seven_six_zero_reverse_digits_cons 0 D 0]
  simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.zero_add,Nat.add_zero,hs.2.1]

/-- The reflected phase52 inlet is still1 after its leading7 cell. -/
theorem phase52_seven_complete_factor (F : List Nat) (hF : bounded F) :
    eightElevenOnePhase52Tail (7::F)=10::ninePhase52Tail F := by
  have he : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hs := small_carry (exitCarry F.reverse 1) he
  have hr : exitCarry (7::F).reverse 1=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hs.2.2.1
  unfold eightElevenOnePhase52Tail ninePhase52Tail
  rw [hr,ffba_seven_six_zero_reverse_digits_cons 7 F 1]
  simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.zero_add,Nat.add_zero,hs.2.2.2.1]

abbrev ElevenOneNineTrace (Q : Nat → List Nat) : Prop :=
  ∃ (E D C F H : List Nat),
    Q 49=7::8::11::9::E ∧ Q 50=15::17::3::0::D ∧
    Q 51=7::14::11::3::C ∧ Q 52=15::9::3::7::F ∧
    Q 53=9::5::13::10::H ∧
    D=aligned E 1 0 ∧ F=aligned C 0 1 ∧
    bounded E ∧ bounded D ∧ bounded C ∧ bounded F ∧ bounded H ∧
    E≠[] ∧ D≠[] ∧ C≠[] ∧ F≠[] ∧ H≠[] ∧
    exitCarry E 1=0 ∧ exitCarry E.reverse 0=1 ∧
    exitCarry C 0=1 ∧ exitCarry C.reverse 1=0 ∧
    exitCarry H 1=1 ∧ exitCarry (10::H).reverse 1=1 ∧
    D.length=E.length ∧ C.length=D.length ∧
    F.length=C.length ∧ H.length=F.length ∧
    eightElevenOnePhase50Tail (0::D)=(3::C)++[16] ∧
    ninePhase50Tail D=C++[16] ∧
    eightElevenOnePhase52Tail (7::F)=(10::H)++[10] ∧
    ninePhase52Tail F=H++[10]

/-- The actual t9 row fixes both complete inner cuts on the same C/F/H.
The J-forward port is recovered from its literal Q51 identity. -/
theorem eleven_one_nine_inner_sources
    (Q : Nat → List Nat) (hOne : SevenEightElevenOneFollowingTrace Q)
    (hSameJ : SevenSevenSameJTrace Q)
    (hv10 : (Q 53).tail.tail.tail.headD 0≤10)
    (ht9actual : (Q 49).tail.tail.tail.headD 0=9) :
    SevenEightElevenOneFollowingTrace Q ∧ SevenSevenSameJTrace Q ∧
      ElevenOneNineTrace Q := by
  have hOneKeep := hOne
  have hSameJKeep := hSameJ
  obtain ⟨t,b,T,E,B,D,A,G,V,hQ49,hQ50,hQ51,hQ52,hQ53,
    hTshape,hBshape,hBdef,hDdef,hGdef,hT,hE,hB,hD,hA,hG,hV,
    hTne,hEne,hBne,hDne,hAne,hGne,hVne,hTr,hTf,hEf,hAr,
    ht9,ht17,ht13,htdiv,hb,htbRows,hAlo,hAhi,hBRows,
    hGhead,hVhead,hVlo,hVhi,hV13,hVf,
    hAB,hGA,hVG,hDE,hCut50actual,hTail50,hCut52actual,hTail52⟩ := hOne
  have ht : t=9 := by
    simpa only [hQ49,hTshape,List.tail_cons,List.headD_cons] using ht9actual
  have hc : exitCarry E.reverse 0≤1 := exit_bound E.reverse 0 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have hq := ffba_seven_even_tail_bound A 1 hA (by decide)
  have hk := ffba_seven_even_tail_bound G 1 hG (by decide)
  have htr : (9+exitCarry E.reverse 0)/10=1 := by
    simpa only [hTshape,ht,List.reverse_cons,exit_append,exitCarry] using hTr
  have hb9 : b=(9+1)%10+(9+exitCarry E.reverse 0)%10 := by
    simpa only [ht] using hb
  have hGr := ffba_seven_even_reverse_head G 1 hGne
  have hv : V.headD 0=G.headD 0%10+3+
      (G.headD 0+exitCarry G.tail.reverse 1)/10 := by
    simpa only [hGr] using hVhead
  have hV10 : V.headD 0≤10 := by
    simpa only [hQ53,List.tail_cons] using hv10
  obtain ⟨hEr,hb0,hAhead,hBr,hAtailr,hG7,hV10eq⟩ := nine_inner_scalar
    (exitCarry E.reverse 0) b (A.headD 0) (exitCarry B.reverse 0)
    (exitCarry A.tail.reverse 1) (G.headD 0) (exitCarry G.tail.reverse 1)
    (V.headD 0) hc hq hk htr hb9 hBRows hGhead hv hV10
  have hBzero : B=0::D := by simpa only [hb0] using hBshape
  obtain ⟨a,C,hAcons⟩ := List.exists_cons_of_ne_nil hAne
  have ha : a=3 := by simpa only [hAcons,List.headD_cons] using hAhead
  have hAshape : A=3::C := by simpa only [ha] using hAcons
  have hC : bounded C := by
    intro x hx
    apply hA x
    rw [hAshape]
    exact List.mem_cons_of_mem 3 hx
  have hCr : exitCarry C.reverse 1=0 := by
    simpa only [hAshape,List.tail_cons] using hAtailr
  have hCD : C.length=D.length := by
    have hh : C.length+1=D.length+1 := by
      simpa only [hAshape,hBzero,List.length_cons] using hAB
    exact Nat.add_right_cancel hh
  have hCne : C≠[] := by
    intro hz
    have hd0 : D.length=0 := by simpa only [hz,List.length_nil] using hCD.symm
    exact hDne (List.length_eq_zero.mp hd0)
  have hCut50 : eightElevenOnePhase50Tail (0::D)=(3::C)++[16] := by
    simpa only [hBzero,hAshape] using hTail50
  have hNine50 : ninePhase50Tail D=C++[16] := by
    have hh := hCut50
    rw [phase50_zero_complete_factor D hD] at hh
    simpa only [List.cons_append,List.tail_cons] using congrArg List.tail hh
  let F := aligned C 0 1
  have hGshape : G=7::F := by
    have hgactual : G=aligned (3::C) 1 1 := by
      simpa only [hAshape] using hGdef
    have hh := hgactual.trans (aligned_cons 3 C 1 1)
    simpa only [F,hCr,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
  have hF : bounded F := by
    intro x hx
    apply hG x
    rw [hGshape]
    exact List.mem_cons_of_mem 7 hx
  have hFC : F.length=C.length := by
    have hh : F.length+1=C.length+1 := by
      simpa only [hGshape,hAshape,List.length_cons] using hGA
    exact Nat.add_right_cancel hh
  have hFne : F≠[] := by
    intro hz
    have hc0 : C.length=0 := by simpa only [hz,List.length_nil] using hFC.symm
    exact hCne (List.length_eq_zero.mp hc0)
  obtain ⟨v,H,hVcons⟩ := List.exists_cons_of_ne_nil hVne
  have hvhead : v=10 := by simpa only [hVcons,List.headD_cons] using hV10eq
  have hVshape : V=10::H := by simpa only [hvhead] using hVcons
  have hH : bounded H := by
    intro x hx
    apply hV x
    rw [hVshape]
    exact List.mem_cons_of_mem 10 hx
  have hHF : H.length=F.length := by
    have hh : H.length+1=F.length+1 := by
      simpa only [hVshape,hGshape,List.length_cons] using hVG
    exact Nat.add_right_cancel hh
  have hHne : H≠[] := by
    intro hz
    have hf0 : F.length=0 := by simpa only [hz,List.length_nil] using hHF.symm
    exact hFne (List.length_eq_zero.mp hf0)
  have hHf : exitCarry H 1=1 := by
    simpa only [hVshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hVf
  have hHrBound : exitCarry H.reverse 1≤1 := exit_bound H.reverse 1 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hVreverse : exitCarry (10::H).reverse 1=1 := by
    have hh := (small_carry (exitCarry H.reverse 1) hHrBound).2.2.2.2
    simpa only [List.reverse_cons,exit_append,exitCarry] using hh
  have hCut52 : eightElevenOnePhase52Tail (7::F)=(10::H)++[10] := by
    simpa only [hGshape,hVshape] using hTail52
  have hNine52 : ninePhase52Tail F=H++[10] := by
    have hh := hCut52
    rw [phase52_seven_complete_factor F hF] at hh
    simpa only [List.cons_append,List.tail_cons] using congrArg List.tail hh
  obtain ⟨z,R0,X0,J0,Y0,S0,h49same,h50same,h51same,h52same,h53same,
    hR0,hR0ne,hX0,hJ0,hJ0ne,hY0,hY0ne,hS0,hS0ne,hz,hJf,_⟩ := hSameJ
  have hJshape : J0=14::11::3::C := by
    have hh : 7::J0=7::14::11::3::C := by
      simpa only [hAshape] using h51same.symm.trans hQ51
    exact (List.cons.inj hh).2
  have hCf : exitCarry C 0=1 := by
    simpa only [hJshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hJf
  refine ⟨hOneKeep,hSameJKeep,E,D,C,F,H,?_,?_,?_,?_,?_,
    hDdef,rfl,hE,hD,hC,hF,hH,hEne,hDne,hCne,hFne,hHne,
    hEf,hEr,hCf,hCr,hHf,hVreverse,hDE,hCD,hFC,hHF,
    hCut50,hNine50,hCut52,hNine52⟩
  · simpa only [hTshape,ht] using hQ49
  · simpa only [hBzero] using hQ50
  · simpa only [hAshape] using hQ51
  · simpa only [hGshape] using hQ52
  · simpa only [hVshape] using hQ53

abbrev ElevenOneNineJoinedTrace (Q : Nat → List Nat) : Prop :=
  ElevenOneThirteenJoinedTrace Q ∧ SevenSevenSameJTrace Q ∧ ElevenOneNineTrace Q

theorem eleven_one_nine_sources
    (Q : Nat → List Nat) (hJoin : ElevenOneThirteenJoinedTrace Q)
    (hSameJ : SevenSevenSameJTrace Q)
    (ht9 : (Q 49).tail.tail.tail.headD 0=9) :
    ElevenOneNineJoinedTrace Q := by
  have hActual := eleven_one_nine_inner_sources Q hJoin.1.2.2.1 hSameJ
    hJoin.2.2.2.1 ht9
  exact ⟨hJoin,hActual.2⟩

theorem returning_phase43_seven_eight_eleven_one_nine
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
      (Q 49).tail.tail.tail.headD 0=9 → ElevenOneNineJoinedTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_thirteen Q h hsix hp hk7 h8
  have hSameJ : SevenSevenSameJTrace Q := hKeep.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9
  exact eleven_one_nine_sources Q (hKeep.2 h11 hone) hSameJ ht9

theorem returning_phase12_two_second9_seven_eight_eleven_one_nine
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
      (Q 49).tail.tail.tail.headD 0=9 → ElevenOneNineJoinedTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_thirteen Q h P hrow12 h9 hk7 h8
  have hSameJ : SevenSevenSameJTrace Q := hKeep.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9
  exact eleven_one_nine_sources Q (hKeep.2 h11 hone) hSameJ ht9

end PhaseFortyThreeSevenEightElevenOneNine
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNine.phase50_zero_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNine.phase52_seven_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNine.eleven_one_nine_inner_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNine.eleven_one_nine_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNine.returning_phase43_seven_eight_eleven_one_nine
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNine.returning_phase12_two_second9_seven_eight_eleven_one_nine
