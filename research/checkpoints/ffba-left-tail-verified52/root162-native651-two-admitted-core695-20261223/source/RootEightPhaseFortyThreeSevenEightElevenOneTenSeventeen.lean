import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneTenPreimages
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineSeventeen
import Lean.PrivateName

/-! The actual t10/fourth17 arm retains a correlated phase44/46/48
preimage. The phase45 following word begins14, the phase47 following
word begins5, and all residuals use the same supplied suffixes.
These are necessary restrictions; this source claims no exclusion. -/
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

open PhaseFortyThreeSevenEightElevenOneTen
open PhaseFortyThreeSevenEightElevenOneSixteenPreimages


open PhaseFortyThreeSevenEightElevenOneTenPreimages
open PhaseFortyThreeSevenEightElevenOneNineSeventeen
open PhaseFortyThreeTwoSameJ PhaseFortyNineSevenNineExclusion

macro "ffba_ten_seventeen_five_source_scalar" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineSeventeen
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineSeventeen.five_residual_source_scalar))

macro "ffba_ten_seventeen_source_upper" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneTenPreimages
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenPreimages.ten_phase48_seventeen_source_upper))

namespace PhaseFortyThreeSevenEightElevenOneTenSeventeen

private theorem aligned_one_one_nine_scalar
    (v q : Nat) (hv : v≤18) (hq : q≤1)
    (hquot : (v+q)/10=1)
    (hhead : (v+1)%10+(v+q)%10=9) : v=14 ∧ q=0 := by
  omega

/-- The old complete phase46 supplier fixes the actual following port.
The old source scalar also identifies the original source9::C. -/
theorem phase52_five_source_words
    (B L : List Nat) (hB : bounded B) (hL : bounded L)
    (hmap : L=phase52FifteenResidual B) (hFive : L.headD 0=5) :
    ∃ C J : List Nat,
      B=9::C ∧ L=5::J ∧ bounded C ∧ bounded J ∧
      exitCarry C.reverse 1=0 ∧ exitCarry J.reverse 1=1 ∧
      J=List.zipWith (·+·) (digits C 1++[4+exitCarry C 1])
        (9::(digits C.reverse 1).reverse) := by
  have hUpper : L.headD 0≤5 := by
    simpa only [hFive] using (by decide : (5:Nat)≤5)
  have hPort := phase46_fifteen_tail_five_port B L hB hL hmap hUpper
  cases B with
  | nil =>
    have hEleven : L.headD 0=11 := by
      simpa only [phase52FifteenResidual,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.headD_cons,Nat.reduceAdd] using congrArg (fun X : List Nat => X.headD 0) hmap
    exact False.elim ((by decide : (11:Nat)≠5) (hEleven.symm.trans hFive))
  | cons b C =>
    have hb : b≤18 := hB b List.mem_cons_self
    have hC : bounded C := by
      intro x hx
      exact hB x (List.mem_cons_of_mem b hx)
    have hc : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
      (fun x hx => hC x (List.mem_reverse.mp hx))
    have hhead : L.headD 0=(b+1)%10+5+(b+exitCarry C.reverse 1)/10 := by
      have hh := congrArg (fun X : List Nat => X.headD 0) hmap
      simpa only [phase52FifteenResidual,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
        exit_append,exitCarry,Nat.add_assoc] using hh
    have hsmall : (b+1)%10+5+(b+exitCarry C.reverse 1)/10≤5 := by
      simpa only [← hhead] using hUpper
    obtain ⟨hb9,hC0⟩ := ffba_ten_seventeen_five_source_scalar
      b (exitCarry C.reverse 1) hb hc hsmall
    let J := List.zipWith (·+·) (digits C 1++[4+exitCarry C 1])
      (9::(digits C.reverse 1).reverse)
    have hLshape : L=5::J := by
      have hh : L=phase52FifteenResidual (9::C) := by
        simpa only [hb9] using hmap
      exact hh.trans (ffba_seven_eight_leading_phase52_factor C hC0)
    have hJ : bounded J := by
      intro x hx
      apply hL x
      rw [hLshape]
      exact List.mem_cons_of_mem 5 hx
    have hJ1 : exitCarry J.reverse 1=1 := by
      simpa only [hLshape,List.tail_cons] using hPort.2.2
    exact ⟨C,J,by simpa only [hb9],hLshape,hC,hJ,hC0,hJ1,rfl⟩

/-- The true low1/high1 alignment and the actual source reverse-one
outlet identify14::E. Empty source words cannot map to9::C. -/
theorem aligned_one_one_nine_preimage
    (V C : List Nat) (hV : bounded V)
    (hVr : exitCarry V.reverse 1=1)
    (hword : 9::C=aligned V 1 1) :
    ∃ E : List Nat, V=14::E ∧ bounded E ∧
      exitCarry E.reverse 1=0 ∧ C=aligned E 1 1 := by
  cases V with
  | nil =>
    have hh : 9::C=[] := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left] using hword
    cases hh
  | cons v E =>
    have hv : v≤18 := hV v List.mem_cons_self
    have hE : bounded E := by
      intro x hx
      exact hV x (List.mem_cons_of_mem v hx)
    have hq : exitCarry E.reverse 1≤1 := exit_bound E.reverse 1 (by decide)
      (fun x hx => hE x (List.mem_reverse.mp hx))
    have hquot : (v+exitCarry E.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hVr
    have hhead : (v+1)%10+(v+exitCarry E.reverse 1)%10=9 := by
      have hh := congrArg (fun X : List Nat => X.headD 0) hword
      simpa only [aligned_cons,List.headD_cons] using hh.symm
    obtain ⟨hv14,hE0⟩ := aligned_one_one_nine_scalar v
      (exitCarry E.reverse 1) hv hq hquot hhead
    have hCword : C=aligned E 1 1 := by
      have hh : 9::C=9::aligned E 1 1 := by
        simpa only [aligned_cons,hv14,hE0,Nat.reduceAdd,Nat.reduceDiv,
          Nat.reduceMod] using hword
      exact (List.cons.inj hh).2
    exact ⟨E,by simpa only [hv14],hE,hE0,hCword⟩

def tenSeventeenPhase48Tail (F : List Nat) : List Nat :=
  List.zipWith (·+·) (digits F 1++[2+exitCarry F 1])
    ((1+exitCarry F.reverse 0)::(digits F.reverse 0).reverse)

/-- The complete17/11 cut retains the actual low1/high0 suffix and
the variable terminal2+exitCarry F1. -/
theorem phase48_seventeen_eleven_complete_factor
    (F : List Nat) (hF : bounded F) :
    eightElevenPhase48Tail 17 (11::F)=10::tenSeventeenPhase48Tail F := by
  have hq : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hquot : (11+exitCarry F.reverse 0)/10=1 := by omega
  have hmod : (11+exitCarry F.reverse 0)%10=1+exitCarry F.reverse 0 := by omega
  have hr : exitCarry (11::F).reverse 0=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hquot
  unfold eightElevenPhase48Tail tenSeventeenPhase48Tail
  rw [hr,ffba_seven_six_zero_reverse_digits_cons 11 F 0,hmod]
  simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

private theorem phase44_seventeen_source_scalar
    (b q : Nat) (hq : q≤1) (hquot : (b+q)/10=0)
    (hhead : (b+1)%10+9=17) : b=7 := by
  omega

private theorem phase44_fourteen_source_scalar
    (b q r : Nat) (hb : b≤18) (hq : q≤1) (hr : r≤1)
    (hquot : (b+q)/10=r) (hhead : b%10+(7+r)=14) :
    (b=7 ∧ r=0) ∨ (b=16 ∧ r=1) := by
  by_cases hzero : r=0
  · left
    exact ⟨by omega,hzero⟩
  · right
    have hone : r=1 := by omega
    exact ⟨by omega,hone⟩

def tenSeventeenPhase44Tail (B : List Nat) : List Nat :=
  List.zipWith (·+·) (digits B 0++[8+exitCarry B 0])
    ((7+exitCarry B.reverse 0)::(digits B.reverse 0).reverse)

/-- This factor uses the existing full nine-zero residual; its
following source7 passes the actual low0 inlet to B. -/
theorem phase44_seven_complete_factor (B : List Nat) (hB : bounded B) :
    nineZeroFiftyTail (7::B)=17::tenSeventeenPhase44Tail B := by
  have hq : exitCarry B.reverse 0≤1 := exit_bound B.reverse 0 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hmod : (7+exitCarry B.reverse 0)%10=7+exitCarry B.reverse 0 := by omega
  unfold nineZeroFiftyTail tenSeventeenPhase44Tail
  rw [ffba_seven_six_zero_reverse_digits_cons 7 B 0,hmod]
  simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

/-- The SAME actual phase44 source is9::7::B. Its complete suffix
residual is retained, including terminal16 and both possible outlets. -/
theorem phase44_nine_seventeen_fourteen_sources
    (M V : List Nat) (hM : bounded M)
    (hM9 : M.headD 0=9) (hMr : exitCarry M.reverse 0=0)
    (hV14 : V.headD 0=14)
    (hmap : sevenFollowingResidual M 1=(5::17::V)++[16]) :
    ∃ B : List Nat,
      M=9::7::B ∧ bounded B ∧ B≠[] ∧
      tenSeventeenPhase44Tail B=V++[16] ∧
      ((B.headD 0=7 ∧ exitCarry B.reverse 0=0) ∨
       (B.headD 0=16 ∧ exitCarry B.reverse 0=1)) := by
  have hMne : M≠[] := by
    intro hn
    have hh : (0:Nat)=9 := by simpa only [hn,List.headD_nil] using hM9
    exact (by decide : (0:Nat)≠9) hh
  have hVne : V≠[] := by
    intro hn
    have hh : (0:Nat)=14 := by simpa only [hn,List.headD_nil] using hV14
    exact (by decide : (0:Nat)≠14) hh
  obtain ⟨m,A,hMcons⟩ := List.exists_cons_of_ne_nil hMne
  have hm : m=9 := by simpa only [hMcons,List.headD_cons] using hM9
  have hMshape : M=9::A := by simpa only [hm] using hMcons
  have hA : bounded A := by
    intro x hx
    apply hM x
    rw [hMshape]
    exact List.mem_cons_of_mem 9 hx
  have hquotA : (9+exitCarry A.reverse 0)/10=0 := by
    simpa only [hMshape,List.reverse_cons,exit_append,exitCarry] using hMr
  have hAr : exitCarry A.reverse 0=0 :=
    (ffba_six_zero_reverse_nine_lower 9 (exitCarry A.reverse 0) 0
      hquotA (by decide)).2
  have hfactor := ffba_six_phase50_nine_zero_factor A hAr
  have hmap9 : sevenFollowingResidual (9::A) 1=(5::17::V)++[16] := by
    simpa only [hMshape] using hmap
  have hcut : nineZeroFiftyTail A=(17::V)++[16] := by
    calc
      nineZeroFiftyTail A=(twoFiftyResidual (9::A)).tail := by
        simpa only [List.tail_cons] using (congrArg List.tail hfactor).symm
      _=(sevenFollowingResidual (9::A) 1).tail := rfl
      _=(17::V)++[16] := by
        simpa only [List.cons_append,List.tail_cons] using congrArg List.tail hmap9
  have hAne : A≠[] := by
    intro hn
    have hh : (18:Nat)=17 := by
      simpa only [hn,nineZeroFiftyTail,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons,Nat.reduceAdd] using
          congrArg (fun X : List Nat => X.headD 0) hcut
    exact (by decide : (18:Nat)≠17) hh
  obtain ⟨a,B,hAcons⟩ := List.exists_cons_of_ne_nil hAne
  have hB : bounded B := by
    intro x hx
    apply hA x
    rw [hAcons]
    exact List.mem_cons_of_mem a hx
  have hBbound : exitCarry B.reverse 0≤1 := exit_bound B.reverse 0 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hquot : (a+exitCarry B.reverse 0)/10=0 := by
    simpa only [hAcons,List.reverse_cons,exit_append,exitCarry] using hAr
  have hhead : (a+1)%10+9=17 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hcut
    simpa only [hAcons,nineZeroFiftyTail,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons] using hh
  have ha7 := phase44_seventeen_source_scalar a (exitCarry B.reverse 0)
    hBbound hquot hhead
  have hAshape : A=7::B := by simpa only [ha7] using hAcons
  have hcutB : tenSeventeenPhase44Tail B=V++[16] := by
    have hh : nineZeroFiftyTail (7::B)=(17::V)++[16] := by
      simpa only [hAshape] using hcut
    rw [phase44_seven_complete_factor B hB,List.cons_append] at hh
    exact (List.cons.inj hh).2
  have hlen : B.length=V.length := by
    have hh : B.length+1=V.length+1 := by
      simpa [tenSeventeenPhase44Tail,digits_length] using congrArg List.length hcutB
    exact Nat.add_right_cancel hh
  have hBne : B≠[] := by
    intro hn
    apply hVne
    apply List.length_eq_zero_iff.mp
    simpa only [hn,List.length_nil] using hlen.symm
  obtain ⟨b,T,hBcons⟩ := List.exists_cons_of_ne_nil hBne
  obtain ⟨v,E,hVcons⟩ := List.exists_cons_of_ne_nil hVne
  have hv : v=14 := by simpa only [hVcons,List.headD_cons] using hV14
  have hb : b≤18 := hB b (by rw [hBcons]; exact List.mem_cons_self)
  have hT : bounded T := by
    intro x hx
    apply hB x
    rw [hBcons]
    exact List.mem_cons_of_mem b hx
  have hq : exitCarry T.reverse 0≤1 := exit_bound T.reverse 0 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  have hr : (b+exitCarry T.reverse 0)/10=exitCarry B.reverse 0 := by
    simp only [hBcons,List.reverse_cons,exit_append,exitCarry]
  have hFourteen : b%10+(7+exitCarry B.reverse 0)=14 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hcutB
    simpa only [hBcons,hVcons,hv,tenSeventeenPhase44Tail,digits,
      List.cons_append,List.zipWith_cons_cons,List.headD_cons,
      Nat.add_zero] using hh
  have hRows := phase44_fourteen_source_scalar b (exitCarry T.reverse 0)
    (exitCarry B.reverse 0) hb hq hBbound hr hFourteen
  refine ⟨B,?_,hB,hBne,hcutB,?_⟩
  · simpa only [hAshape] using hMshape
  · simpa only [hBcons,List.headD_cons] using hRows

abbrev TenSeventeenForwardTrace (Q : Nat → List Nat) : Prop :=
  ∃ (E C J F S : List Nat),
    Q 45=8::9::5::17::14::E ∧
    Q 46=(18::11::15::9::C)++[14] ∧
    Q 47=16::11::8::5::J ∧ Q 48=14::3::17::11::F ∧
    Q 49=7::8::11::10::S ∧
    bounded E ∧ bounded C ∧ bounded J ∧ bounded F ∧ bounded S ∧
    E≠[] ∧ C≠[] ∧ J≠[] ∧ F≠[] ∧ S≠[] ∧
    C=aligned E 1 1 ∧ F=aligned J 0 1 ∧
    exitCarry E 1=1 ∧ exitCarry E.reverse 1=0 ∧
    exitCarry C.reverse 1=0 ∧ exitCarry J 0=1 ∧
    exitCarry J.reverse 1=1 ∧ exitCarry S 1=0 ∧
    J=List.zipWith (·+·) (digits C 1++[4+exitCarry C 1])
      (9::(digits C.reverse 1).reverse) ∧
    tenSeventeenPhase48Tail F=S++[4] ∧
    phase52FifteenResidual (9::C)=5::J ∧
    eightElevenPhase48Tail 17 (11::F)=(10::S)++[4] ∧
    11::8::5::J=sevenPhase46Residual (11::15::9::C) 1 0 ∧
    C.length=E.length ∧ F.length=J.length ∧
    J.length=C.length+1 ∧ S.length=F.length

/-- Every newly exposed word is obtained from the actual Q45--Q49
equalities. In particular the low1/high1 source and low0/high1 target
are distinct alignments, and the terminal4 map is never discarded. -/
theorem eleven_one_ten_seventeen_forward_sources
    (Q : Nat → List Nat) (hPre : ElevenOneTenPhase46JoinedTrace Q)
    (h17 : (Q 45).tail.tail.tail.headD 0=17) :
    ElevenOneTenPhase46JoinedTrace Q ∧ TenSeventeenForwardTrace Q := by
  refine ⟨hPre,?_⟩
  have hEarlier : ElevenOneEarlierSources Q := hPre.2.1.1
  have hEven : SevenEvenOpeningTrace Q := hEarlier.2.1
  have hEight : SevenEightOpeningFacts Q := hEarlier.2.2.1
  have hPhase48 : SevenEightElevenPhase48Trace Q := hEarlier.2.2.2
  have hSelected :
      exitCarry (Q 45).tail.tail.tail.tail.reverse 1=1 ∧
      (Q 46).tail.tail.headD 0=15 ∧
      (Q 47).tail.tail.headD 0=8 ∧
      exitCarry (Q 47).tail.tail.tail.reverse 1=0 ∧
      (Q 48).tail.tail.headD 0=17 := by
    have hh := hPre.2.2.1
    rcases hh with h10 | hSeventeen
    · exact False.elim ((by decide : (17:Nat)≠10) (h17.symm.trans h10.1))
    · exact hSeventeen.2
  obtain ⟨c10,b10,a10,q10,g10,v10,S,D10,C10,F10,H10,
    h49ten,h50ten,h51ten,h52ten,h53ten,hD10word,hF10word,
    hS,hD10,hC10,hF10,hH10,hSne,hD10ne,hC10ne,hF10ne,hH10ne,
    hc10def,hq10def,hSf,hC10f,hH10f,hRows10,hD10len,hC10len,hF10len,hH10len,
    h50cut,h50full,h52cut,h52full⟩ := hPre.1.2.2
  obtain ⟨w,q,n,r,y,e,h,O,A,K,D,R,
    h45,h46,h47,h48,h49,hO,hA,hK,hD,hR,hOne,hAne,hKne,hDne,hRne,
    hqdef,hrdef,hedef,hqb,hrb,heb,hOf,hKf,hRf,hAword,hDword,
    hMap46,hMap48,hAO,hKO,hDK,hRK,hrows⟩ := hEven
  obtain ⟨hw5,hLset,hM9,hMr0,hPr1,hn46,hn47,hKr0,hy3,hYr0,hRr⟩ := hEight
  have hw : w=5 := by simpa only [h45,List.tail_cons,List.headD_cons] using hw5
  have hn : n=11 := by simpa only [h47,List.tail_cons,List.headD_cons] using hn47
  have hy : y=3 := by simpa only [h48,List.tail_cons,List.headD_cons] using hy3
  have hO17 : O.headD 0=17 := by simpa only [h45,List.tail_cons] using h17
  obtain ⟨o,V,hOcons⟩ := List.exists_cons_of_ne_nil hOne
  have ho : o=17 := by simpa only [hOcons,List.headD_cons] using hO17
  have hOshape : O=17::V := by simpa only [ho] using hOcons
  have hV : bounded V := by
    intro x hx
    apply hO x
    rw [hOshape]
    exact List.mem_cons_of_mem 17 hx
  have hVr : exitCarry V.reverse 1=1 := by
    simpa only [h45,hOshape,List.tail_cons] using hSelected.1
  have hVf : exitCarry V 1=1 := by
    simpa only [hOshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hOf
  let B := aligned V 1 1
  have hAshape : A=15::B := by
    simpa only [hOshape,aligned_cons,hVr,B,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using hAword
  have hB : bounded B := by
    intro x hx
    apply hA x
    rw [hAshape]
    exact List.mem_cons_of_mem 15 hx
  have hK8 : K.headD 0=8 := by
    simpa only [h47,List.tail_cons] using hSelected.2.2.1
  obtain ⟨k,L,hKcons⟩ := List.exists_cons_of_ne_nil hKne
  have hk : k=8 := by simpa only [hKcons,List.headD_cons] using hK8
  have hKshape : K=8::L := by simpa only [hk] using hKcons
  have hL : bounded L := by
    intro x hx
    apply hK x
    rw [hKshape]
    exact List.mem_cons_of_mem 8 hx
  have hLr : exitCarry L.reverse 1=0 := by
    simpa only [h47,hKshape,List.tail_cons] using hSelected.2.2.2.1
  obtain ⟨d,U,h48new,hU,hUne,hULen,hd,hCut48⟩ := hPhase48
  have hd17 : d=17 := by
    simpa only [h48new,List.tail_cons,List.headD_cons] using hSelected.2.2.2.2
  have hDshape : D=17::U := by
    have hh : 14::3::D=14::3::17::U := by
      simpa only [hy,hd17] using h48.symm.trans h48new
    exact (List.cons.inj (List.cons.inj hh).2).2
  have hUword : U=aligned L 0 1 := by
    have hh : D=17::aligned L 0 1 := by
      simpa only [hKshape,aligned_cons,hLr,Nat.reduceAdd,
        Nat.reduceDiv,Nat.reduceMod] using hDword
    exact (List.cons.inj (hDshape.symm.trans hh)).2
  have hLne : L≠[] := by
    intro hl
    apply hUne
    simpa only [hl,N152CarrySeparation.NeutralRunInverse.aligned,digits,
      List.reverse_nil,List.zipWith_nil_left] using hUword
  have h48actual : eightElevenPhase48Tail 17 U=(10::S)++[4] := by
    simpa only [hd17,h49ten,List.tail_cons] using hCut48
  have h46actual : 11::K=sevenPhase46Residual (11::A) 1 0 := by
    simpa only [hn] using hMap46
  have hKmap : K=elevenPhase46Tail A := by
    have hh := h46actual.trans (phase46_eleven_complete_factor A hA)
    exact (List.cons.inj hh).2
  have hLmap : L=phase52FifteenResidual B := by
    have hh : 8::L=elevenPhase46Tail (15::B) := by
      simpa only [hKshape,hAshape] using hKmap
    rw [phase46_fifteen_complete_factor B hB] at hh
    exact (List.cons.inj hh).2
  have hRaw48 := phase48_ten_aligned_source_rows L U S 17 hL hU
    hLne hUne hUword (Or.inr ⟨rfl,hLr⟩) h48actual
  have hSmallRows : TenPhase48SourceRows 17 0 (L.headD 0)
      (exitCarry L.tail.reverse 1) (U.headD 0) := by
    simpa only [hLr] using hRaw48.2.2
  have hUpper := ffba_ten_seventeen_source_upper (L.headD 0)
    (exitCarry L.tail.reverse 1) (U.headD 0) hSmallRows
  have hFive := phase46_fifteen_tail_five_port B L hB hL hLmap hUpper
  obtain ⟨C,J,hBshape,hLshape,hC,hJ,hCr,hJr,hJmap⟩ :=
    phase52_five_source_words B L hB hL hLmap hFive.2.1
  have hBactual : 9::C=aligned V 1 1 := hBshape.symm
  obtain ⟨E,hVshape,hE,hEr,hCword⟩ :=
    aligned_one_one_nine_preimage V C hV hVr hBactual
  have hEf : exitCarry E 1=1 := by
    simpa only [hVshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hVf
  have hJf : exitCarry J 0=1 := by
    simpa only [hKshape,hLshape,exitCarry,Nat.reduceAdd,
      Nat.reduceDiv] using hKf
  let F := aligned J 0 1
  have hUshape : U=11::F := by
    simpa only [hLshape,aligned_cons,hJr,F,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using hUword
  have hF : bounded F := by
    intro x hx
    apply hU x
    rw [hUshape]
    exact List.mem_cons_of_mem 11 hx
  have hFull48 : eightElevenPhase48Tail 17 (11::F)=(10::S)++[4] := by
    simpa only [hUshape] using h48actual
  have hFcut : tenSeventeenPhase48Tail F=S++[4] := by
    have hh := hFull48
    rw [phase48_seventeen_eleven_complete_factor F hF,List.cons_append] at hh
    exact (List.cons.inj hh).2
  have hCne : C≠[] := by
    intro hc
    have hh : (1:Nat)=0 := by
      simpa only [hc,List.reverse_nil,exitCarry] using hCr
    exact (by decide : (1:Nat)≠0) hh
  have hCE : C.length=E.length := by
    simp only [hCword,N152CarrySeparation.NeutralRunInverse.aligned,
      List.length_zipWith,digits_length,List.length_reverse,Nat.min_self]
  have hFJ : F.length=J.length := by
    simp only [F,N152CarrySeparation.NeutralRunInverse.aligned,
      List.length_zipWith,digits_length,List.length_reverse,Nat.min_self]
  have hEne : E≠[] := by
    intro he
    apply hCne
    apply List.length_eq_zero_iff.mp
    simpa only [he,List.length_nil] using hCE
  have hJne : J≠[] := by
    intro hj
    have hh : (0:Nat)=1 := by simpa only [hj,exitCarry] using hJf
    exact (by decide : (0:Nat)≠1) hh
  have hFne : F≠[] := by
    intro hf
    apply hJne
    apply List.length_eq_zero_iff.mp
    simpa only [hf,List.length_nil] using hFJ.symm
  have hJC : J.length=C.length+1 := by
    simpa [digits_length] using congrArg List.length hJmap
  have hSF : S.length=F.length := by
    have hh : F.length+1=S.length+1 := by
      simpa [tenSeventeenPhase48Tail,digits_length] using congrArg List.length hFcut
    exact (Nat.add_right_cancel hh).symm
  have hResidual46 : phase52FifteenResidual (9::C)=5::J := by
    simpa only [hBshape,hLshape] using hLmap.symm
  have hWhole46 : 11::8::5::J=sevenPhase46Residual (11::15::9::C) 1 0 := by
    simpa only [hKshape,hLshape,hAshape,hBshape] using h46actual
  refine ⟨E,C,J,F,S,?_,?_,?_,?_,h49ten,hE,hC,hJ,hF,hS,
    hEne,hCne,hJne,hFne,hSne,hCword,rfl,hEf,hEr,hCr,hJf,hJr,hSf,
    hJmap,hFcut,hResidual46,hFull48,hWhole46,hCE,hFJ,hJC,hSF⟩
  · simpa only [hw,hOshape,hVshape] using h45
  · simpa only [hn,hAshape,hBshape] using h46
  · simpa only [hn,hKshape,hLshape] using h47
  · simpa only [hy,hDshape,hUshape] using h48

abbrev TenSeventeenPredecessorTrace (Q : Nat → List Nat) : Prop :=
  ∃ (L M B E : List Nat),
    Q 43=6::7::L ∧ Q 44=12::15::M ∧ Q 45=8::9::5::17::14::E ∧
    bounded L ∧ bounded M ∧ bounded B ∧ bounded E ∧
    L≠[] ∧ M≠[] ∧ B≠[] ∧ E≠[] ∧
    exitCarry L 0=0 ∧ exitCarry L.reverse 0=1 ∧
    (L.headD 0=9 ∨ L.headD 0=14) ∧
    M=aligned L 0 0 ∧ M=9::7::B ∧ exitCarry M.reverse 0=0 ∧
    sevenFollowingResidual M 1=(5::17::14::E)++[16] ∧
    tenSeventeenPhase44Tail B=(14::E)++[16] ∧
    ((B.headD 0=7 ∧ exitCarry B.reverse 0=0) ∨
     (B.headD 0=16 ∧ exitCarry B.reverse 0=1))

abbrev TenSeventeenJoinedTrace (Q : Nat → List Nat) : Prop :=
  ElevenOneTenPhase46JoinedTrace Q ∧ SevenSevenEarlierTrace Q ∧
    TenSeventeenForwardTrace Q ∧ TenSeventeenPredecessorTrace Q

/-- The original phase44 target and the later source are identified
through the literal Q45 equality before the new factor is used. -/
theorem eleven_one_ten_seventeen_sources
    (Q : Nat → List Nat) (hPre : ElevenOneTenPhase46JoinedTrace Q)
    (hEarlier : SevenSevenEarlierTrace Q)
    (h17 : (Q 45).tail.tail.tail.headD 0=17) :
    TenSeventeenJoinedTrace Q := by
  have hForward := (eleven_one_ten_seventeen_forward_sources Q hPre h17).2
  refine ⟨hPre,hEarlier,hForward,?_⟩
  obtain ⟨E,C,J,F,S,h45F,h46F,h47F,h48F,h49F,
    hE,hC,hJ,hF,hS,hEne,hForwardRest⟩ := hForward
  obtain ⟨L,M,W,N,Z,Y,H,h43E,h44E,h45E,h46E,h47E,h48E,h49E,
    hL,hM,hW,hN,hZ,hY,hH,hLne,hMne,hWne,hNne,hZtwo,hYtwo,hHtwo,
    hLf,hLr,hWf,hWr,hZf,hZr,hHf,hHr,hMdef,hNdef,hYdef,
    h44,h46,h48,hML,hWL,hNW,hZW,hYZ,hHZ,hL9,hL15,hH4⟩ := hEarlier
  have hEight : SevenEightOpeningFacts Q := hPre.2.1.1.2.2.1
  obtain ⟨hFive,hLsetQ,hM9Q,hMrQ,hEightRest⟩ := hEight
  have hM9 : M.headD 0=9 := by
    simpa only [h44E,List.tail_cons] using hM9Q
  have hMr : exitCarry M.reverse 0=0 := by
    simpa only [h44E,List.tail_cons] using hMrQ
  have hLset : L.headD 0=9 ∨ L.headD 0=14 := by
    simpa only [h43E,List.tail_cons] using hLsetQ
  have hWshape : W=5::17::14::E :=
    (List.cons.inj (List.cons.inj (h45E.symm.trans h45F)).2).2
  have hMap : sevenFollowingResidual M 1=(5::17::14::E)++[16] := by
    simpa only [hWshape] using h44
  obtain ⟨B,hMshape,hB,hBne,hBcut,hBrows⟩ :=
    phase44_nine_seventeen_fourteen_sources M (14::E) hM hM9 hMr rfl hMap
  exact ⟨L,M,B,E,h43E,h44E,h45F,hL,hM,hB,hE,hLne,hMne,hBne,hEne,
    hLf,hLr,hLset,hMdef,hMshape,hMr,hMap,hBcut,hBrows⟩

theorem returning_phase43_seven_eight_eleven_one_ten_seventeen_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
 ( ((  ((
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
      (Q 49).tail.tail.tail.headD 0=10 → ElevenOneTenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=10 →
      ElevenOneTenPhase46JoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=10 →
      (Q 45).tail.tail.tail.headD 0=17 → TenSeventeenJoinedTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_ten_preimages Q h hsix hp hk7 h8
  have hEarlier := (returning_phase43_seven_seven_earlier Q h hsix hp hk7).2
  refine ⟨hKeep,?_⟩
  intro h11 hc1 ht10 h17
  exact eleven_one_ten_seventeen_sources Q (hKeep.2 h11 hc1 ht10) hEarlier h17

theorem returning_phase12_two_second9_seven_eight_eleven_one_ten_seventeen_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
 ( ((  ((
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
      (Q 49).tail.tail.tail.headD 0=10 → ElevenOneTenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=10 →
      ElevenOneTenPhase46JoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=10 →
      (Q 45).tail.tail.tail.headD 0=17 → TenSeventeenJoinedTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_ten_preimages Q h P hrow12 h9 hk7 h8
  have hEarlier := (returning_phase12_two_second9_seven_seven_earlier Q h P hrow12 h9 hk7).2
  refine ⟨hKeep,?_⟩
  intro h11 hc1 ht10 h17
  exact eleven_one_ten_seventeen_sources Q (hKeep.2 h11 hc1 ht10) hEarlier h17

end PhaseFortyThreeSevenEightElevenOneTenSeventeen
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenSeventeen.phase52_five_source_words
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenSeventeen.aligned_one_one_nine_preimage
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenSeventeen.phase48_seventeen_eleven_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenSeventeen.phase44_seven_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenSeventeen.phase44_nine_seventeen_fourteen_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenSeventeen.eleven_one_ten_seventeen_forward_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenSeventeen.eleven_one_ten_seventeen_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenSeventeen.returning_phase43_seven_eight_eleven_one_ten_seventeen_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenSeventeen.returning_phase12_two_second9_seven_eight_eleven_one_ten_seventeen_sources
