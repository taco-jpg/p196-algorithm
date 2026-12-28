import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoSevenFirstFour
import Lean.PrivateName

/-! SAME c7 first4 branch. Full phase30 and phase32 equations, terminal16,
true inlets, the original physical parents and the same suffixes survive.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseTwentyEightPrefix
open PhaseThirtyThreeTwelvePreimage PhaseThirtyTwoSeventeenNineFollowingUpper
open PhaseThirtyThirtyTwoLowThreeExclusion PhaseThirtyOneFourFiveNineNineSources
open PhaseThirtySixPrefixBounds PhaseThirtyThirtyTwoHighThreeSources
open PhaseThirtyThirtyTwoSevenFirstFour
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "c7_low_aligned_nine_high" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoHighThreeSources
    `UniformCapLeftTailDynamics.PhaseThirtyThirtyTwoHighThreeSources.aligned_nine_zero_high_scalar))

namespace PhaseThirtyThirtyTwoSevenLowPrefixes

private theorem aligned_one_zero_sources (T Z : List Nat) (q : Nat)
    (hT : bounded T) (hrT : exitCarry T.reverse 0=q)
    (hMap : aligned T 0 0=1::Z) :
    ∃ P, bounded P ∧ exitCarry P.reverse 0=1 ∧
      ((q=0 ∧ T=0::P ∧ aligned P 0 0=Z) ∨
       (q=1 ∧ T=10::P ∧ aligned P 1 0=Z)) := by
  cases T with
  | nil =>
    have hBad : (0:Nat)=1 := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,
        List.zipWith_nil_left,List.headD_nil,List.headD_cons]
        using congrArg (fun W : List Nat => W.headD 0) hMap
    exact False.elim ((by decide : (0:Nat)≠1) hBad)
  | cons a P =>
    have ha : a≤18 := hT a List.mem_cons_self
    have hP : bounded P := fun x hx => hT x (List.mem_cons_of_mem a hx)
    have hrP : exitCarry P.reverse 0≤1 :=
      exit_bound P.reverse 0 (by decide)
        (fun x hx => hP x (List.mem_reverse.mp hx))
    have hPort : (a+exitCarry P.reverse 0)/10=q := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hrT
    have hh := hMap
    rw [aligned_cons] at hh
    have hHead : a%10+(a+exitCarry P.reverse 0)%10=1 := by
      simpa only [Nat.add_zero] using (List.cons.inj hh).1
    have hRest := (List.cons.inj hh).2
    have hRows : (a=0 ∧ exitCarry P.reverse 0=1) ∨
        (a=10 ∧ exitCarry P.reverse 0=1) := by
      omega
    rcases hRows with ⟨ha0,hr1⟩ | ⟨ha10,hr1⟩
    · refine ⟨P,hP,hr1,Or.inl ⟨?_,?_,?_⟩⟩
      · simpa only [ha0,hr1,Nat.reduceAdd,Nat.reduceDiv] using hPort.symm
      · simp only [ha0]
      · simpa only [ha0,Nat.reduceAdd,Nat.reduceDiv] using hRest
    · refine ⟨P,hP,hr1,Or.inr ⟨?_,?_,?_⟩⟩
      · simpa only [ha10,hr1,Nat.reduceAdd,Nat.reduceDiv] using hPort.symm
      · simp only [ha10]
      · simpa only [ha10,Nat.reduceAdd,Nat.reduceDiv] using hRest

theorem phase32_fourteen_seven_eleven_low_sources
    (S L B : List Nat) (hS : bounded S) (hL : bounded L)
    (hSr : exitCarry S.reverse 0=0) (hLword : L=aligned S 0 0)
    (hMap : phase32AfterSecond L 8 0=(14::7::11::B)++[16])
    (hState : (8+exitCarry L.reverse 0)%10=8+exitCarry L.reverse 0) :
    L=aligned S 0 0 ∧ phase32AfterSecond L 8 0=(14::7::11::B)++[16] ∧
    ∃ P V, bounded P ∧ bounded V ∧ exitCarry V.reverse 0=1 ∧
      phase32AfterSecond V 9 0=B++[16] ∧
      ((S=3::0::9::P ∧ L=6::1::9::V ∧ exitCarry P.reverse 0=1 ∧
          V=aligned P 0 0) ∨
       (S=3::0::14::P ∧ L=6::1::9::V ∧ exitCarry P.reverse 0=1 ∧
          V=aligned P 1 0) ∨
       (S=7::10::14::P ∧ L=15::1::9::V ∧ exitCarry P.reverse 0=0 ∧
          V=aligned P 1 0)) := by
  obtain ⟨hSaved,b,M,hLshape,hM,hb,hi2,hCut2,hNext2⟩ :=
    phase32_normal_complete_step L (7::11::B) 8 0 8 14 hL
      (by decide) (by simpa only [Nat.add_zero] using hState)
      (by decide) (by decide) hMap
  have hrM : exitCarry M.reverse 0≤1 :=
    exit_bound M.reverse 0 (by decide)
      (fun x hx => hM x (List.mem_reverse.mp hx))
  have hSix := c3_high_even_six b 0 (exitCarry M.reverse 0)
    hb (by decide) hrM (by simpa only [Nat.reduceSub] using hNext2)
  have hCutM : phase32AfterSecond M b (b/10)=(7::11::B)++[16] := by
    simpa only [hSix.2] using hCut2
  have hStateM : (b+exitCarry M.reverse 0)%10+b/10=6+exitCarry M.reverse 0 := by
    simpa only [hSix.2,Nat.reduceSub] using hNext2
  have hiM : b/10≤1 := by simpa only [hSix.2] using hi2
  obtain ⟨hSavedM,c,N,hMshape,hN,hc,hi3,hCut3,hNext3⟩ :=
    phase32_normal_complete_step M (11::B) b (b/10) 6 7 hM
      hiM hStateM (by decide) (by decide) hCutM
  have hrN : exitCarry N.reverse 0≤1 :=
    exit_bound N.reverse 0 (by decide)
      (fun x hx => hN x (List.mem_reverse.mp hx))
  have hOne := c3_32_odd_choices c (b/10) (exitCarry N.reverse 0) 1
    hc hiM hrN (Or.inl rfl) (by simpa only [Nat.reduceSub] using hNext3)
  have hCutN : phase32AfterSecond N c (c/10)=(11::B)++[16] := by
    simpa only [hOne.2] using hCut3
  have hStateN : (c+exitCarry N.reverse 0)%10+c/10=1+exitCarry N.reverse 0 := by
    simpa only [hOne.2,Nat.reduceSub] using hNext3
  have hiN : c/10≤1 := by simpa only [hOne.2] using hi3
  obtain ⟨V,hNshape,hV,hLow,hVr,hCutV⟩ :=
    c7_32_state_one_eleven_source N B c (c/10) hN hiN hStateN hCutN
  have hc1 : c=1 := by
    rcases hOne.1 with hc1 | hc10
    · exact hc1
    · have hBad : (1:Nat)=0 := by simpa only [hc10,Nat.reduceDiv] using hLow
      exact False.elim ((by decide : (1:Nat)≠0) hBad)
  have hAlignS : aligned S 0 0=b::1::9::V := by
    simpa only [hMshape,hNshape,hc1] using hLword.symm.trans hLshape
  obtain ⟨a,T,hSshape,ha,hT,hrT,hPort,hHead,hRest⟩ :=
    aligned_zero_cons_inverse S (1::9::V) b 0 hS hSr hAlignS
  have hFixed := c3_high_fifteen_zero a (exitCarry T.reverse 0) b
    hrT hPort hHead hSix.1
  refine ⟨hLword,hMap,?_⟩
  rcases hFixed with ⟨ha3,hr0,hb6⟩ | ⟨ha7,hr1,hb15⟩
  · have hAlignT : aligned T 0 0=1::9::V := by
      simpa only [ha3,Nat.reduceDiv] using hRest
    obtain ⟨U,hU,hUr,hRows⟩ :=
      aligned_one_zero_sources T (9::V) 0 hT hr0 hAlignT
    rcases hRows with ⟨hq,hT0,hAlignU⟩ | ⟨hBad,hT10,hAlignU⟩
    · obtain ⟨d,P,hUshape,hd,hP,hrP,hPortP,hHeadP,hRestP⟩ :=
        aligned_zero_cons_inverse U V 9 1 hU hUr hAlignU
      have hNine := c7_low_aligned_nine_high d (exitCarry P.reverse 0)
        hd hrP hPortP hHeadP
      refine ⟨P,V,hP,hV,hVr,hCutV,?_⟩
      rcases hNine.1 with hd9 | hd14
      · refine Or.inl ⟨?_,?_,hNine.2,?_⟩
        · simpa only [ha3,hT0,hUshape,hd9] using hSshape
        · simpa only [hb6,hMshape,hNshape,hc1] using hLshape
        · simpa only [hd9,Nat.reduceDiv] using hRestP.symm
      · refine Or.inr (Or.inl ⟨?_,?_,hNine.2,?_⟩)
        · simpa only [ha3,hT0,hUshape,hd14] using hSshape
        · simpa only [hb6,hMshape,hNshape,hc1] using hLshape
        · simpa only [hd14,Nat.reduceDiv] using hRestP.symm
    · exact False.elim ((by decide : (0:Nat)≠1) hBad)
  · have hAlignT : aligned T 0 0=1::9::V := by
      simpa only [ha7,Nat.reduceDiv] using hRest
    obtain ⟨U,hU,hUr,hRows⟩ :=
      aligned_one_zero_sources T (9::V) 1 hT hr1 hAlignT
    rcases hRows with ⟨hBad,hT0,hAlignU⟩ | ⟨hq,hT10,hAlignU⟩
    · exact False.elim ((by decide : (1:Nat)≠0) hBad)
    · have hNine := four_five31_nine_matching U V 1 hU (by decide) hUr hAlignU
      rcases hNine with ⟨hBad,hUnused⟩ | ⟨hOne,P,hUshape,hP,hPr,hVword⟩
      · exact False.elim ((by decide : (1:Nat)≠0) hBad)
      · exact ⟨P,V,hP,hV,hVr,hCutV,Or.inr (Or.inr ⟨
          by simpa only [ha7,hT10,hUshape] using hSshape,
          by simpa only [hb15,hMshape,hNshape,hc1] using hLshape,
          hPr,hVword⟩)⟩

theorem phase30_four_three_zero_fourteen_impossible
    (D P : List Nat) (hD : bounded D)
    (h30 : phase30Prefix D=6::4::5::9::9::4::3::0::14::P) : False := by
  obtain ⟨hSaved,V,i,p,hV,hi,hMap,hState⟩ :=
    phase30_six_four_five_nine_nine_cut D (4::3::0::14::P) hD
      (List.cons_ne_nil 4 (3::0::14::P)) h30
  obtain ⟨a,A,hVshape,hA,hj,hTail,hNext⟩ :=
    prefix36_normal_step V (3::0::14::P) i p 1 4 hV hi
      (List.cons_ne_nil 3 (0::14::P)) hState
      (by decide) (by decide) hMap.symm
  obtain ⟨b,B,hAshape,hB,hk,hTail2,hNext2⟩ :=
    prefix36_normal_step A (0::14::P) ((a+i)/10)
      ((a+exitCarry A.reverse 0)%10) 3 3 hA hj
      (List.cons_ne_nil 0 (14::P))
      (by simpa only [Nat.reduceSub] using hNext)
      (by decide) (by decide) hTail.symm
  obtain ⟨c,C,hBshape,hC,hl,hTail3,hNext3⟩ :=
    prefix36_normal_step B (14::P) ((b+(a+i)/10)/10)
      ((b+exitCarry B.reverse 0)%10) 0 0 hB hk
      (List.cons_ne_nil 14 P)
      (by simpa only [Nat.reduceSub] using hNext2)
      (by decide) (by decide) hTail2.symm
  have hUpper := prefix36_head_upper C ((c+(b+(a+i)/10)/10)/10)
    ((c+exitCarry C.reverse 0)%10) 0 hC
    (by simpa only [Nat.reduceSub] using hNext3)
  have hBad : (14:Nat)≤10 := by
    simpa only [←hTail3,List.headD_cons,Nat.zero_add] using hUpper
  exact (by decide : ¬(14:Nat)≤10) hBad

theorem phase30_phase32_c7_low_two
    (D S L B : List Nat) (hD : bounded D) (hS : bounded S) (hL : bounded L)
    (hSr : exitCarry S.reverse 0=0) (hLword : L=aligned S 0 0)
    (h30 : phase30Prefix D=6::4::5::9::9::4::S)
    (h32 : phase32AfterSecond L 8 0=(14::7::11::B)++[16])
    (hState : (8+exitCarry L.reverse 0)%10=8+exitCarry L.reverse 0) :
    phase30Prefix D=6::4::5::9::9::4::S ∧ L=aligned S 0 0 ∧
    phase32AfterSecond L 8 0=(14::7::11::B)++[16] ∧
    ∃ P V, bounded P ∧ bounded V ∧ exitCarry V.reverse 0=1 ∧
      phase32AfterSecond V 9 0=B++[16] ∧
      ((S=3::0::9::P ∧ L=6::1::9::V ∧ exitCarry P.reverse 0=1 ∧
          V=aligned P 0 0) ∨
       (S=7::10::14::P ∧ L=15::1::9::V ∧ exitCarry P.reverse 0=0 ∧
          V=aligned P 1 0)) := by
  obtain ⟨hLkeep,h32keep,P,V,hP,hV,hVr,hTail,hRows⟩ :=
    phase32_fourteen_seven_eleven_low_sources S L B hS hL hSr hLword h32 hState
  refine ⟨h30,hLkeep,h32keep,P,V,hP,hV,hVr,hTail,?_⟩
  rcases hRows with h309 | h3014 | h71014
  · exact Or.inl h309
  · have hBad30 : phase30Prefix D=6::4::5::9::9::4::3::0::14::P := by
      simpa only [h3014.1] using h30
    exact False.elim (phase30_four_three_zero_fourteen_impossible D P hD hBad30)
  · exact Or.inr h71014

abbrev C7FirstFourPhysicalTrace (Q : Nat → List Nat) (B : List Nat) : Prop :=
  PhaseThirtyOneThirtyEightTrace Q ∧
  (PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
    Phase33TwelvePreimageTrace Q ∧ phase30Prefix (Q 30)=6::Q 31 ∧
    FourFiveNineNinePreimage Q (17::14::7::11::B)) ∧
  ∃ S L, bounded S ∧ bounded L ∧
    Q 31=4::5::9::9::4::S ∧ Q 32=8::10::18::18::8::L ∧
    exitCarry S.reverse 0=0 ∧ exitCarry S 0=0 ∧
    L=aligned S 0 0 ∧
    phase32AfterSecond L 8 0=(14::7::11::B)++[16] ∧
    (8+exitCarry L.reverse 0)%10=8+exitCarry L.reverse 0

theorem returning_phase31_c7_low_two
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (B : List Nat)
    (h33 : Q 33=12::9::10::18::17::14::7::11::B) :
    C7FirstFourPhysicalTrace Q B ∧
    ∃ P V, bounded P ∧ bounded V ∧ exitCarry V.reverse 0=1 ∧
      phase32AfterSecond V 9 0=B++[16] ∧
      ((Q 31=4::5::9::9::4::3::0::9::P ∧
        Q 32=8::10::18::18::8::6::1::9::V ∧
        exitCarry P.reverse 0=1 ∧ exitCarry P 0=0 ∧ V=aligned P 0 0) ∨
       (Q 31=4::5::9::9::4::7::10::14::P ∧
        Q 32=8::10::18::18::8::15::1::9::V ∧
        exitCarry P.reverse 0=0 ∧ exitCarry P 1=0 ∧ V=aligned P 1 0)) := by
  have hKeep := returning_phase31_c7_first_four Q h B h33
  have hWhole := hKeep.2.1.1
  obtain ⟨hP27,h27,hPf,hPr,h28,hB28,hCut28,hB29,h30,h29f,h29r,
    hB30,hCut30,h29ne,hHeads⟩ := hWhole
  obtain ⟨S,L,hS,hL,h31,h32,hSr,hSf,hLword,hMap,hState⟩ := hKeep.2.2
  have hPhase30 : phase30Prefix (Q 30)=6::4::5::9::9::4::S := by
    simpa only [h31] using hKeep.2.1.2.2.1
  obtain ⟨h30keep,hLkeep,h32keep,P,V,hP,hV,hVr,hTail,hRows⟩ :=
    phase30_phase32_c7_low_two (Q 30) S L B hB30 hS hL hSr hLword
      hPhase30 hMap hState
  refine ⟨hKeep,P,V,hP,hV,hVr,hTail,?_⟩
  rcases hRows with ⟨hS309,hL619,hPr1,hVword⟩ |
    ⟨hS71014,hL1519,hPr0,hVword⟩
  · refine Or.inl ⟨?_,?_,hPr1,?_,hVword⟩
    · simpa only [hS309] using h31
    · simpa only [hL619] using h32
    · simpa only [hS309,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hSf
  · refine Or.inr ⟨?_,?_,hPr0,?_,hVword⟩
    · simpa only [hS71014] using h31
    · simpa only [hL1519] using h32
    · simpa only [hS71014,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hSf

#print axioms phase32_fourteen_seven_eleven_low_sources
#print axioms phase30_four_three_zero_fourteen_impossible
#print axioms phase30_phase32_c7_low_two
#print axioms returning_phase31_c7_low_two

end PhaseThirtyThirtyTwoSevenLowPrefixes
end UniformCapLeftTailDynamics
