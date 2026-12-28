import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoLowThreeExclusion
import Lean.PrivateName

/-! SAME phase30/31/32 c7 prefix. All complete maps, terminal16,
actual quotient inlets and both original physical parents are retained.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseTwentyEightPrefix
open PhaseThirtyThreeTwelvePreimage PhaseThirtyTwoSeventeenNineFollowingUpper
open PhaseThirtyThirtyTwoLowThreeExclusion PhaseThirtyOneFourFiveNineNineSources
open PhaseThirtySixPrefixBounds
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "c7_32_state_one_eleven_source" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoLowThreeExclusion
    `UniformCapLeftTailDynamics.PhaseThirtyThirtyTwoLowThreeExclusion.phase32_state_one_eleven_source))
macro "c7_36_nonterminal_step" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion.phase36_scan_nonterminal_step))

namespace PhaseThirtyThirtyTwoSevenFirstFour

private theorem six_source_choices (a i r : Nat)
    (ha : a≤18) (hi : i≤1) (hr : r≤1)
    (hs : (a+r)%10+(a+i)/10=6+r) :
    (a=6 ∨ a=15) ∧ (a+i)/10=a/10 := by
  omega

private theorem aligned_six_fifteen_high (a r b : Nat)
    (ha : a≤18) (hr : r≤1) (hp : (a+r)/10=1)
    (hh : a%10+(a+r)%10=b) (hb : b=6 ∨ b=15) :
    (a=13 ∧ r=0 ∧ b=6) ∨ (a=17 ∧ r=1 ∧ b=15) := by
  rcases hb with rfl | rfl <;> omega

private theorem aligned_one_one_scalar (a r : Nat)
    (ha : a≤18) (hr : r≤1)
    (hh : (a+1)%10+(a+r)%10=1) :
    (a=0 ∧ r=0) ∨ (a=10 ∧ r=0) := by
  omega

private theorem aligned_one_one_sources (T Z : List Nat) (q : Nat)
    (hT : bounded T) (hrT : exitCarry T.reverse 0=q)
    (hMap : aligned T 1 0=1::Z) :
    ∃ P, bounded P ∧ exitCarry P.reverse 0=0 ∧
      ((q=0 ∧ T=0::P) ∨ (q=1 ∧ T=10::P)) := by
  cases T with
  | nil =>
    have hBad : (0:Nat)=1 := by
      simpa only [aligned,digits,List.reverse_nil,List.zipWith_nil_left,
        List.headD_nil,List.headD_cons]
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
    have hHead : (a+1)%10+(a+exitCarry P.reverse 0)%10=1 := by
      simpa only [aligned_cons,List.headD_cons]
        using congrArg (fun W : List Nat => W.headD 0) hMap
    rcases aligned_one_one_scalar a (exitCarry P.reverse 0) ha hrP hHead with
      ⟨ha0,hr0⟩ | ⟨ha10,hr0⟩
    · refine ⟨P,hP,hr0,Or.inl ⟨?_,?_⟩⟩
      · simpa only [ha0,hr0,Nat.reduceAdd,Nat.reduceDiv] using hPort.symm
      · simp only [ha0]
    · refine ⟨P,hP,hr0,Or.inr ⟨?_,?_⟩⟩
      · simpa only [ha10,hr0,Nat.reduceAdd,Nat.reduceDiv] using hPort.symm
      · simp only [ha10]

theorem phase32_fourteen_seven_eleven_high_sources
    (S L B : List Nat) (hS : bounded S) (hL : bounded L)
    (hSr : exitCarry S.reverse 0=1) (hLword : L=aligned S 0 0)
    (hMap : phase32AfterSecond L 17 1=(14::7::11::B)++[16])
    (hState : (17+exitCarry L.reverse 0)%10+1=8+exitCarry L.reverse 0) :
    ∃ P, bounded P ∧ exitCarry P.reverse 0=0 ∧
      (S=13::0::P ∨ S=17::10::P) := by
  obtain ⟨hSaved,b,M,hLshape,hM,hb,hi2,hCut2,hNext2⟩ :=
    phase32_normal_complete_step L (7::11::B) 17 1 8 14 hL
      (by decide) hState (by decide) (by decide) hMap
  have hrM : exitCarry M.reverse 0≤1 :=
    exit_bound M.reverse 0 (by decide)
      (fun x hx => hM x (List.mem_reverse.mp hx))
  have hSix := six_source_choices b 1 (exitCarry M.reverse 0)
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
    aligned_zero_cons_inverse S (1::9::V) b 1 hS hSr hAlignS
  rcases aligned_six_fifteen_high a (exitCarry T.reverse 0) b
      ha hrT hPort hHead hSix.1 with
    ⟨ha13,hr0,hb6⟩ | ⟨ha17,hr1,hb15⟩
  · have hAlignT : aligned T 1 0=1::9::V := by
      simpa only [ha13,Nat.reduceDiv] using hRest
    obtain ⟨P,hP,hPr,hRows⟩ := aligned_one_one_sources T (9::V) 0 hT hr0 hAlignT
    rcases hRows with ⟨hq,hT0⟩ | ⟨hBad,hT10⟩
    · exact ⟨P,hP,hPr,Or.inl (by simpa only [ha13,hT0] using hSshape)⟩
    · exact False.elim ((by decide : (0:Nat)≠1) hBad)
  · have hAlignT : aligned T 1 0=1::9::V := by
      simpa only [ha17,Nat.reduceDiv] using hRest
    obtain ⟨P,hP,hPr,hRows⟩ := aligned_one_one_sources T (9::V) 1 hT hr1 hAlignT
    rcases hRows with ⟨hBad,hT0⟩ | ⟨hq,hT10⟩
    · exact False.elim ((by decide : (1:Nat)≠0) hBad)
    · exact ⟨P,hP,hPr,Or.inr (by simpa only [ha17,hT10] using hSshape)⟩

private theorem phase36_zero_pad_head_le_nine (V : List Nat) :
    (phase36Scan V 0 0).headD 0≤9 := by
  cases V with
  | nil => decide
  | cons a A =>
    have ha : a%10<10 := Nat.mod_lt a (by decide)
    simpa only [phase36_scan_cons,List.headD_cons,Nat.add_zero]
      using (Nat.le_of_lt_succ ha)

private theorem phase36_seventeen_ten_at_seven_impossible
    (V T : List Nat) (i p : Nat) (hV : bounded V) (hi : i≤1)
    (hState : p+i=7+exitCarry V.reverse 0)
    (hMap : phase36Scan V i p=17::10::T) : False := by
  obtain ⟨a,A,hVshape,ha,hA,hj,hr,hHead,hCut⟩ :=
    c7_36_nonterminal_step V (10::T) i p 17 hV hi
      (List.cons_ne_nil 10 T) hMap
  have hState' : p+i=7+(a+exitCarry A.reverse 0)/10 := by
    simpa only [hVshape,List.reverse_cons,exit_append,exitCarry] using hState
  have hExcess := c3_32_excess_cell a i (exitCarry A.reverse 0) p 7
    ha hi hr hState' (by simpa only [Nat.reduceAdd] using hHead.symm)
  have hZero : (10::T)=phase36Scan A 0 0 := by
    simpa only [hExcess.1,hExcess.2.1,hExcess.2.2,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using hCut
  have hUpper := phase36_zero_pad_head_le_nine A
  have hBad : (10:Nat)≤9 := by
    simpa only [←hZero,List.headD_cons] using hUpper
  exact (by decide : ¬(10:Nat)≤9) hBad

theorem phase30_eight_thirteen_zero_or_seventeen_ten_impossible
    (D R P : List Nat) (hD : bounded D)
    (h30 : phase30Prefix D=6::4::5::9::9::R)
    (hRows : R=8::13::0::P ∨ R=8::17::10::P) : False := by
  have hRne : R≠[] := by
    rcases hRows with hA | hB
    · rw [hA]; exact List.cons_ne_nil 8 (13::0::P)
    · rw [hB]; exact List.cons_ne_nil 8 (17::10::P)
  obtain ⟨hSaved,V,i,p,hV,hi,hMap,hState⟩ :=
    phase30_six_four_five_nine_nine_cut D R hD hRne h30
  rcases hRows with h130 | h1710
  · have hCut : phase36Scan V i p=8::13::0::P := by
      simpa only [h130] using hMap.symm
    obtain ⟨a,A,hVshape,hA,hj,hTail,hNext⟩ :=
      prefix36_normal_step V (13::0::P) i p 1 8 hV hi
        (List.cons_ne_nil 13 (0::P)) hState (by decide) (by decide) hCut
    obtain ⟨b,B,hAshape,hB,hk,hTail2,hNext2⟩ :=
      prefix36_normal_step A (0::P) ((a+i)/10)
        ((a+exitCarry A.reverse 0)%10) 7 13 hA hj
        (List.cons_ne_nil 0 P) hNext (by decide) (by decide) hTail.symm
    have hLower := four_five31_head_lower B ((b+(a+i)/10)/10)
      ((b+exitCarry B.reverse 0)%10)
    have hPad : (b+exitCarry B.reverse 0)%10≤0 := by
      simpa only [←hTail2,List.headD_cons] using hLower
    have hBad : (6:Nat)≤1 :=
      four_five31_state_lower ((b+(a+i)/10)/10)
        ((b+exitCarry B.reverse 0)%10) 6 (exitCarry B.reverse 0) 0
        hk hNext2 hPad
    exact (by decide : ¬(6:Nat)≤1) hBad
  · have hCut : phase36Scan V i p=8::17::10::P := by
      simpa only [h1710] using hMap.symm
    obtain ⟨a,A,hVshape,hA,hj,hTail,hNext⟩ :=
      prefix36_normal_step V (17::10::P) i p 1 8 hV hi
        (List.cons_ne_nil 17 (10::P)) hState (by decide) (by decide) hCut
    exact phase36_seventeen_ten_at_seven_impossible A P ((a+i)/10)
      ((a+exitCarry A.reverse 0)%10) hA hj hNext hTail.symm

theorem phase30_phase32_c7_first_four
    (D R A B : List Nat) (hD : bounded D) (hR : bounded R) (hA : bounded A)
    (hRr : exitCarry R.reverse 0=0) (hAword : A=aligned R 0 0)
    (h30 : phase30Prefix D=6::4::5::9::9::R)
    (h32 : phase32AfterSecond A 18 1=(17::14::7::11::B)++[16]) :
    A=aligned R 0 0 ∧ phase32AfterSecond A 18 1=(17::14::7::11::B)++[16] ∧
      ∃ S L, R=4::S ∧ A=8::L ∧ bounded S ∧ bounded L ∧
        L=aligned S 0 0 ∧ exitCarry S.reverse 0=0 ∧
        phase32AfterSecond L 8 0=(14::7::11::B)++[16] ∧
        (8+exitCarry L.reverse 0)%10=8+exitCarry L.reverse 0 := by
  obtain ⟨hAkeep,h32keep,d,g,S,L,hRshape,hAshape,hS,hL,hLword,
    hRows,hCut,hState⟩ :=
    phase32_seventeen_aligned_opening R A (14::7::11::B) hR hA hRr hAword h32
  refine ⟨hAkeep,h32keep,?_⟩
  rcases hRows with ⟨hd4,hg8,hSr0⟩ | ⟨hd8,hg17,hSr1⟩
  · refine ⟨S,L,?_,?_,hS,hL,hLword,hSr0,?_,?_⟩
    · simpa only [hd4] using hRshape
    · simpa only [hg8] using hAshape
    · simpa only [hg8,Nat.reduceDiv] using hCut
    · simpa only [hg8,Nat.reduceDiv,Nat.add_zero] using hState
  · have hHighMap : phase32AfterSecond L 17 1=(14::7::11::B)++[16] := by
      simpa only [hg17,Nat.reduceDiv] using hCut
    have hHighState : (17+exitCarry L.reverse 0)%10+1=8+exitCarry L.reverse 0 := by
      simpa only [hg17,Nat.reduceDiv] using hState
    obtain ⟨P,hP,hPr,hHighRows⟩ :=
      phase32_fourteen_seven_eleven_high_sources S L B hS hL hSr1
        hLword hHighMap hHighState
    have hRrows : R=8::13::0::P ∨ R=8::17::10::P := by
      rcases hHighRows with h130 | h1710
      · exact Or.inl (by simpa only [hd8,h130] using hRshape)
      · exact Or.inr (by simpa only [hd8,h1710] using hRshape)
    exact False.elim
      (phase30_eight_thirteen_zero_or_seventeen_ten_impossible D R P hD h30 hRrows)

theorem returning_phase31_c7_first_four
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (B : List Nat)
    (h33 : Q 33=12::9::10::18::17::14::7::11::B) :
    PhaseThirtyOneThirtyEightTrace Q ∧
    (PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
      Phase33TwelvePreimageTrace Q ∧ phase30Prefix (Q 30)=6::Q 31 ∧
      FourFiveNineNinePreimage Q (17::14::7::11::B)) ∧
    ∃ S L, bounded S ∧ bounded L ∧
      Q 31=4::5::9::9::4::S ∧ Q 32=8::10::18::18::8::L ∧
      exitCarry S.reverse 0=0 ∧ exitCarry S 0=0 ∧
      L=aligned S 0 0 ∧
      phase32AfterSecond L 8 0=(14::7::11::B)++[16] ∧
      (8+exitCarry L.reverse 0)%10=8+exitCarry L.reverse 0 := by
  have h12 : (Q 33).headD 0=12 := by simp only [h33,List.headD_cons]
  have hPre := returning_phase33_twelve_preimage Q h h12
  have hKeep := returning_phase31_four_five_nine_nine_sources Q h
    (17::14::7::11::B) hPre.2 h33
  have hWhole := hKeep.1
  obtain ⟨hP,h27,hPf,hPr,h28,hB28,hCut28,hB29,h30,h29f,h29r,
    hB30,hCut30,h29ne,hHeads⟩ := hWhole
  obtain ⟨R,A,hR,hA,h31,h32,hRr,hRf,hAword,hPhase32⟩ := hKeep.2.2.2
  have hPhase30 : phase30Prefix (Q 30)=6::4::5::9::9::R := by
    simpa only [h31] using hKeep.2.2.1
  obtain ⟨hAkeep,h32keep,S,L,hRshape,hAshape,hS,hL,hLword,hSr,hCut,hState⟩ :=
    phase30_phase32_c7_first_four (Q 30) R A B hB30 hR hA
      hRr hAword hPhase30 hPhase32
  refine ⟨hPre.1,hKeep,S,L,hS,hL,?_,?_,hSr,?_,hLword,hCut,hState⟩
  · simpa only [hRshape] using h31
  · simpa only [hAshape] using h32
  · simpa only [hRshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hRf

#print axioms phase32_fourteen_seven_eleven_high_sources
#print axioms phase30_eight_thirteen_zero_or_seventeen_ten_impossible
#print axioms phase30_phase32_c7_first_four
#print axioms returning_phase31_c7_first_four

end PhaseThirtyThirtyTwoSevenFirstFour
end UniformCapLeftTailDynamics
