import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoSevenSecondEarlier
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenEarlierSources
import Lean.PrivateName

/-! A further same-word restriction of the surviving c7 second row.
The complete phase34 terminal4+exit cut and phase36 terminal2+exit cut
are kept. The same actual source suffix is selected as3,10 and its
later output begins8 or9. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyFourThirtySixCommonSources
open PhaseTwentyEightThirtyHighThreeSources PhaseTwentyEightThirtySevenSecondSources
open PhaseThirtyThirtyTwoSevenSecondEarlier
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "c7_tail_state_eight" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenEarlierSources
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenEarlierSources.normal_source_state_choices))

macro "c7_tail_seven_sixteen_zero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSources
    `UniformCapLeftTailDynamics.PhaseThirtySixThirtyEightTenThirteenSources.aligned_seven_sixteen_zero))

namespace PhaseThirtyThirtyTwoSevenSecondTailSources

private theorem aligned_one_eight_seventeen_low
    (a r g : Nat) (hr : r≤1) (hPort : (a+r)/10=0)
    (hHead : g=(a+1)%10+(a+r)%10) (hg : g=8 ∨ g=17) :
    (a=3 ∧ r=1 ∧ g=8) ∨ (a=8 ∧ r=0 ∧ g=17) := by
  have hsum : a+r<10 := by omega
  have hNotNine : a≠9 := by
    intro h9
    have hr0 : r=0 := by omega
    have hg9 : g=9 := by
      simpa only [h9,hr0,Nat.reduceAdd,Nat.reduceMod] using hHead
    rcases hg with h8 | h17 <;> omega
  have ha1 : a+1<10 := by omega
  have ha0 : a<10 := by omega
  have hBase : a%10+(a+r)%10=g-1 := by
    have hExact : g=a+1+(a+r) := by
      simpa only [Nat.mod_eq_of_lt ha1,Nat.mod_eq_of_lt hsum] using hHead
    rw [Nat.mod_eq_of_lt ha0,Nat.mod_eq_of_lt hsum]
    omega
  have hChoice : g-1=7 ∨ g-1=16 := by
    rcases hg with h8 | h17
    · exact Or.inl (by simp only [h8,Nat.reduceSub])
    · exact Or.inr (by simp only [h17,Nat.reduceSub])
  rcases c7_tail_seven_sixteen_zero a r (g-1) hr hPort hBase hChoice with
    ⟨ha3,hr1,hy7⟩ | ⟨ha8,hr0,hy16⟩
  · exact Or.inl ⟨ha3,hr1,by rcases hg with h8 | h17 <;> omega⟩
  · exact Or.inr ⟨ha8,hr0,by rcases hg with h8 | h17 <;> omega⟩

private theorem phase34_high_zero_complete_cut
    (K T : List Nat) (s : Nat) (hK : bounded K) (hs : s=3 ∨ s=8)
    (hKr : exitCarry K.reverse 1=1)
    (hMap : phase34Scan K 0 0=(s::T)++[10]) :
    ∃ A, K=(s+10)::A ∧ bounded A ∧
      phase34Scan A 1 (s+exitCarry A.reverse 1)=T++[10] := by
  cases K with
  | nil =>
    have hBad : ([] : List Nat)=T++[10] := by
      simpa only [phase34Scan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hMap
    have hLen : (0:Nat)=T.length+1 := by
      simpa only [List.length_nil,List.length_append,List.length_cons,
        Nat.zero_add] using congrArg List.length hBad
    exact Nat.noConfusion hLen
  | cons a A =>
    have ha : a≤18 := hK a List.mem_cons_self
    have hA : bounded A := fun x hx => hK x (List.mem_cons_of_mem a hx)
    have hr : exitCarry A.reverse 1≤1 :=
      exit_bound A.reverse 1 (by decide)
        (fun x hx => hA x (List.mem_reverse.mp hx))
    have hPort : (a+exitCarry A.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hKr
    have hPair := List.cons.inj ((phase34_scan_cons a A 0 0).symm.trans hMap)
    have hHead : a%10=s := by
      simpa only [Nat.add_zero] using hPair.1
    have haFull : a=s+10 := by
      rcases hs with h3 | h8 <;> omega
    have hInlet : (a+0)/10=1 := by
      rcases hs with h3 | h8 <;> omega
    have hPad : (a+exitCarry A.reverse 1)%10=s+exitCarry A.reverse 1 := by
      rcases hs with h3 | h8 <;> omega
    refine ⟨A,?_,hA,?_⟩
    · simp only [haFull]
    · simpa only [hInlet,hPad] using hPair.2

private theorem low_three_following_source_ten
    (b r w q : Nat) (hb : b≤14) (hr : r≤1) (hq : q≤1)
    (hPort : (b+r)/10=1) (hWord : w=b%10+(b+r)%10)
    (hNext : w%10+8+(w+q)/10≤9) : b=10 ∧ w=r := by
  by_cases hb10 : b<10
  · have hb9 : b=9 := by omega
    have hr1 : r=1 := by omega
    have hw9 : w=9 := by
      simpa only [hb9,hr1,Nat.reduceAdd,Nat.reduceMod] using hWord
    omega
  · have hbLower : 10≤b := by omega
    have hwUpper : w≤9 := by omega
    have hwMod : w%10=w := Nat.mod_eq_of_lt (by omega)
    have hbExact : b=10 := by omega
    refine ⟨hbExact,?_⟩
    have hrMod : r%10=r := Nat.mod_eq_of_lt (by omega)
    simpa only [hbExact,Nat.reduceMod,Nat.zero_add,
      Nat.add_mod,Nat.reduceAdd,hrMod] using hWord

private theorem high_eight_following_impossible
    (b r w q : Nat) (hb : 8≤b) (hr : r≤1) (hq : q≤1)
    (hPort : (b+r)/10=0) (hWord : w=b%10+(b+r)%10)
    (hNext : (w+1)%10+7+(w+q)/10≤9) : False := by
  have hsum : b+r<10 := by omega
  have hb0 : b<10 := by omega
  have hExact : w=b+(b+r) := by
    simpa only [Nat.mod_eq_of_lt hb0,Nat.mod_eq_of_lt hsum] using hWord
  have hwLow : 16≤w := by omega
  have hwHigh : w≤18 := by omega
  omega

private theorem terminal_bit_arithmetic (r q : Nat) (hr : r≤1) (hq : q≤1) :
    (r=0 ∨ r=1) ∧ r%10=r ∧ r/10=0 ∧
    (r+q)%10=r+q ∧ (r+q)/10=0 ∧
    (8+r)%10=8+r ∧ (17+r)%10=7+r ∧ (8+r+1)/10=r := by
  refine ⟨by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega⟩

private theorem zero_exit_arithmetic (a r : Nat) (h : (a+r)/10=0) :
    a≤9 ∧ (a=9 → r=0) := by
  constructor
  · omega
  · intro ha
    omega

abbrev C7SecondTerminalShape (S L K P : List Nat) : Prop :=
  ∃ R H A r P1,
    bounded R ∧ bounded H ∧ bounded A ∧ bounded P1 ∧
    S=3::10::R ∧ L=8::r::H ∧ K=13::A ∧
    r=exitCarry R.reverse 1 ∧ r≤1 ∧ H=aligned R 1 1 ∧
    exitCarry R 1=1 ∧
    phase34Scan A 1 (3+exitCarry A.reverse 1)=(10::R)++[10] ∧
    P=(8+r)::P1 ∧ P1=phase36Scan H 0 (r+exitCarry H.reverse 0) ∧
    exitCarry P1 r=0 ∧ (r=1 → exitCarry P1.reverse 0=0)

theorem c7_second_terminal_three_ten_sources
    (S L K P : List Nat) (hS : bounded S) (hL : bounded L)
    (hK : bounded K) (hP : bounded P)
    (hSf : exitCarry S 1=1) (hSr : exitCarry S.reverse 1=0)
    (hLword : L=aligned S 1 1) (hKr : exitCarry K.reverse 1=1)
    (hKcut : phase34Scan K 0 0=S++[10])
    (hScan : phase36Scan L 0 (6+exitCarry L.reverse 0)=14::P)
    (hPr : exitCarry P.reverse 0=0) (hPf : exitCarry P 1=0) :
    phase34Scan K 0 0=S++[10] ∧
      phase36Scan L 0 (6+exitCarry L.reverse 0)=14::P ∧
      C7SecondTerminalShape S L K P := by
  refine ⟨hKcut,hScan,?_⟩
  have hPne : P≠[] := by
    intro hnil
    have hBad : (1:Nat)=0 := by simpa only [hnil,exitCarry] using hPf
    exact (by decide : (1:Nat)≠0) hBad
  have hPupper : P.headD 0≤9 := by
    cases P with
    | nil => exact (by decide : (0:Nat)≤9)
    | cons p P0 =>
      have hPort : (p+exitCarry P0.reverse 0)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hPr
      exact (zero_exit_arithmetic p (exitCarry P0.reverse 0) hPort).1
  obtain ⟨a,T,g,G,hSshape,ha,hT,hg,hG,hLshape,hGword,hgDef,hrT,hqG,hTail,hNext⟩ :=
    c7_second_aligned_step S L P 1 0 (6+exitCarry L.reverse 0) 6 14
      hS hL (by decide) hPne hLword
      (by simp only [Nat.add_zero]) (by decide) (by decide) hScan
  have hEight := c7_tail_state_eight g 0 (exitCarry G.reverse 0) 8
    hg (by decide) hqG (Or.inr (Or.inr rfl))
    (by simpa only [Nat.reduceSub] using hNext)
  have hSourcePort : (a+exitCarry T.reverse 1)/10=0 := by
    simpa only [hSshape,List.reverse_cons,exit_append,exitCarry] using hSr
  have hRows := aligned_one_eight_seventeen_low a (exitCarry T.reverse 1) g
    hrT hSourcePort hgDef hEight.1
  have hGword0 : G=aligned T 0 1 := by
    rcases hRows with ⟨ha3,hr1,hg8⟩ | ⟨ha8,hr0,hg17⟩
    · simpa only [ha3,Nat.reduceAdd,Nat.reduceDiv] using hGword
    · simpa only [ha8,Nat.reduceAdd,Nat.reduceDiv] using hGword
  have hTne : T≠[] := by
    intro hnil
    have hGnil : G=[] := by
      simpa only [hnil,N152CarrySeparation.NeutralRunInverse.aligned,
        digits,List.reverse_nil,List.zipWith_nil_left] using hGword0
    have hPten : P=[10] := by
      rcases hEight.1 with hg8 | hg17
      · simpa only [hGnil,hg8,phase36Scan,digits,exitCarry,
          List.reverse_nil,List.nil_append,List.zipWith_cons_cons,
          List.zipWith_nil_left,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hTail
      · simpa only [hGnil,hg17,phase36Scan,digits,exitCarry,
          List.reverse_nil,List.nil_append,List.zipWith_cons_cons,
          List.zipWith_nil_left,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hTail
    have hBad : (10:Nat)≤9 := by simpa only [hPten,List.headD_cons] using hPupper
    exact (by decide : ¬(10:Nat)≤9) hBad
  obtain ⟨b,R,hTshape⟩ := List.exists_cons_of_ne_nil hTne
  have hb : b≤18 := hT b (by rw [hTshape]; exact List.mem_cons_self)
  have hR : bounded R := fun x hx => hT x
    (by rw [hTshape]; exact List.mem_cons_of_mem b hx)
  have hr : exitCarry R.reverse 1≤1 :=
    exit_bound R.reverse 1 (by decide)
      (fun x hx => hR x (List.mem_reverse.mp hx))
  let r := exitCarry R.reverse 1
  let w := b%10+(b+r)%10
  let H := aligned R (b/10) 1
  have hGshape : G=w::H := by
    simpa only [hTshape,aligned_cons,Nat.add_zero,w,H,r] using hGword0
  have hw : w≤18 := hG w (by rw [hGshape]; exact List.mem_cons_self)
  have hH : bounded H := fun x hx => hG x
    (by rw [hGshape]; exact List.mem_cons_of_mem w hx)
  have hq : exitCarry H.reverse 0≤1 :=
    exit_bound H.reverse 0 (by decide)
      (fun x hx => hH x (List.mem_reverse.mp hx))
  have hGr : exitCarry G.reverse 0=(w+exitCarry H.reverse 0)/10 := by
    simp only [hGshape,List.reverse_cons,exit_append,exitCarry]
  have hWord : w=b%10+(b+r)%10 := rfl
  have hrBit : r≤1 := hr
  rcases hRows with ⟨ha3,hTr1,hg8⟩ | ⟨ha8,hTr0,hg17⟩
  · obtain ⟨A,hKshape,hA,hAcut⟩ :=
      phase34_high_zero_complete_cut K (b::R) 3 hK (Or.inl rfl) hKr
        (by simpa only [hSshape,ha3,hTshape] using hKcut)
    have hStateA : (3+exitCarry A.reverse 1)+1=4+exitCarry A.reverse 1 := by
      simpa only [Nat.reduceAdd] using Nat.add_right_comm 3 (exitCarry A.reverse 1) 1
    have hBounds := c7_second_bounds A R 1 (3+exitCarry A.reverse 1) 4 b
      hA (by decide) hStateA hAcut
    have hb14 : b≤14 := by simpa only [Nat.reduceAdd] using hBounds.2
    have hTrPort : (b+r)/10=1 := by
      simpa only [hTshape,List.reverse_cons,exit_append,exitCarry,r] using hTr1
    have hPad : (8+exitCarry G.reverse 0)%10=8+exitCarry G.reverse 0 :=
      (terminal_bit_arithmetic (exitCarry G.reverse 0) 0 hqG (by decide)).2.2.2.2.2.1
    have hPcut : P=phase36Scan G 0 (8+exitCarry G.reverse 0) := by
      simpa only [hg8,Nat.reduceAdd,Nat.reduceDiv,hPad] using hTail
    have hNextUpper : w%10+8+(w+exitCarry H.reverse 0)/10≤9 := by
      have hp := hPupper
      rw [hPcut] at hp
      simpa only [hGshape,phase36_scan_cons,List.headD_cons,Nat.add_zero,
        List.reverse_cons,exit_append,exitCarry,Nat.add_assoc] using hp
    obtain ⟨hb10,hwR⟩ := low_three_following_source_ten b r w (exitCarry H.reverse 0)
      hb14 hrBit hq hTrPort hWord hNextUpper
    have hSnew : S=3::10::R := by simpa only [ha3,hTshape,hb10] using hSshape
    have hLnew : L=8::r::H := by simpa only [hg8,hGshape,hwR] using hLshape
    have hKnew : K=13::A := by simpa only [Nat.reduceAdd] using hKshape
    have hHword : H=aligned R 1 1 := by simp only [H,hb10,Nat.reduceDiv]
    have hRf : exitCarry R 1=1 := by
      simpa only [hSnew,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hSf
    have hAcutNew : phase34Scan A 1 (3+exitCarry A.reverse 1)=(10::R)++[10] := by
      simpa only [hb10] using hAcut
    obtain ⟨hrCases,hrMod,hrDiv,hSumMod,hSumDiv,hPad8,hPad17,hForward⟩ :=
      terminal_bit_arithmetic r (exitCarry H.reverse 0) hrBit hq
    have hGzero : exitCarry G.reverse 0=0 := by
      simpa only [hGr,hwR] using hSumDiv
    let P1 := phase36Scan H 0 (r+exitCarry H.reverse 0)
    have hPcutZero : P=phase36Scan G 0 8 := by
      simpa only [hGzero,Nat.add_zero] using hPcut
    have hPnew : P=(8+r)::P1 := by
      simpa only [hGshape,hwR,phase36_scan_cons,Nat.add_zero,
        hrMod,hrDiv,hSumMod,P1,Nat.add_comm] using hPcutZero
    have hP1 : bounded P1 := fun x hx => hP x
      (by rw [hPnew]; exact List.mem_cons_of_mem (8+r) hx)
    have hP1f : exitCarry P1 r=0 := by
      rcases hrCases with hr0 | hr1
      · simpa only [hPnew,hr0,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hPf
      · simpa only [hPnew,hr1,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hPf
    have hP1r : r=1 → exitCarry P1.reverse 0=0 := by
      intro hr1
      have hPort : (9+exitCarry P1.reverse 0)/10=0 := by
        simpa only [hPnew,hr1,List.reverse_cons,exit_append,exitCarry,
          Nat.reduceAdd] using hPr
      exact (zero_exit_arithmetic 9 (exitCarry P1.reverse 0) hPort).2 rfl
    exact ⟨R,H,A,r,P1,hR,hH,hA,hP1,hSnew,hLnew,hKnew,rfl,hrBit,
      hHword,hRf,hAcutNew,hPnew,rfl,hP1f,hP1r⟩
  · obtain ⟨A,hKshape,hA,hAcut⟩ :=
      phase34_high_zero_complete_cut K (b::R) 8 hK (Or.inr rfl) hKr
        (by simpa only [hSshape,ha8,hTshape] using hKcut)
    have hStateA : (8+exitCarry A.reverse 1)+1=9+exitCarry A.reverse 1 := by
      simpa only [Nat.reduceAdd] using Nat.add_right_comm 8 (exitCarry A.reverse 1) 1
    have hBounds := c7_second_bounds A R 1 (8+exitCarry A.reverse 1) 9 b
      hA (by decide) hStateA hAcut
    have hb8 : 8≤b := Nat.le_of_add_le_add_right hBounds.1
    have hTrPort : (b+r)/10=0 := by
      simpa only [hTshape,List.reverse_cons,exit_append,exitCarry,r] using hTr0
    have hPad : (17+exitCarry G.reverse 0)%10=7+exitCarry G.reverse 0 :=
      (terminal_bit_arithmetic (exitCarry G.reverse 0) 0 hqG (by decide)).2.2.2.2.2.2.1
    have hPcut : P=phase36Scan G 1 (7+exitCarry G.reverse 0) := by
      simpa only [hg17,Nat.reduceAdd,Nat.reduceDiv,hPad] using hTail
    have hNextUpper : (w+1)%10+7+(w+exitCarry H.reverse 0)/10≤9 := by
      have hp := hPupper
      rw [hPcut] at hp
      simpa only [hGshape,phase36_scan_cons,List.headD_cons,List.reverse_cons,exit_append,exitCarry,
        Nat.add_assoc] using hp
    exact False.elim (high_eight_following_impossible b r w (exitCarry H.reverse 0)
      hb8 hrBit hq hTrPort hWord hNextUpper)

abbrev C7SecondTerminalTrace (Q : Nat → List Nat) (B : List Nat) : Prop :=
  C7SecondEarlierTrace Q B ∧
  ∃ P V T U S L K,
    bounded P ∧ bounded V ∧ bounded T ∧ bounded U ∧
    bounded S ∧ bounded L ∧ bounded K ∧ bounded (Q 28) ∧
    P≠[] ∧ S≠[] ∧ L≠[] ∧
    Q 31=4::5::9::9::4::7::10::14::P ∧
    Q 32=8::10::18::18::8::15::1::9::V ∧
    Q 29=10::6::5::T ∧ Q 30=0::13::10::U ∧
    exitCarry P.reverse 0=0 ∧ exitCarry P 1=0 ∧
    V=aligned P 1 0 ∧ exitCarry V.reverse 0=1 ∧
    phase32AfterSecond V 9 0=B++[16] ∧
    exitCarry T 0=1 ∧ exitCarry T.reverse 1=0 ∧ U=aligned T 0 1 ∧
    phase28Prefix (Q 28)=(10::6::5::T)++[10] ∧
    phase36Scan U 1 (exitCarry U.reverse 0)=9::9::4::7::10::14::P ∧
    T=4::5::6::6::13::S ∧ U=8::10::12::13::6::L ∧
    exitCarry S 1=1 ∧ exitCarry S.reverse 1=0 ∧ L=aligned S 1 1 ∧
    phase36Scan L 0 (6+exitCarry L.reverse 0)=14::P ∧
    exitCarry K.reverse 1=1 ∧ phase34Scan K 0 0=S++[10]
      ∧ C7SecondTerminalShape S L K P

theorem returning_phase31_c7_second_terminal_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (B : List Nat)
    (h33 : Q 33=12::9::10::18::17::14::7::11::B) :
    C7SecondTerminalTrace Q B := by
  have hKeep : C7SecondEarlierTrace Q B :=
    returning_phase31_c7_second_earlier_sources Q h B h33
  obtain ⟨hOld,P,V,T,U,S,L,K,hP,hV,hT,hU,hS,hL,hK,hD,hPne,hSne,hLne,
    h31,h32,h29,h30,hPr,hPf,hVword,hVr,hVcut,hTf,hTr,hUword,h28,hScan,
    hTshape,hUshape,hSf,hSr,hLword,hSmallScan,hKr,hKcut⟩ := hKeep
  have hNew := (c7_second_terminal_three_ten_sources S L K P
    hS hL hK hP hSf hSr hLword hKr hKcut hSmallScan hPr hPf).2.2
  exact ⟨hKeep,P,V,T,U,S,L,K,hP,hV,hT,hU,hS,hL,hK,hD,hPne,hSne,hLne,
    h31,h32,h29,h30,hPr,hPf,hVword,hVr,hVcut,hTf,hTr,hUword,h28,hScan,
    hTshape,hUshape,hSf,hSr,hLword,hSmallScan,hKr,hKcut,hNew⟩

#print axioms c7_second_terminal_three_ten_sources
#print axioms returning_phase31_c7_second_terminal_sources

end PhaseThirtyThirtyTwoSevenSecondTailSources
end UniformCapLeftTailDynamics
