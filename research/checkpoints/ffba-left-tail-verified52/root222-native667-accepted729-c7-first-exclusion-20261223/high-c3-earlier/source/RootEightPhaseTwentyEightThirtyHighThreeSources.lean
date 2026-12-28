import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoHighThreeSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightThirtyLowSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixCommonSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenSixFiveSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenSixSources
import Lean.PrivateName

/-! Same-word phase28/30 refinement below the actual high-c3 phase31
prefix. Every phase28 peel retains terminal10. A deficit cell retains
low inlet1 and following pad-plus-inlet10. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseTwentyEightPrefix
open PhaseThirtyFiveOnePullback PhaseThirtyFourThirtySixCommonSources
open PhaseTwentyEightThirtyLowSources PhaseThirtyThirtyTwoLowThreeExclusion
open PhaseThirtyThirtyTwoHighThreeSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "high3_2830_aligned_step" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightThirtyLowSources
    `UniformCapLeftTailDynamics.PhaseTwentyEightThirtyLowSources.aligned_phase30_nonterminal_step))

macro "high3_2830_three_twelve_zero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion.aligned_three_twelve_inverse))

macro "high3_2830_five_fourteen_low" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenSixFiveSources
    `UniformCapLeftTailDynamics.PhaseThirtySixThirtyEightTenThirteenSevenSixFiveSources.aligned_five_fourteen_low))

macro "high3_2830_five_fourteen_high" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenSixSources
    `UniformCapLeftTailDynamics.PhaseThirtySixThirtyEightTenThirteenSevenSixSources.aligned_five_fourteen_high))

namespace PhaseTwentyEightThirtyHighThreeSources

theorem phase34_normal_complete_step
    (G T : List Nat) (i p b y : Nat)
    (hG : bounded G) (hi : i≤1)
    (hState : p+i=b+exitCarry G.reverse 1)
    (hLow : b≤y) (hHigh : y≤b+9)
    (hMap : phase34Scan G i p=(y::T)++[10]) :
    phase34Scan G i p=(y::T)++[10] ∧
      ∃ a A, G=a::A ∧ a≤18 ∧ bounded A ∧ (a+i)/10≤1 ∧
        phase34Scan A ((a+i)/10) ((a+exitCarry A.reverse 1)%10)=T++[10] ∧
        (a+exitCarry A.reverse 1)%10+(a+i)/10=(y-b)+exitCarry A.reverse 1 := by
  refine ⟨hMap,?_⟩
  cases G with
  | nil =>
    have hBad : ([] : List Nat)=T++[10] := by
      simpa only [phase34Scan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hMap
    have hLen := congrArg List.length hBad
    simp only [List.length_append,List.length_cons,List.length_nil] at hLen
    omega
  | cons a A =>
    have ha : a≤18 := hG a List.mem_cons_self
    have hA : bounded A := fun x hx => hG x (List.mem_cons_of_mem a hx)
    have hr : exitCarry A.reverse 1≤1 :=
      exit_bound A.reverse 1 (by decide)
        (fun x hx => hA x (List.mem_reverse.mp hx))
    have hState' : p+i=b+(a+exitCarry A.reverse 1)/10 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hState
    have hPair := List.cons.inj ((phase34_scan_cons a A i p).symm.trans hMap)
    have hNext := six_exclusion_normal_cell a i (exitCarry A.reverse 1)
      p b y ha hi hr hState' hPair.1 hLow hHigh
    exact ⟨a,A,rfl,ha,hA,six_exclusion_carry_bit a i ha hi,hPair.2,hNext⟩

private theorem phase34_state_head_bounds
    (G : List Nat) (i p b : Nat) (hG : bounded G) (hi : i≤1)
    (hState : p+i=b+exitCarry G.reverse 1) :
    b≤(phase34Scan G i p).headD 0+1 ∧
      (phase34Scan G i p).headD 0≤b+10 := by
  cases G with
  | nil =>
    have hs : p+i=b+1 := by
      simpa only [List.reverse_nil,exitCarry] using hState
    have hh : (phase34Scan [] i p).headD 0=(4+i)+p := rfl
    constructor <;> rw [hh] <;> omega
  | cons a A =>
    have hr : exitCarry (a::A).reverse 1≤1 :=
      exit_bound (a::A).reverse 1 (by decide)
        (fun x hx => hG x (List.mem_reverse.mp hx))
    have hd : (a+i)%10<10 := Nat.mod_lt _ (by decide)
    have hh : (phase34Scan (a::A) i p).headD 0=(a+i)%10+p := by
      simp only [phase34_scan_cons,List.headD_cons]
    constructor <;> rw [hh] <;> omega

theorem phase34_deficit_complete_step
    (G T : List Nat) (i p b y : Nat)
    (hG : bounded G) (hi : i≤1)
    (hState : p+i=b+exitCarry G.reverse 1) (hDeficit : y+1=b)
    (hMap : phase34Scan G i p=(y::T)++[10]) :
    phase34Scan G i p=(y::T)++[10] ∧
      ∃ A, G=9::A ∧ bounded A ∧ i=1 ∧ exitCarry A.reverse 1=0 ∧
        phase34Scan A 1 9=T++[10] := by
  refine ⟨hMap,?_⟩
  cases G with
  | nil =>
    have hBad : ([] : List Nat)=T++[10] := by
      simpa only [phase34Scan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hMap
    have hLen := congrArg List.length hBad
    simp only [List.length_append,List.length_cons,List.length_nil] at hLen
    omega
  | cons a A =>
    have ha : a≤18 := hG a List.mem_cons_self
    have hA : bounded A := fun x hx => hG x (List.mem_cons_of_mem a hx)
    have hr : exitCarry A.reverse 1≤1 :=
      exit_bound A.reverse 1 (by decide)
        (fun x hx => hA x (List.mem_reverse.mp hx))
    have hs : p+i=b+(a+exitCarry A.reverse 1)/10 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hState
    have hPair := List.cons.inj ((phase34_scan_cons a A i p).symm.trans hMap)
    have hh : (a+i)%10+p=y := hPair.1
    have hs5 : (p+5-b)+i=5+(a+exitCarry A.reverse 1)/10 := by omega
    have hh4 : (a+i)%10+(p+5-b)=4 := by omega
    have hFixed := c3_high_defect_four a i (exitCarry A.reverse 1)
      (p+5-b) ha hi hr hs5 hh4
    exact ⟨A,by simp only [hFixed.1],hA,hFixed.2.1,hFixed.2.2,
      by simpa only [hFixed.1,hFixed.2.1,hFixed.2.2,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hPair.2⟩

theorem phase28_ten_six_five_complete_cut
    (D T : List Nat) (hD : bounded D)
    (hMap : phase28Prefix D=(10::6::5::T)++[10]) :
    phase28Prefix D=(10::6::5::T)++[10] ∧
      ∃ G i p, bounded G ∧ i≤1 ∧
        p+i=2+exitCarry G.reverse 1 ∧ phase34Scan G i p=T++[10] := by
  have hScan : phase34Scan D 0 (7+exitCarry D.reverse 1)=
      (10::6::5::T)++[10] := hMap
  obtain ⟨hSaved,a,A,hDshape,ha,hA,hiA,hCutA,hStateA⟩ :=
    phase34_normal_complete_step D (6::5::T) 0 (7+exitCarry D.reverse 1)
      7 10 hD (by decide) (by simp only [Nat.add_zero]) (by decide) (by decide) hScan
  have hsA : (a+exitCarry A.reverse 1)%10+(a+0)/10=
      3+exitCarry A.reverse 1 := by simpa only [Nat.reduceSub] using hStateA
  obtain ⟨hSavedA,c,C,hAshape,hc,hC,hiC,hCutC,hStateC⟩ :=
    phase34_normal_complete_step A (5::T) ((a+0)/10)
      ((a+exitCarry A.reverse 1)%10) 3 6 hA hiA hsA
      (by decide) (by decide) hCutA
  have hsC : (c+exitCarry C.reverse 1)%10+(c+(a+0)/10)/10=
      3+exitCarry C.reverse 1 := by simpa only [Nat.reduceSub] using hStateC
  obtain ⟨hSavedC,e,E,hCshape,he,hE,hiE,hCutE,hStateE⟩ :=
    phase34_normal_complete_step C T ((c+(a+0)/10)/10)
      ((c+exitCarry C.reverse 1)%10) 3 5 hC hiC hsC
      (by decide) (by decide) hCutC
  exact ⟨hMap,E,(e+(c+(a+0)/10)/10)/10,
    (e+exitCarry E.reverse 1)%10,hE,hiE,
    by simpa only [Nat.reduceSub] using hStateE,hCutE⟩

private theorem aligned_scan_normal_step
    (S R Z : List Nat) (l i p b y : Nat)
    (hS : bounded S) (hR : bounded R) (hi : i≤1) (hZ : Z≠[])
    (hWord : R=aligned S l 1)
    (hState : p+i=b+exitCarry R.reverse 0)
    (hLow : b≤y) (hHigh : y≤b+9)
    (hMap : phase36Scan R i p=y::Z) :
    ∃ a T g G, S=a::T ∧ a≤18 ∧ bounded T ∧ g≤18 ∧ bounded G ∧
      R=g::G ∧ G=aligned T ((a+l)/10) 1 ∧
      g=(a+l)%10+(a+exitCarry T.reverse 1)%10 ∧
      exitCarry T.reverse 1≤1 ∧ exitCarry G.reverse 0≤1 ∧
      Z=phase36Scan G ((g+i)/10) ((g+exitCarry G.reverse 0)%10) ∧
      (g+exitCarry G.reverse 0)%10+(g+i)/10=(y-b)+exitCarry G.reverse 0 := by
  obtain ⟨a,T,g,G,hSshape,ha,hT,hg,hG,hRshape,hGword,hgdef,hr,hq,hy,hCut⟩ :=
    high3_2830_aligned_step S R Z l i p y hS hR hi hZ hWord hMap
  have hs : p+i=b+(g+exitCarry G.reverse 0)/10 := by
    simpa only [hRshape,List.reverse_cons,exit_append,exitCarry] using hState
  exact ⟨a,T,g,G,hSshape,ha,hT,hg,hG,hRshape,hGword,hgdef,hr,hq,hCut,
    six_exclusion_normal_cell g i (exitCarry G.reverse 0) p b y
      hg hi hq hs hy.symm hLow hHigh⟩

private theorem normal_four_source_choices
    (g i r : Nat) (hg : g≤18) (hi : i≤1) (hr : r≤1)
    (hState : (g+r)%10+(g+i)/10=4+r) :
    (g=4 ∨ g=13) ∧ (g+i)/10=g/10 := by
  by_cases hLow : g<9
  · have hDiv : (g+i)/10=0 := Nat.div_eq_of_lt (by omega)
    have hMod : (g+r)%10=g+r := Nat.mod_eq_of_lt (by omega)
    rw [hMod,hDiv] at hState
    have hg4 : g=4 := by omega
    exact ⟨Or.inl hg4,by simpa only [hg4,Nat.reduceDiv] using hDiv⟩
  · by_cases hNine : g=9
    · subst g
      have hiCases : i=0 ∨ i=1 := by omega
      have hrCases : r=0 ∨ r=1 := by omega
      rcases hiCases with rfl | rfl <;> rcases hrCases with rfl | rfl <;>
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hState <;> omega
    · have hTen : 10≤g := by omega
      have hDiv : (g+i)/10=1 := by omega
      have hMod : (g+r)%10=g+r-10 := by omega
      rw [hMod,hDiv] at hState
      have hg13 : g=13 := by omega
      exact ⟨Or.inr hg13,by simpa only [hg13,Nat.reduceDiv] using hDiv⟩

private theorem aligned_three_twelve_zero_high
    (a r g : Nat) (ha : a≤18) (hr : r≤1)
    (hPort : (a+r)/10=1)
    (hHead : a%10+(a+r)%10=g) (hg : g=3 ∨ g=12) :
    (a=11 ∧ r=1 ∧ g=3) ∨ (a=16 ∧ r=0 ∧ g=12) := by
  by_cases hLow : a<10
  · have ha9 : a=9 := by omega
    have hr1 : r=1 := by omega
    subst a
    subst r
    rcases hg with rfl | rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod] at hHead <;> omega
  · have hFirst : a%10=a-10 := by omega
    have hSecond : (a+r)%10=a+r-10 := by omega
    rw [hFirst,hSecond] at hHead
    rcases hg with rfl | rfl
    · exact Or.inl ⟨by omega,by omega,rfl⟩
    · exact Or.inr ⟨by omega,by omega,rfl⟩

private theorem aligned_three_twelve_one_low
    (a r g : Nat) (ha : a≤18) (hr : r≤1)
    (hPort : (a+r)/10=0)
    (hHead : (a+1)%10+(a+r)%10=g) (hg : g=3 ∨ g=12) :
    (a=1 ∧ r=0 ∧ g=3) ∨ (a=5 ∧ r=1 ∧ g=12) := by
  have hSum : a+r<10 := by omega
  by_cases ha9 : a=9
  · have hr0 : r=0 := by omega
    subst a
    subst r
    rcases hg with rfl | rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod] at hHead <;> omega
  · have hFirst : a+1<10 := by omega
    rw [Nat.mod_eq_of_lt hFirst,Nat.mod_eq_of_lt hSum] at hHead
    rcases hg with rfl | rfl
    · exact Or.inl ⟨by omega,by omega,rfl⟩
    · exact Or.inr ⟨by omega,by omega,rfl⟩

private theorem aligned_three_twelve_one_high
    (a r g : Nat) (ha : a≤18) (hr : r≤1)
    (hPort : (a+r)/10=1)
    (hHead : (a+1)%10+(a+r)%10=g) (hg : g=3 ∨ g=12) :
    (a=11 ∧ r=0 ∧ g=3) ∨ (a=15 ∧ r=1 ∧ g=12) := by
  have hFirst : (a+1)%10=a+1-10 := by omega
  have hSecond : (a+r)%10=a+r-10 := by omega
  rw [hFirst,hSecond] at hHead
  rcases hg with rfl | rfl
  · exact Or.inl ⟨by omega,by omega,rfl⟩
  · exact Or.inr ⟨by omega,by omega,rfl⟩

private theorem aligned_four_thirteen_choices
    (a r l g : Nat) (ha : a≤18) (hr : r≤1) (hl : l=0 ∨ l=1)
    (hPort : (a+r)/10=0)
    (hHead : g=(a+l)%10+(a+r)%10) (hg : g=4 ∨ g=13) :
    (l=0 ∧ ((a=2 ∧ r=0 ∧ g=4) ∨ (a=6 ∧ r=1 ∧ g=13))) ∨
    (l=1 ∧ ((a=1 ∧ r=1 ∧ g=4) ∨ (a=6 ∧ r=0 ∧ g=13))) := by
  have hSum : a+r<10 := by omega
  rcases hl with rfl | rfl
  · have ha10 : a<10 := by omega
    have hCell : g=a+(a+r) := by
      simpa only [Nat.add_zero,Nat.mod_eq_of_lt ha10,Nat.mod_eq_of_lt hSum] using hHead
    left
    refine ⟨rfl,?_⟩
    rcases hg with rfl | rfl
    · exact Or.inl ⟨by omega,by omega,rfl⟩
    · exact Or.inr ⟨by omega,by omega,rfl⟩
  · by_cases ha9 : a=9
    · have hr0 : r=0 := by omega
      subst a
      subst r
      rcases hg with rfl | rfl <;>
        simp only [Nat.reduceAdd,Nat.reduceMod] at hHead <;> omega
    · have ha1 : a+1<10 := by omega
      have hCell : g=(a+1)+(a+r) := by
        simpa only [Nat.mod_eq_of_lt ha1,Nat.mod_eq_of_lt hSum] using hHead
      right
      refine ⟨rfl,?_⟩
      rcases hg with rfl | rfl
      · exact Or.inl ⟨by omega,by omega,rfl⟩
      · exact Or.inr ⟨by omega,by omega,rfl⟩

private theorem phase34_first_bounds
    (G T : List Nat) (i p b y : Nat) (hG : bounded G) (hi : i≤1)
    (hState : p+i=b+exitCarry G.reverse 1)
    (hMap : phase34Scan G i p=(y::T)++[10]) :
    b≤y+1 ∧ y≤b+10 := by
  have hBounds := phase34_state_head_bounds G i p b hG hi hState
  simpa only [hMap,List.cons_append,List.headD_cons] using hBounds

private theorem phase34_two_normal_bounds
    (G T : List Nat) (i p d a b c : Nat)
    (hG : bounded G) (hi : i≤1)
    (hState : p+i=d+exitCarry G.reverse 1)
    (haLow : d≤a) (haHigh : a≤d+9)
    (hbLow : a-d≤b) (hbHigh : b≤(a-d)+9)
    (hMap : phase34Scan G i p=(a::b::c::T)++[10]) :
    b-(a-d)≤c+1 ∧ c≤(b-(a-d))+10 := by
  obtain ⟨hSaved,x,A,hGshape,hx,hA,hiA,hCutA,hStateA⟩ :=
    phase34_normal_complete_step G (b::c::T) i p d a hG hi
      hState haLow haHigh hMap
  obtain ⟨hSavedA,z,C,hAshape,hz,hC,hiC,hCutC,hStateC⟩ :=
    phase34_normal_complete_step A (c::T) ((x+i)/10)
      ((x+exitCarry A.reverse 1)%10) (a-d) b hA hiA
      hStateA hbLow hbHigh hCutA
  exact phase34_first_bounds C T ((z+(x+i)/10)/10)
    ((z+exitCarry C.reverse 1)%10) (b-(a-d)) c
    hC hiC hStateC hCutC

private theorem phase28_first_three_filter
    (D T : List Nat) (a b c : Nat) (hD : bounded D)
    (hMap : phase28Prefix D=(10::6::5::a::b::c::T)++[10])
    (hRows :
      (a=4 ∧ b=0 ∧ (c=11 ∨ c=16)) ∨
      (a=4 ∧ b=5 ∧ (c=1 ∨ c=6)) ∨
      (a=8 ∧ b=10 ∧ (c=11 ∨ c=15)) ∨
      (a=8 ∧ b=15 ∧ (c=1 ∨ c=5))) :
    (a=4 ∧ b=5 ∧ c=6) ∨ (a=8 ∧ b=10 ∧ c=11) := by
  obtain ⟨hSaved,G,i,p,hG,hi,hState,hCut⟩ :=
    phase28_ten_six_five_complete_cut D (a::b::c::T) hD hMap
  rcases hRows with ⟨rfl,rfl,hc⟩ | ⟨rfl,rfl,hc⟩ |
    ⟨rfl,rfl,hc⟩ | ⟨rfl,rfl,hc⟩
  · obtain ⟨hKeep,x,A,hGshape,hx,hA,hiA,hCutA,hStateA⟩ :=
      phase34_normal_complete_step G (0::c::T) i p 2 4 hG hi
        hState (by decide) (by decide) hCut
    have hBad := (phase34_first_bounds A (c::T) ((x+i)/10)
      ((x+exitCarry A.reverse 1)%10) 2 0 hA hiA
      (by simpa only [Nat.reduceSub] using hStateA) hCutA).1
    exact False.elim ((by decide : ¬(2:Nat)≤0+1) hBad)
  · have hBound := (phase34_two_normal_bounds G T i p 2 4 5 c hG hi
      hState (by decide) (by decide) (by decide) (by decide) hCut).1
    rcases hc with hc1 | hc6
    · have hBad : (3:Nat)≤2 := by
        simpa only [hc1,Nat.reduceSub,Nat.reduceAdd] using hBound
      exact False.elim ((by decide : ¬(3:Nat)≤2) hBad)
    · exact Or.inl ⟨rfl,rfl,hc6⟩
  · have hBound := (phase34_two_normal_bounds G T i p 2 8 10 c hG hi
      hState (by decide) (by decide) (by decide) (by decide) hCut).2
    rcases hc with hc11 | hc15
    · exact Or.inr ⟨rfl,rfl,hc11⟩
    · have hBad : (15:Nat)≤14 := by
        simpa only [hc15,Nat.reduceSub,Nat.reduceAdd] using hBound
      exact False.elim ((by decide : ¬(15:Nat)≤14) hBad)
  · have hBound := (phase34_two_normal_bounds G T i p 2 8 15 c hG hi
      hState (by decide) (by decide) (by decide) (by decide) hCut).1
    rcases hc with hc1 | hc5
    · have hBad : (9:Nat)≤2 := by
        simpa only [hc1,Nat.reduceSub,Nat.reduceAdd] using hBound
      exact False.elim ((by decide : ¬(9:Nat)≤2) hBad)
    · have hBad : (9:Nat)≤6 := by
        simpa only [hc5,Nat.reduceSub,Nat.reduceAdd] using hBound
      exact False.elim ((by decide : ¬(9:Nat)≤6) hBad)

private theorem twelve_bit_mod (r : Nat) (hr : r≤1) :
    (12+r)%10=2+r := by
  have hCases : r=0 ∨ r=1 := by omega
  rcases hCases with rfl | rfl <;> decide

private theorem three_bit_mod (r : Nat) (hr : r≤1) :
    (3+r)%10=3+r := by
  exact Nat.mod_eq_of_lt
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left hr 3) (by decide))

theorem phase28_phase30_nine_nine_four_sources
    (D T U Z : List Nat) (hD : bounded D) (hT : bounded T) (hU : bounded U)
    (hZne : Z≠[])
    (hTr : exitCarry T.reverse 1=0) (hUword : U=aligned T 0 1)
    (h28 : phase28Prefix D=(10::6::5::T)++[10])
    (h30 : phase36Scan U 1 (exitCarry U.reverse 0)=9::9::4::Z) :
    phase28Prefix D=(10::6::5::T)++[10] ∧ U=aligned T 0 1 ∧
      phase36Scan U 1 (exitCarry U.reverse 0)=9::9::4::Z ∧
      ∃ C V, bounded C ∧ bounded V ∧ exitCarry C.reverse 1=0 ∧
        ((T=4::5::6::C ∧ U=8::10::12::V ∧ V=aligned C 0 1 ∧
          phase36Scan V 1 (2+exitCarry V.reverse 0)=Z) ∨
         (T=8::10::11::C ∧ U=17::1::3::V ∧ V=aligned C 1 1 ∧
          phase36Scan V 0 (3+exitCarry V.reverse 0)=Z)) := by
  refine ⟨h28,hUword,h30,?_⟩
  obtain ⟨a,T1,g,G,hTshape,ha,hT1,hg,hG,hUshape,hGword,hgdef,hr1,hq1,hCut1,hNext1⟩ :=
    aligned_scan_normal_step T U (9::4::Z) 0 1
      (exitCarry U.reverse 0) 1 9 hT hU (by decide)
      (List.cons_ne_nil 9 (4::Z)) hUword (Nat.add_comm _ 1)
      (by decide) (by decide) h30
  have hEight := c3_32_normal_choices g 1 (exitCarry G.reverse 0) 8
    hg (by decide) hq1 (Or.inr (Or.inr rfl))
    (by simpa only [Nat.reduceSub] using hNext1)
  have hPortA : (a+exitCarry T1.reverse 1)/10=0 := by
    simpa only [hTshape,List.reverse_cons,exit_append,exitCarry] using hTr
  have hFirst :
      (a=4 ∧ g=8 ∧ exitCarry T1.reverse 1=0) ∨
      (a=8 ∧ g=17 ∧ exitCarry T1.reverse 1=1) := by
    rcases hEight.1 with hg8 | hg17
    · have hx := c3_32_eight_zero a (exitCarry T1.reverse 1) hr1 hPortA
        (by simpa only [hg8,Nat.add_zero] using hgdef.symm)
      exact Or.inl ⟨hx.1,hg8,hx.2⟩
    · have hx := c3_32_seventeen_zero a (exitCarry T1.reverse 1) hr1 hPortA
        (by simpa only [hg17,Nat.add_zero] using hgdef.symm)
      exact Or.inr ⟨hx.1,hg17,hx.2⟩
  have hAdiv : (a+0)/10=0 := by
    rcases hFirst with h4 | h8
    · simp only [h4.1,Nat.reduceAdd,Nat.reduceDiv]
    · simp only [h8.1,Nat.reduceAdd,Nat.reduceDiv]
  have hGaligned : G=aligned T1 0 1 := by simpa only [hAdiv] using hGword
  have hgInlet : g/10≤1 := by
    simpa only [Nat.add_zero] using six_exclusion_carry_bit g 0 hg (by decide)
  have hScan1 : phase36Scan G (g/10) ((g+exitCarry G.reverse 0)%10)=
      9::4::Z := by simpa only [hEight.2] using hCut1.symm
  have hState1 : (g+exitCarry G.reverse 0)%10+g/10=
      8+exitCarry G.reverse 0 := by
    simpa only [hEight.2,Nat.reduceSub] using hNext1
  obtain ⟨b,T2,k,K,hT1shape,hb,hT2,hk,hK,hGshape,hKword,hkdef,hr2,hq2,hCut2,hNext2⟩ :=
    aligned_scan_normal_step T1 G (4::Z) 0 (g/10)
      ((g+exitCarry G.reverse 0)%10) 8 9 hT1 hG hgInlet
      (List.cons_ne_nil 4 (Z)) hGaligned hState1
      (by decide) (by decide) hScan1
  have hOne := c3_32_odd_choices k (g/10) (exitCarry K.reverse 0) 1
    hk hgInlet hq2 (Or.inl rfl)
    (by simpa only [Nat.reduceSub] using hNext2)
  have hPortB : (b+exitCarry T2.reverse 1)/10=exitCarry T1.reverse 1 := by
    simp only [hT1shape,List.reverse_cons,exit_append,exitCarry]
  have hTwo :
      (a=4 ∧ g=8 ∧
        ((b=0 ∧ exitCarry T2.reverse 1=1 ∧ k=1) ∨
         (b=5 ∧ exitCarry T2.reverse 1=0 ∧ k=10))) ∨
      (a=8 ∧ g=17 ∧
        ((b=10 ∧ exitCarry T2.reverse 1=1 ∧ k=1) ∨
         (b=15 ∧ exitCarry T2.reverse 1=0 ∧ k=10))) := by
    rcases hFirst with ⟨ha4,hg8,hr0⟩ | ⟨ha8,hg17,hr1⟩
    · exact Or.inl ⟨ha4,hg8,c3_32_one_low b (exitCarry T2.reverse 1) k hr2
        (hPortB.trans hr0) (by simpa only [Nat.add_zero] using hkdef.symm)
        (by simpa only [Nat.reduceAdd] using hOne.1)⟩
    · exact Or.inr ⟨ha8,hg17,c3_32_one_high b (exitCarry T2.reverse 1) k hb hr2
        (hPortB.trans hr1) (by simpa only [Nat.add_zero] using hkdef.symm)
        (by simpa only [Nat.reduceAdd] using hOne.1)⟩
  have hKaligned : K=aligned T2 (b/10) 1 := by
    simpa only [Nat.add_zero] using hKword
  have hkInlet : k/10≤1 := by
    simpa only [Nat.add_zero] using six_exclusion_carry_bit k 0 hk (by decide)
  have hScan2 : phase36Scan K (k/10) ((k+exitCarry K.reverse 0)%10)=
      4::Z := by simpa only [hOne.2] using hCut2.symm
  have hState2 : (k+exitCarry K.reverse 0)%10+k/10=
      1+exitCarry K.reverse 0 := by
    simpa only [hOne.2,Nat.reduceSub] using hNext2
  obtain ⟨c,C,z,V,hT2shape,hc,hC,hz,hV,hKshape,hVword,hzdef,hr3,hq3,hCut3,hNext3⟩ :=
    aligned_scan_normal_step T2 K (Z) (b/10) (k/10)
      ((k+exitCarry K.reverse 0)%10) 1 4 hT2 hK hkInlet
      hZne hKaligned hState2
      (by decide) (by decide) hScan2
  have hThree := c3_32_normal_choices z (k/10) (exitCarry V.reverse 0) 3
    hz hkInlet hq3 (Or.inl rfl)
    (by simpa only [Nat.reduceSub] using hNext3)
  have hPortC : (c+exitCarry C.reverse 1)/10=exitCarry T2.reverse 1 := by
    simp only [hT2shape,List.reverse_cons,exit_append,exitCarry]
  have h28Full : phase28Prefix D=(10::6::5::a::b::c::C)++[10] := by
    simpa only [hTshape,hT1shape,hT2shape] using h28
  rcases hTwo with ⟨ha4,hg8,hLow⟩ | ⟨ha8,hg17,hHigh⟩
  · rcases hLow with ⟨hb0,hr2One,hk1⟩ | ⟨hb5,hr2Zero,hk10⟩
    · have hCells := aligned_three_twelve_zero_high c (exitCarry C.reverse 1) z
        hc hr3 (hPortC.trans hr2One)
        (by simpa only [hb0,Nat.reduceDiv,Nat.add_zero] using hzdef.symm)
        (by simpa only [Nat.reduceAdd] using hThree.1)
      rcases hCells with ⟨hc11,hrC1,hz3⟩ | ⟨hc16,hrC0,hz12⟩
      ·
        have hBad := phase28_first_three_filter D C 4 0 11 hD
          (by simpa only [ha4,hb0,hc11] using h28Full)
          (Or.inl ⟨rfl,rfl,Or.inl rfl⟩)
        exact False.elim ((by decide : ¬((((4:Nat)=4) ∧ 0=5 ∧ 11=6) ∨
          ((4:Nat)=8 ∧ 0=10 ∧ 11=11))) hBad)
      ·
        have hBad := phase28_first_three_filter D C 4 0 16 hD
          (by simpa only [ha4,hb0,hc16] using h28Full)
          (Or.inl ⟨rfl,rfl,Or.inr rfl⟩)
        exact False.elim ((by decide : ¬((((4:Nat)=4) ∧ 0=5 ∧ 16=6) ∨
          ((4:Nat)=8 ∧ 0=10 ∧ 16=11))) hBad)
    · have hCells := high3_2830_three_twelve_zero c (exitCarry C.reverse 1) z
        hr3 (hPortC.trans hr2Zero)
        (by simpa only [hb5,Nat.reduceDiv,Nat.add_zero] using hzdef.symm)
        (by simpa only [Nat.reduceAdd] using hThree.1)
      rcases hCells with ⟨hc1,hrC1,hz3⟩ | ⟨hc6,hrC0,hz12⟩
      ·
        have hBad := phase28_first_three_filter D C 4 5 1 hD
          (by simpa only [ha4,hb5,hc1] using h28Full)
          (Or.inr (Or.inl ⟨rfl,rfl,Or.inl rfl⟩))
        exact False.elim ((by decide : ¬((((4:Nat)=4) ∧ 5=5 ∧ 1=6) ∨
          ((4:Nat)=8 ∧ 5=10 ∧ 1=11))) hBad)
      · refine ⟨C,V,hC,hV,hrC0,Or.inl ⟨?_,?_,?_,?_⟩⟩
        · simpa only [hT1shape,hT2shape,ha4,hb5,hc6] using hTshape
        · simpa only [hGshape,hKshape,hg8,hk10,hz12] using hUshape
        · simpa only [hc6,hb5,Nat.reduceDiv,Nat.reduceAdd] using hVword
        · simpa only [hz12,hk10,Nat.reduceDiv,Nat.reduceAdd,
            twelve_bit_mod (exitCarry V.reverse 0) hq3] using hCut3.symm
  · rcases hHigh with ⟨hb10,hr2One,hk1⟩ | ⟨hb15,hr2Zero,hk10⟩
    · have hCells := aligned_three_twelve_one_high c (exitCarry C.reverse 1) z
        hc hr3 (hPortC.trans hr2One)
        (by simpa only [hb10,Nat.reduceDiv] using hzdef.symm)
        (by simpa only [Nat.reduceAdd] using hThree.1)
      rcases hCells with ⟨hc11,hrC0,hz3⟩ | ⟨hc15,hrC1,hz12⟩
      · refine ⟨C,V,hC,hV,hrC0,Or.inr ⟨?_,?_,?_,?_⟩⟩
        · simpa only [hT1shape,hT2shape,ha8,hb10,hc11] using hTshape
        · simpa only [hGshape,hKshape,hg17,hk1,hz3] using hUshape
        · simpa only [hc11,hb10,Nat.reduceDiv,Nat.reduceAdd] using hVword
        · simpa only [hz3,hk1,Nat.reduceDiv,Nat.reduceAdd,
            three_bit_mod (exitCarry V.reverse 0) hq3] using hCut3.symm
      ·
        have hBad := phase28_first_three_filter D C 8 10 15 hD
          (by simpa only [ha8,hb10,hc15] using h28Full)
          (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,Or.inr rfl⟩)))
        exact False.elim ((by decide : ¬((((8:Nat)=4) ∧ 10=5 ∧ 15=6) ∨
          ((8:Nat)=8 ∧ 10=10 ∧ 15=11))) hBad)
    · have hCells := aligned_three_twelve_one_low c (exitCarry C.reverse 1) z
        hc hr3 (hPortC.trans hr2Zero)
        (by simpa only [hb15,Nat.reduceDiv] using hzdef.symm)
        (by simpa only [Nat.reduceAdd] using hThree.1)
      rcases hCells with ⟨hc1,hrC0,hz3⟩ | ⟨hc5,hrC1,hz12⟩
      ·
        have hBad := phase28_first_three_filter D C 8 15 1 hD
          (by simpa only [ha8,hb15,hc1] using h28Full)
          (Or.inr (Or.inr (Or.inr (⟨rfl,rfl,Or.inl rfl⟩))))
        exact False.elim ((by decide : ¬((((8:Nat)=4) ∧ 15=5 ∧ 1=6) ∨
          ((8:Nat)=8 ∧ 15=10 ∧ 1=11))) hBad)
      ·
        have hBad := phase28_first_three_filter D C 8 15 5 hD
          (by simpa only [ha8,hb15,hc5] using h28Full)
          (Or.inr (Or.inr (Or.inr (⟨rfl,rfl,Or.inr rfl⟩))))
        exact False.elim ((by decide : ¬((((8:Nat)=4) ∧ 15=5 ∧ 5=6) ∨
          ((8:Nat)=8 ∧ 15=10 ∧ 5=11))) hBad)

theorem phase28_phase30_high_three_two_prefixes
    (D T U P : List Nat) (hD : bounded D) (hT : bounded T) (hU : bounded U)
    (hTr : exitCarry T.reverse 1=0) (hUword : U=aligned T 0 1)
    (h28 : phase28Prefix D=(10::6::5::T)++[10])
    (h30 : phase36Scan U 1 (exitCarry U.reverse 0)=9::9::4::7::9::P) :
    phase28Prefix D=(10::6::5::T)++[10] ∧ U=aligned T 0 1 ∧
      phase36Scan U 1 (exitCarry U.reverse 0)=9::9::4::7::9::P ∧
      ∃ C V, bounded C ∧ bounded V ∧ exitCarry C.reverse 1=0 ∧
        ((T=4::5::6::C ∧ U=8::10::12::V ∧ V=aligned C 0 1 ∧
          phase36Scan V 1 (2+exitCarry V.reverse 0)=7::9::P) ∨
         (T=8::10::11::C ∧ U=17::1::3::V ∧ V=aligned C 1 1 ∧
          phase36Scan V 0 (3+exitCarry V.reverse 0)=7::9::P)) := by
  exact phase28_phase30_nine_nine_four_sources D T U (7::9::P) hD hT hU
    (List.cons_ne_nil 7 (9::P)) hTr hUword h28 h30

private theorem phase34_three_normal_cut
    (G T : List Nat) (i p d a b c : Nat)
    (hG : bounded G) (hi : i≤1)
    (hState : p+i=d+exitCarry G.reverse 1)
    (haLow : d≤a) (haHigh : a≤d+9)
    (hbLow : a-d≤b) (hbHigh : b≤(a-d)+9)
    (hcLow : b-(a-d)≤c) (hcHigh : c≤(b-(a-d))+9)
    (hMap : phase34Scan G i p=(a::b::c::T)++[10]) :
    ∃ H j q, bounded H ∧ j≤1 ∧
      q+j=(c-(b-(a-d)))+exitCarry H.reverse 1 ∧
      phase34Scan H j q=T++[10] := by
  obtain ⟨hSaved,x,A,hGshape,hx,hA,hiA,hCutA,hStateA⟩ :=
    phase34_normal_complete_step G (b::c::T) i p d a hG hi
      hState haLow haHigh hMap
  obtain ⟨hSavedA,z,C,hAshape,hz,hC,hiC,hCutC,hStateC⟩ :=
    phase34_normal_complete_step A (c::T) ((x+i)/10)
      ((x+exitCarry A.reverse 1)%10) (a-d) b hA hiA
      hStateA hbLow hbHigh hCutA
  obtain ⟨hSavedC,e,H,hCshape,he,hH,hiH,hCutH,hStateH⟩ :=
    phase34_normal_complete_step C T ((z+(x+i)/10)/10)
      ((z+exitCarry C.reverse 1)%10) (b-(a-d)) c hC hiC
      hStateC hcLow hcHigh hCutC
  exact ⟨H,(e+(z+(x+i)/10)/10)/10,(e+exitCarry H.reverse 1)%10,
    hH,hiH,hStateH,hCutH⟩

private theorem phase34_deficit_following_lower
    (G T : List Nat) (i p b y z : Nat)
    (hG : bounded G) (hi : i≤1)
    (hState : p+i=b+exitCarry G.reverse 1) (hDeficit : y+1=b)
    (hMap : phase34Scan G i p=(y::z::T)++[10]) :
    9≤z := by
  obtain ⟨hSaved,A,hGshape,hA,hInlet,hAr,hCut⟩ :=
    phase34_deficit_complete_step G (z::T) i p b y hG hi hState hDeficit hMap
  have hStateA : 9+1=10+exitCarry A.reverse 1 := by rw [hAr]
  have hBound := (phase34_first_bounds A T 1 9 10 z hA
    (by decide) hStateA hCut).1
  exact Nat.le_of_succ_le_succ hBound

private theorem phase30_seven_nine_aligned_pair
    (C V P : List Nat) (l i p : Nat)
    (hC : bounded C) (hV : bounded V) (hPne : P≠[])
    (hl : l=0 ∨ l=1) (hi : i≤1)
    (hCr : exitCarry C.reverse 1=0) (hVword : V=aligned C l 1)
    (hState : p+i=3+exitCarry V.reverse 0)
    (hMap : phase36Scan V i p=7::9::P) :
    ∃ a d S L g k, bounded S ∧ bounded L ∧
      C=a::d::S ∧ V=g::k::L ∧ L=aligned S (d/10) 1 ∧
      P=phase36Scan L (k/10) ((k+exitCarry L.reverse 0)%10) ∧
      ((l=0 ∧
        ((a=2 ∧ g=4 ∧
          ((d=2 ∧ exitCarry S.reverse 1=1 ∧ k=5) ∨
           (d=7 ∧ exitCarry S.reverse 1=0 ∧ k=14))) ∨
         (a=6 ∧ g=13 ∧
          ((d=12 ∧ exitCarry S.reverse 1=1 ∧ k=5) ∨
           (d=17 ∧ exitCarry S.reverse 1=0 ∧ k=14))))) ∨
       (l=1 ∧
        ((a=1 ∧ g=4 ∧
          ((d=12 ∧ exitCarry S.reverse 1=1 ∧ k=5) ∨
           (d=17 ∧ exitCarry S.reverse 1=0 ∧ k=14))) ∨
         (a=6 ∧ g=13 ∧
          ((d=2 ∧ exitCarry S.reverse 1=1 ∧ k=5) ∨
           (d=7 ∧ exitCarry S.reverse 1=0 ∧ k=14)))))) := by
  obtain ⟨a,A,g,G,hCshape,ha,hA,hg,hG,hVshape,hGword,hgdef,hr,hq,hCut,hNext⟩ :=
    aligned_scan_normal_step C V (9::P) l i p 3 7 hC hV hi
      (List.cons_ne_nil 9 P) hVword hState (by decide) (by decide) hMap
  have hFour := normal_four_source_choices g i (exitCarry G.reverse 0)
    hg hi hq (by simpa only [Nat.reduceSub] using hNext)
  have hPortA : (a+exitCarry A.reverse 1)/10=0 := by
    simpa only [hCshape,List.reverse_cons,exit_append,exitCarry] using hCr
  have hFirst := aligned_four_thirteen_choices a (exitCarry A.reverse 1) l g
    ha hr hl hPortA hgdef hFour.1
  have hInletA : (a+l)/10=0 := by
    rcases hFirst with ⟨hl0,hRows⟩ | ⟨hl1,hRows⟩
    · rcases hRows with h2 | h6
      · simp only [h2.1,hl0,Nat.reduceAdd,Nat.reduceDiv]
      · simp only [h6.1,hl0,Nat.reduceAdd,Nat.reduceDiv]
    · rcases hRows with h1 | h6
      · simp only [h1.1,hl1,Nat.reduceAdd,Nat.reduceDiv]
      · simp only [h6.1,hl1,Nat.reduceAdd,Nat.reduceDiv]
  have hGaligned : G=aligned A 0 1 := by simpa only [hInletA] using hGword
  have hgInlet : g/10≤1 := by
    simpa only [Nat.add_zero] using six_exclusion_carry_bit g 0 hg (by decide)
  have hScanG : phase36Scan G (g/10) ((g+exitCarry G.reverse 0)%10)=9::P := by
    simpa only [hFour.2] using hCut.symm
  have hStateG : (g+exitCarry G.reverse 0)%10+g/10=
      4+exitCarry G.reverse 0 := by
    simpa only [hFour.2,Nat.reduceSub] using hNext
  obtain ⟨d,S,k,L,hAshape,hd,hS,hk,hL,hGshape,hLword,hkdef,hrS,hqL,hTail,hNextL⟩ :=
    aligned_scan_normal_step A G P 0 (g/10) ((g+exitCarry G.reverse 0)%10)
      4 9 hA hG hgInlet hPne hGaligned hStateG
      (by decide) (by decide) hScanG
  have hFive := c3_32_odd_choices k (g/10) (exitCarry L.reverse 0) 5
    hk hgInlet hqL (Or.inr (Or.inr (Or.inl rfl)))
    (by simpa only [Nat.reduceSub] using hNextL)
  have hPortD : (d+exitCarry S.reverse 1)/10=exitCarry A.reverse 1 := by
    simp only [hAshape,List.reverse_cons,exit_append,exitCarry]
  refine ⟨a,d,S,L,g,k,hS,hL,?_,?_,?_,?_,?_⟩
  · simpa only [hAshape] using hCshape
  · simpa only [hGshape] using hVshape
  · simpa only [Nat.add_zero] using hLword
  · simpa only [hFive.2] using hTail
  · rcases hFirst with ⟨hl0,hRows⟩ | ⟨hl1,hRows⟩
    · left
      refine ⟨hl0,?_⟩
      rcases hRows with ⟨ha2,hr0,hg4⟩ | ⟨ha6,hr1,hg13⟩
      · exact Or.inl ⟨ha2,hg4,
          high3_2830_five_fourteen_low d (exitCarry S.reverse 1) k hd hrS
            (hPortD.trans hr0) (by simpa only [Nat.add_zero] using hkdef.symm)
            (by simpa only [Nat.reduceAdd] using hFive.1)⟩
      · exact Or.inr ⟨ha6,hg13,
          high3_2830_five_fourteen_high d (exitCarry S.reverse 1) k hd hrS
            (hPortD.trans hr1) (by simpa only [Nat.add_zero] using hkdef.symm)
            (by simpa only [Nat.reduceAdd] using hFive.1)⟩
    · right
      refine ⟨hl1,?_⟩
      rcases hRows with ⟨ha1,hr1,hg4⟩ | ⟨ha6,hr0,hg13⟩
      · exact Or.inl ⟨ha1,hg4,
          high3_2830_five_fourteen_high d (exitCarry S.reverse 1) k hd hrS
            (hPortD.trans hr1) (by simpa only [Nat.add_zero] using hkdef.symm)
            (by simpa only [Nat.reduceAdd] using hFive.1)⟩
      · exact Or.inr ⟨ha6,hg13,
          high3_2830_five_fourteen_low d (exitCarry S.reverse 1) k hd hrS
            (hPortD.trans hr0) (by simpa only [Nat.add_zero] using hkdef.symm)
            (by simpa only [Nat.reduceAdd] using hFive.1)⟩

private theorem five_bit_mod (r : Nat) (hr : r≤1) :
    (5+r)%10=5+r := by
  exact Nat.mod_eq_of_lt
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left hr 5) (by decide))

theorem phase28_phase30_high_three_complete_sources
    (D T U P : List Nat) (hD : bounded D) (hT : bounded T) (hU : bounded U)
    (hPne : P≠[]) (hTr : exitCarry T.reverse 1=0)
    (hUword : U=aligned T 0 1)
    (h28 : phase28Prefix D=(10::6::5::T)++[10])
    (h30 : phase36Scan U 1 (exitCarry U.reverse 0)=9::9::4::7::9::P) :
    phase28Prefix D=(10::6::5::T)++[10] ∧ U=aligned T 0 1 ∧
      phase36Scan U 1 (exitCarry U.reverse 0)=9::9::4::7::9::P ∧
      ∃ S L J i p, bounded S ∧ bounded L ∧ bounded J ∧ i≤1 ∧
        T=4::5::6::6::12::S ∧ U=8::10::12::13::5::L ∧
        exitCarry S.reverse 1=1 ∧ L=aligned S 1 1 ∧
        phase36Scan L 0 (5+exitCarry L.reverse 0)=P ∧
        p+i=9+exitCarry J.reverse 1 ∧ phase34Scan J i p=S++[10] := by
  obtain ⟨h28Saved,hWordSaved,h30Saved,C,V,hC,hV,hCr,hCases⟩ :=
    phase28_phase30_high_three_two_prefixes D T U P hD hT hU hTr hUword h28 h30
  refine ⟨h28,hUword,h30,?_⟩
  rcases hCases with ⟨hTshape,hUshape,hVword,hScan⟩ |
    ⟨hTshape,hUshape,hVword,hScan⟩
  · obtain ⟨a,d,S,L,g,k,hS,hL,hCshape,hVshape,hLword,hPscan,hTailRows⟩ :=
      phase30_seven_nine_aligned_pair C V P 0 1 (2+exitCarry V.reverse 0)
        hC hV hPne (Or.inl rfl) (by decide) hCr hVword
        (by simpa only [Nat.reduceAdd] using Nat.add_right_comm 2 (exitCarry V.reverse 0) 1) hScan
    have hRows :
        (a=2 ∧ g=4 ∧
          ((d=2 ∧ exitCarry S.reverse 1=1 ∧ k=5) ∨
           (d=7 ∧ exitCarry S.reverse 1=0 ∧ k=14))) ∨
        (a=6 ∧ g=13 ∧
          ((d=12 ∧ exitCarry S.reverse 1=1 ∧ k=5) ∨
           (d=17 ∧ exitCarry S.reverse 1=0 ∧ k=14))) := by
      rcases hTailRows with ⟨h0,hR⟩ | ⟨h1,hR⟩
      · exact hR
      · exact False.elim ((by decide : (0:Nat)≠1) h1)
    have h28Full : phase28Prefix D=(10::6::5::4::5::6::a::d::S)++[10] := by
      simpa only [hTshape,hCshape] using h28
    obtain ⟨h28Keep,G,j,q,hG,hj,hStateG,hCutG⟩ :=
      phase28_ten_six_five_complete_cut D (4::5::6::a::d::S) hD h28Full
    obtain ⟨J,i,p,hJ,hi,hStateJ,hCutJ⟩ :=
      phase34_three_normal_cut G (a::d::S) j q 2 4 5 6 hG hj hStateG
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) hCutG
    have hsJ : p+i=3+exitCarry J.reverse 1 := by
      simpa only [Nat.reduceSub] using hStateJ
    rcases hRows with ⟨ha2,hg4,hDrows⟩ | ⟨ha6,hg13,hDrows⟩
    · have hLower := phase34_deficit_following_lower J S i p 3 2 d
        hJ hi hsJ (by decide) (by simpa only [ha2] using hCutJ)
      rcases hDrows with ⟨hd2,hrS,hk5⟩ | ⟨hd7,hrS,hk14⟩
      · have hBad : (9:Nat)≤2 := by simpa only [hd2] using hLower
        exact False.elim ((by decide : ¬(9:Nat)≤2) hBad)
      · have hBad : (9:Nat)≤7 := by simpa only [hd7] using hLower
        exact False.elim ((by decide : ¬(9:Nat)≤7) hBad)
    · obtain ⟨hKeepJ,x,A,hJshape,hx,hA,hiA,hCutA,hStateA⟩ :=
        phase34_normal_complete_step J (d::S) i p 3 6 hJ hi hsJ
          (by decide) (by decide) (by simpa only [ha6] using hCutJ)
      have hsA : (x+exitCarry A.reverse 1)%10+(x+i)/10=
          3+exitCarry A.reverse 1 := by simpa only [Nat.reduceSub] using hStateA
      have hUpper := (phase34_first_bounds A S ((x+i)/10)
        ((x+exitCarry A.reverse 1)%10) 3 d hA hiA hsA hCutA).2
      rcases hDrows with ⟨hd12,hrS,hk5⟩ | ⟨hd17,hrS,hk14⟩
      · obtain ⟨hKeepA,z,K,hAshape,hz,hK,hiK,hCutK,hStateK⟩ :=
          phase34_normal_complete_step A S ((x+i)/10)
            ((x+exitCarry A.reverse 1)%10) 3 12 hA hiA hsA
            (by decide) (by decide) (by simpa only [hd12] using hCutA)
        have hrL : exitCarry L.reverse 0≤1 :=
          exit_bound L.reverse 0 (by decide)
            (fun y hy => hL y (List.mem_reverse.mp hy))
        refine ⟨S,L,K,(z+(x+i)/10)/10,(z+exitCarry K.reverse 1)%10,
          hS,hL,hK,hiK,?_,?_,hrS,?_,?_,?_,hCutK⟩
        · simpa only [hCshape,ha6,hd12] using hTshape
        · simpa only [hVshape,hg13,hk5] using hUshape
        · simpa only [hd12,Nat.reduceDiv] using hLword
        · simpa only [hk5,Nat.reduceDiv,five_bit_mod (exitCarry L.reverse 0) hrL]
            using hPscan.symm
        · simpa only [Nat.reduceSub] using hStateK
      · have hBad : (17:Nat)≤13 := by
          simpa only [hd17,Nat.reduceAdd] using hUpper
        exact False.elim ((by decide : ¬(17:Nat)≤13) hBad)
  · obtain ⟨a,d,S,L,g,k,hS,hL,hCshape,hVshape,hLword,hPscan,hTailRows⟩ :=
      phase30_seven_nine_aligned_pair C V P 1 0 (3+exitCarry V.reverse 0)
        hC hV hPne (Or.inr rfl) (by decide) hCr hVword
        (by simp only [Nat.add_zero]) hScan
    have hRows :
        (a=1 ∧ g=4 ∧
          ((d=12 ∧ exitCarry S.reverse 1=1 ∧ k=5) ∨
           (d=17 ∧ exitCarry S.reverse 1=0 ∧ k=14))) ∨
        (a=6 ∧ g=13 ∧
          ((d=2 ∧ exitCarry S.reverse 1=1 ∧ k=5) ∨
           (d=7 ∧ exitCarry S.reverse 1=0 ∧ k=14))) := by
      rcases hTailRows with ⟨h0,hR⟩ | ⟨h1,hR⟩
      · exact False.elim ((by decide : (1:Nat)≠0) h0)
      · exact hR
    have h28Full : phase28Prefix D=(10::6::5::8::10::11::a::d::S)++[10] := by
      simpa only [hTshape,hCshape] using h28
    obtain ⟨h28Keep,G,j,q,hG,hj,hStateG,hCutG⟩ :=
      phase28_ten_six_five_complete_cut D (8::10::11::a::d::S) hD h28Full
    obtain ⟨J,i,p,hJ,hi,hStateJ,hCutJ⟩ :=
      phase34_three_normal_cut G (a::d::S) j q 2 8 10 11 hG hj hStateG
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) hCutG
    have hsJ : p+i=7+exitCarry J.reverse 1 := by
      simpa only [Nat.reduceSub] using hStateJ
    rcases hRows with ⟨ha1,hg4,hDrows⟩ | ⟨ha6,hg13,hDrows⟩
    · have hLower := (phase34_first_bounds J (d::S) i p 7 a hJ hi hsJ hCutJ).1
      have hBad : (7:Nat)≤2 := by
        simpa only [ha1,Nat.reduceAdd] using hLower
      exact False.elim ((by decide : ¬(7:Nat)≤2) hBad)
    · have hLower := phase34_deficit_following_lower J S i p 7 6 d
        hJ hi hsJ (by decide) (by simpa only [ha6] using hCutJ)
      rcases hDrows with ⟨hd2,hrS,hk5⟩ | ⟨hd7,hrS,hk14⟩
      · have hBad : (9:Nat)≤2 := by simpa only [hd2] using hLower
        exact False.elim ((by decide : ¬(9:Nat)≤2) hBad)
      · have hBad : (9:Nat)≤7 := by simpa only [hd7] using hLower
        exact False.elim ((by decide : ¬(9:Nat)≤7) hBad)

#print axioms phase34_normal_complete_step
#print axioms phase34_deficit_complete_step
#print axioms phase28_ten_six_five_complete_cut
#print axioms phase28_phase30_nine_nine_four_sources
#print axioms phase28_phase30_high_three_two_prefixes
#print axioms phase28_phase30_high_three_complete_sources

end PhaseTwentyEightThirtyHighThreeSources
end UniformCapLeftTailDynamics
