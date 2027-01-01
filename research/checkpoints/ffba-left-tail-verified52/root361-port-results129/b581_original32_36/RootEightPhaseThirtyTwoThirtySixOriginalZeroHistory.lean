import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoThirtySixOriginalZeroPullback
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightOriginalZeroHistory
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveCoupledTrace

/-! Original32/34/36 are extracted from the retained complete history.
No source-arrival or free realization premise is added. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyTwoPrefix PhaseEighteenPrefix
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseThirtyThreeTwelveSources PhaseThirtyThreeTwelvePreimage
open PhaseThirtyThreeTwelveCoupledTrace
open PhaseThirtySixThirtyEightOriginalZeroPullback
open PhaseThirtySixThirtyEightOriginalZeroHistory
open PhaseThirtyTwoThirtySixOriginalZeroPullback
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace PhaseThirtyTwoThirtySixOriginalZeroHistory

private theorem source_nine (b r u s q : Nat)
    (h : SourceRows b r u s q) (hb : b=9) :
    r=1 ∧ u=0 ∧ s=5 ∧ q=0 := by
  rcases h with ⟨hb9,hr1,hu0,hs5,hq0⟩|⟨hb10,hr0,hu1,hs6,hq0⟩|⟨hb14,hr1,hu10,hs6,hq1⟩
  · exact ⟨hr1,hu0,hs5,hq0⟩
  · have hf : (9:Nat)=10 := hb.symm.trans hb10
    exact Nat.noConfusion hf
  · have hf : (9:Nat)=14 := hb.symm.trans hb14
    exact Nat.noConfusion hf

private theorem six_source_reverse (r : Nat) (h : 6=2*5+r-4) : r=0 := by omega
private theorem zero_padding (q : Nat) (hq : q≤1) : q%10=q :=
  Nat.mod_eq_of_lt (by omega)
private theorem ten_padding (q : Nat) (hq : q≤1) : (10+q)%10=q := by
  have hqs : q=0 ∨ q=1 := by omega
  rcases hqs with rfl|rfl
  all_goals decide
private theorem state_four_padding (q : Nat) : 3+q+1=4+q := by omega

structure OriginalZeroThirtyTwoThirtySixData
    (Q : Nat → List Nat) (C X : List Nat) : Prop where
  earlier : OriginalZeroThirtySixThirtyEightData Q C X
  joint :
    ∃ (K J S Z D V E : List Nat) (k c f : Nat),
      Q 33=12::9::K ∧ K=(Q 33).tail.tail ∧
      Q 35=7::5::J ∧ J=(Q 35).tail.tail ∧ Q 37=8::6::S ∧
      OriginalThirtySixThirtyEightCut S Z k c D ∧
      bounded K ∧ bounded J ∧ bounded (aligned K 1 1) ∧ bounded (aligned J 0 1) ∧
      exitCarry K.reverse 1=1 ∧ exitCarry K 1=1 ∧
      exitCarry J.reverse 1=0 ∧ exitCarry J 0=1 ∧
      Terminal16State (K++[16,16]) 1 ∧ Terminal16State (J++[10,13]) 0 ∧
      paddedScan (Q 32) 1 0 (3+exitCarry (Q 32).reverse 0) 8=Q 33++[16] ∧
      OriginalThirtyTwoThirtySixCut K J D c f V E

theorem original_k7_zero_joint32_36_rows
    (Q : Nat → List Nat) (C X : List Nat)
    (h : OriginalZeroThirtySixThirtyEightData Q C X) :
    OriginalZeroThirtyTwoThirtySixData Q C X := by
  obtain ⟨S,A39,C41,U,T,Z,D,d,b40,k,c,h37,hSCanon,hS,hSr,hSf,
    hFull36,hSState,h39,hA39,h38,h41,hC41,h43,hCut38,hCut40,hCut42⟩ := h.joint
  have h37Six : (Q 37).tail.headD 0=6 := by
    simp only [h37,List.tail_cons,List.headD_cons]
  obtain ⟨h33head,h31,h37trace,h40trace,h41trace,h46trace,h46inner,
    hPreimage,hTerminal,hLate,hCoupled⟩ := h.complete_head12
  have h33Nine : (Q 33).tail.headD 0=9 := by
    rcases hCoupled with ⟨h9,_,_,_,_⟩|⟨_,_,h89,_,_⟩
    · exact h9
    · rcases h89 with h8|h9
      · exact Nat.noConfusion (h37Six.symm.trans h8)
      · exact Nat.noConfusion (h37Six.symm.trans h9)
  obtain ⟨T33,h33word,hT33,hT33r,hT33f,hSources,hRemainingPreimage⟩ := hPreimage
  obtain ⟨b,K,u,L,s,J,V37,hTword,hK,hKne,hLword,hL,h34word,h35word,
    hJ,hJne,hSourceRows,hKf,hJf,h36word,h37word,hV37,hV37ne,hV37tailne,
    hV37head,hV37lo,hV37hi,hV37r,hV37nine,h34source,h36source,hJKlen,hVJlen⟩ := hSources
  have hb9 : b=9 := by
    simpa only [h33word,hTword,List.tail_cons,List.headD_cons] using h33Nine
  obtain ⟨hKr,hu0,hs5,hq0⟩ := source_nine b (exitCarry K.reverse 1) u s
    (exitCarry (u::L).reverse 1) hSourceRows hb9
  have h33 : Q 33=12::9::K := by simpa only [hTword,hb9] using h33word
  have h35 : Q 35=7::5::J := by simpa only [hs5] using h35word
  have hKCanon : K=(Q 33).tail.tail := by simp only [h33,List.tail_cons]
  have hJCanon : J=(Q 35).tail.tail := by simp only [h35,List.tail_cons]
  have hLImage : L=aligned K 1 1 := by
    simpa only [hb9,Nat.reduceAdd,Nat.reduceDiv] using hLword
  have hKI : bounded (aligned K 1 1) := by simpa only [hLImage] using hL
  have hV37word : V37=6::S := by
    have hh := congrArg List.tail (h37word.symm.trans h37)
    simpa only [List.tail_cons] using hh
  have hJr : exitCarry J.reverse 1=0 := by
    apply six_source_reverse
    simpa only [hV37word,List.headD_cons,hs5] using hV37head
  obtain ⟨h31b,h31f,h31r,h32word,h32b,h32map,h33b,h34aligned,h33f,h33r,
    h34b,h34map,h35b,h36aligned,h35f,h35r,h36b,h36map,h37b,h37aligned,
    h37reverse,h37ne,h37head,h37tail⟩ := h31
  have h36Image : Q 36=14::10::aligned J 0 1 := by
    simpa only [hs5,hJr,Nat.reduceMul,Nat.reduceAdd] using h36word
  have hJI : bounded (aligned J 0 1) := fun n hn => h36b n
    (by rw [h36Image]; exact List.mem_cons_of_mem 14 (List.mem_cons_of_mem 10 hn))
  have hqKI : exitCarry (aligned K 1 1).reverse 1≤1 :=
    exit_bound (aligned K 1 1).reverse 1 (by decide)
      (fun n hn => hKI n (List.mem_reverse.mp hn))
  have hqJI : exitCarry (aligned J 0 1).reverse 0≤1 :=
    exit_bound (aligned J 0 1).reverse 0 (by decide)
      (fun n hn => hJI n (List.mem_reverse.mp hn))
  have hZeroKI := zero_padding (exitCarry (aligned K 1 1).reverse 1) hqKI
  have hTenJI := ten_padding (exitCarry (aligned J 0 1).reverse 0) hqJI
  have h34Before : paddedScan (0::aligned K 1 1) 0 1
      (5+exitCarry (0::aligned K 1 1).reverse 1) 4=(5::J)++[10] := by
    simpa only [phase34AfterFive,paddedScan,hu0,hs5,hLImage] using h34source
  have h34 : paddedScan (aligned K 1 1) 0 1
      (exitCarry (aligned K 1 1).reverse 1) 4=J++[10] := by
    have hh := congrArg List.tail h34Before
    rw [padded_scan_cons] at hh
    simpa only [List.cons_append,List.tail_cons,Nat.reduceAdd,
      Nat.reduceDiv,Nat.zero_add,hZeroKI] using hh
  have hFiveImage : aligned (5::J) 0 1=10::aligned J 0 1 := by
    simpa only [hJr,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv] using aligned_cons 5 J 0 1
  have h36Before : paddedScan (10::aligned J 0 1) 1 0
      ((14+exitCarry (10::aligned J 0 1).reverse 0)%10) 2=(6::S)++[4] := by
    simpa only [phase36AfterFourteen,paddedScan,hs5,hFiveImage,hV37word] using h36source
  have h36 : paddedScan (aligned J 0 1) 1 0
      (exitCarry (aligned J 0 1).reverse 0) 2=(6::8::c::D)++[4] := by
    have hh := congrArg List.tail h36Before
    rw [padded_scan_cons] at hh
    simpa only [List.cons_append,List.tail_cons,Nat.reduceAdd,Nat.reduceDiv,
      hTenJI,hCut38.source_word] using hh
  have h32 : paddedScan (Q 32) 1 0
      (3+exitCarry (Q 32).reverse 0) 8=Q 33++[16] := by
    simpa only [phase32Prefix,paddedScan] using h32map
  have h33State : Terminal16State (Q 33++[16,16]) 4 := by
    have hh := padded_terminal16_state (Q 32) (Q 33++[16]) 1 0
      (3+exitCarry (Q 32).reverse 0) 8 4 h32b
      (by decide) (by decide) (by decide) (state_four_padding _) h32.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using hh
  have hNineState : Terminal16State ((9::K)++[16,16]) 8 :=
    terminal16_normal_step ((9::K)++[16,16]) 4 12
      (by simpa only [h33,List.cons_append] using h33State)
      (by decide) (by decide)
  have hKState : Terminal16State (K++[16,16]) 1 :=
    terminal16_normal_step (K++[16,16]) 8 9
      (by simpa only [List.cons_append] using hNineState) (by decide) (by decide)
  have hJState : Terminal16State (J++[10,13]) 0 := by
    have hh := padded_terminal16_state (aligned K 1 1) (J++[10]) 0 1
      (exitCarry (aligned K 1 1).reverse 1) 4 0 hKI
      (by decide) (by decide) (by decide)
      (by simp only [Nat.add_zero,Nat.zero_add]) h34.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using hh
  have hc : c=3 ∨ c=7 := by
    rcases hCut38.rows with ⟨hc3,_⟩|⟨hc7,_⟩
    · exact Or.inl hc3
    · exact Or.inr hc7
  obtain ⟨f,V,E,hCut⟩ := phase32_phase34_phase36_original_zero_pullback
    K J D c hK hJ hKI hJI hKr hKf hJr hJf hKState hJState hc h34 h36
  exact
    { earlier := h
      joint := ⟨K,J,S,Z,D,V,E,k,c,f,h33,hKCanon,h35,hJCanon,h37,hCut38,
        hK,hJ,hKI,hJI,hKr,hKf,hJr,hJf,hKState,hJState,h32,hCut⟩ }

#print axioms original_k7_zero_joint32_36_rows
end PhaseThirtyTwoThirtySixOriginalZeroHistory
end UniformCapLeftTailDynamics
