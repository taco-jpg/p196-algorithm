import P196.UniformCapLeftTailDynamics.RootEightPhaseOneThreeSameWordPredecessor
import P196.UniformCapLeftTailDynamics.RootEightClosingSixGeneralPrefix
import P196.UniformCapLeftTailDynamics.RootEightClosingPrefixHead
import P196.UniformCapLeftTailDynamics.ClosingOpeningCompatibility
import Lean.PrivateName

/-! The actual final two edges close into the SAME root word.
The earlier whole parent remains first. The closing source is not replaced
by an unrelated preimage, and no terminal state is asserted for Q0 itself.
Accepted closing head removal and root-head alternatives are consumed.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open PhaseOneThreeSameWordPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingZeroSameWordTerminalState

macro "closingZeroWindow" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.ClosingOpeningCompatibility
    `UniformCapLeftTailDynamics.phase227_window_eq))
macro "closingZeroRemoveThirteen" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightClosingSixGeneralPrefix
    `UniformCapLeftTailDynamics.remove_closing_thirteen_ports))

theorem phase226_complete_padded_map
    (L Z : List Nat)
    (h : Accept (leftFrame (tableFrame 74) 1 5 10)
      (L++[14,14]) (Z++[10,10])) :
    paddedScan L 0 1 (5+exitCarry L.reverse 1) 4=Z++[10] := by
  have hL : bounded L := fun x hx => h.1 x (List.mem_append_left _ hx)
  have hf : exitCarry L 0≤1 := exit_bound L 0 (by decide) hL
  have hr : exitCarry L.reverse 1≤1 :=
    exit_bound L.reverse 1 (by decide)
      (fun x hx => hL x (List.mem_reverse.mp hx))
  have hq : (14+exitCarry L 0)/10=1 := by omega
  have hm : (14+exitCarry L 0)%10=4+exitCarry L 0 := by omega
  have hlo : digits (L++[14,14]) 0=
      digits L 0++[4+exitCarry L 0,5] := by
    simp only [digits_append,digits,hq,hm]
  have hhi : (digits (L++[14,14]).reverse 1).reverse=
      (digits L.reverse 1).reverse++[5,5] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (L++[14,14]).reverse 1=exitCarry L.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 74).lowIn=0 := rfl
  have hH0 : (tableFrame 74).highLeft0=[5] := rfl
  have hH1 : (tableFrame 74).highLeft1=[6] := rfl
  have hR : (tableFrame 74).highRight0=[] := rfl
  have hTL : (tableFrame 74).targetLeft=[] := rfl
  have hTR : (tableFrame 74).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (L++[14,14]).reverse 1=0 then
        (tableFrame 74).highLeft0 else (tableFrame 74).highLeft1)=
      [5+exitCarry L.reverse 1] := by
    rw [hex]
    by_cases hz : exitCarry L.reverse 1=0
    · simp only [hz,if_pos rfl,hH0,Nat.add_zero]
    · have he : exitCarry L.reverse 1=1 := by omega
      simp only [he,show ¬(1 : Nat)=0 by decide,if_false,hH1]
  have hwnd : window (L++[14,14]) 0 1 [5]
      [5+exitCarry L.reverse 1] []=Z++[10,10,10] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,List.nil_append,
      List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits L 0++[4+exitCarry L 0]).length=
      ((5+exitCarry L.reverse 1)::(digits L.reverse 1).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [5,5]) (l₂' := [5,5]) hlen
  have hraw : window (L++[14,14]) 0 1 [5]
      [5+exitCarry L.reverse 1] []=
      paddedScan L 0 1 (5+exitCarry L.reverse 1) 4++[10,10] := by
    unfold window
    rw [hlo,hhi]
    simpa only [paddedScan,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he :
      paddedScan L 0 1 (5+exitCarry L.reverse 1) 4++[10,10]=
        (Z++[10])++[10,10] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append]
      using hraw.symm.trans hwnd
  exact List.append_right_cancel he

theorem phase227_complete_aligned_map
    (L Z : List Nat)
    (h : Accept (leftFrame (tableFrame 75) 1 1 2)
      (L++[10,10]) (Z++[2,2])) :
    exitCarry L.reverse 1=0 ∧
      N152CarrySeparation.NeutralRunInverse.aligned L 1 1++
        [exitCarry L 1+1]=13::Z := by
  have hL : bounded L := fun x hx => h.1 x (List.mem_append_left _ hx)
  have hf : exitCarry L 1≤1 := exit_bound L 1 (by decide) hL
  have hq : (10+exitCarry L 1)/10=1 := by omega
  have hm : (10+exitCarry L 1)%10=exitCarry L 1 := by omega
  have hlo : digits (L++[10,10]) 1=
      digits L 1++[exitCarry L 1,1] := by
    simp only [digits_append,digits,hq,hm]
  have hhi : (digits (L++[10,10]).reverse 1).reverse=
      (digits L.reverse 1).reverse++[1,1] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (L++[10,10]).reverse 1=exitCarry L.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hfalse : (tableFrame 75).prefix1=false := rfl
  have hg := h.2.1
  change (if exitCarry (L++[10,10]).reverse 1=0 then
    (tableFrame 75).prefix0 else (tableFrame 75).prefix1)=true at hg
  rw [hex] at hg
  have hReverse : exitCarry L.reverse 1=0 := by
    by_cases hz : exitCarry L.reverse 1=0
    · exact hz
    · rw [if_neg hz,hfalse] at hg
      cases hg
  have hwnd := closingZeroWindow (L++[10,10]) (Z++[2,2]) h
  have hlen : (digits L 1).length=(digits L.reverse 1).reverse.length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [exitCarry L 1,1,1]) (l₂' := [1,1,1]) hlen
  have hraw : window (L++[10,10]) 1 1 [1] [] [1]=
      N152CarrySeparation.NeutralRunInverse.aligned L 1 1++
        [exitCarry L 1+1,2,2] := by
    unfold window
    rw [hlo,hhi]
    simpa only [N152CarrySeparation.NeutralRunInverse.aligned,
      List.append_assoc,List.cons_append,List.nil_append,List.append_nil,
      List.zipWith_cons_cons,List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he :
      (N152CarrySeparation.NeutralRunInverse.aligned L 1 1++
        [exitCarry L 1+1])++[2,2]=(13::Z)++[2,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append,
      List.singleton_append] using hraw.symm.trans hwnd
  exact ⟨hReverse,List.append_right_cancel he⟩

private theorem closing_source_cut
    (L Z : List Nat) (hL : bounded L)
    (hReverse : exitCarry L.reverse 1=0)
    (hMap : N152CarrySeparation.NeutralRunInverse.aligned L 1 1++
      [exitCarry L 1+1]=13::Z) :
    ∃ M, L=6::M ∧ bounded M ∧ exitCarry M.reverse 1=0 ∧
      Z=N152CarrySeparation.NeutralRunInverse.aligned M 0 1++
        [exitCarry M 0+1] := by
  cases L with
  | nil =>
    change (1 : Nat)=0 at hReverse
    cases hReverse
  | cons a A =>
    let P := N152CarrySeparation.NeutralRunInverse.aligned A ((a+1)/10) 1
    have he :
        ((a+1)%10+(a+exitCarry A.reverse 1)%10)::(P++[exitCarry (a::A) 1+1])=
          13::Z := by
      simpa only [aligned_cons,List.cons_append,P] using hMap
    have hHead := (List.cons.inj he).1
    have hTail := (List.cons.inj he).2
    have hPrefix :
        N152CarrySeparation.NeutralRunInverse.aligned (a::A) 1 1=[13]++P := by
      simpa only [aligned_cons,hHead,List.singleton_append,P]
    obtain ⟨M,hSource,hM,hForward,hMr,hP⟩ :=
      closingZeroRemoveThirteen (a::A) P hL hReverse hPrefix
    rw [hP,hForward] at hTail
    exact ⟨M,hSource,hM,hMr,hTail.symm⟩

private theorem closing_root_rows
    (M Z : List Nat) (hM : bounded M)
    (hMr : exitCarry M.reverse 1=0)
    (hMap : Z=N152CarrySeparation.NeutralRunInverse.aligned M 0 1++
      [exitCarry M 0+1])
    (hHeads : Z.headD 0=8 ∨ Z.headD 0=17 ∨ Z.headD 0=18)
    (hState : Terminal16State (M++[10,13]) 1) :
    ∃ T, bounded T ∧
      ((Z.headD 0=8 ∧ M=4::T ∧ exitCarry T.reverse 1=0 ∧
          Terminal16State (T++[10,13]) 3) ∨
       (Z.headD 0=17 ∧ M=8::T ∧ exitCarry T.reverse 1=1 ∧
          Terminal16State (T++[10,13]) 7) ∨
       (Z.headD 0=18 ∧ M=9::T ∧ exitCarry T.reverse 1=0 ∧
          Terminal16State (T++[10,13]) 8)) := by
  cases M with
  | nil =>
    have hZ : Z=[1] := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
        exitCarry,List.reverse_nil,List.zipWith_nil_left,List.nil_append] using hMap
    rw [hZ] at hHeads
    simp only [List.headD_cons] at hHeads
    omega
  | cons m A =>
    let P := N152CarrySeparation.NeutralRunInverse.aligned (m::A) 0 1
    have hHead : P.headD 0=Z.headD 0 := by
      rw [hMap]
      simp only [P,aligned_cons,List.cons_append,List.headD_cons]
    have hPHeads : P.headD 0=8 ∨ P.headD 0=17 ∨ P.headD 0=18 := by
      rw [hHead]
      exact hHeads
    obtain ⟨T,hT,hRows⟩ :=
      ClosingPrefixHead.aligned_zero_one_root_head (m::A) P hM hMr rfl hPHeads
    refine ⟨T,hT,?_⟩
    rcases hRows with ⟨h8,hM4,hTr⟩ | ⟨h17,hM8,hTr⟩ | ⟨h18,hM9,hTr⟩
    · have hs := terminal16_normal_step (T++[10,13]) 1 4
        (by simpa only [hM4,List.cons_append] using hState)
        (by decide) (by decide)
      exact Or.inl ⟨hHead.symm.trans h8,hM4,hTr,hs⟩
    · have hs := terminal16_normal_step (T++[10,13]) 1 8
        (by simpa only [hM8,List.cons_append] using hState)
        (by decide) (by decide)
      exact Or.inr (Or.inl ⟨hHead.symm.trans h17,hM8,hTr,hs⟩)
    · have hs := terminal16_normal_step (T++[10,13]) 1 9
        (by simpa only [hM9,List.cons_append] using hState)
        (by decide) (by decide)
      exact Or.inr (Or.inr ⟨hHead.symm.trans h18,hM9,hTr,hs⟩)

structure ClosingZeroSameWordData (Q : Nat → List Nat) : Prop where
  source226_bounded : bounded (Q 226)
  source227_bounded : bounded (Q 227)
  physical226 : Accept (leftFrame (tableFrame 74) 1 5 10)
    (Q 226++[14,14]) (Q 227++[10,10])
  physical227 : Accept (leftFrame (tableFrame 75) 1 1 2)
    (Q 227++[10,10]) (Q 0++[2,2])
  phase226_map :
    paddedScan (Q 226) 0 1 (5+exitCarry (Q 226).reverse 1) 4=Q 227++[10]
  phase227_map :
    N152CarrySeparation.NeutralRunInverse.aligned (Q 227) 1 1++
      [exitCarry (Q 227) 1+1]=13::Q 0
  closing_reverse : exitCarry (Q 227).reverse 1=0
  closing_terminal : Terminal16State (Q 227++[10,13]) 5
  length226227 : (Q 226).length=(Q 227).length
  length227zero : (Q 227).length=(Q 0).length
  source_cut :
    ∃ M T, bounded M ∧ bounded T ∧ Q 227=6::M ∧
      exitCarry M.reverse 1=0 ∧
      Q 0=N152CarrySeparation.NeutralRunInverse.aligned M 0 1++
        [exitCarry M 0+1] ∧
      Terminal16State (M++[10,13]) 1 ∧
      M.length+1=(Q 0).length ∧
      (((Q 0).headD 0=8 ∧ M=4::T ∧ exitCarry T.reverse 1=0 ∧
          Terminal16State (T++[10,13]) 3) ∨
       ((Q 0).headD 0=17 ∧ M=8::T ∧ exitCarry T.reverse 1=1 ∧
          Terminal16State (T++[10,13]) 7) ∨
       ((Q 0).headD 0=18 ∧ M=9::T ∧ exitCarry T.reverse 1=0 ∧
          Terminal16State (T++[10,13]) 8))

theorem closing_zero_same_word_state
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat)
    (hParent : PhaseOneThreeWholeState Q B n) :
    PhaseOneThreeWholeState Q B n ∧ ClosingZeroSameWordData Q := by
  have h226 := h 226 (by decide)
  change Accept (leftFrame (tableFrame 74) 1 5 10)
    (Q 226++[14,14]) (Q 227++[10,10]) at h226
  have h227 := h 227 (by decide)
  change Accept (leftFrame (tableFrame 75) 1 1 2)
    (Q 227++[10,10]) (Q 0++[2,2]) at h227
  have hA : bounded (Q 226) := fun x hx => h226.1 x (List.mem_append_left _ hx)
  have hL : bounded (Q 227) := fun x hx => h227.1 x (List.mem_append_left _ hx)
  have hMap226 := phase226_complete_padded_map (Q 226) (Q 227) h226
  obtain ⟨hReverse,hMap227⟩ := phase227_complete_aligned_map (Q 227) (Q 0) h227
  have hTerminal : Terminal16State (Q 227++[10,13]) 5 := by
    have hs := padded_terminal16_state (Q 226) (Q 227++[10])
      0 1 (5+exitCarry (Q 226).reverse 1) 4 5 hA
      (by decide) (by decide) (by decide)
      (by simp only [Nat.add_zero]) hMap226.symm
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs
  have hLength226 : (Q 226).length=(Q 227).length := by
    have hl : (Q 226).length+1=(Q 227).length+1 := by
      simpa only [padded_scan_length,List.length_append,List.length_cons,List.length_nil]
        using congrArg List.length hMap226
    exact Nat.add_right_cancel hl
  have hLength227 : (Q 227).length=(Q 0).length := by
    have hl : (Q 227).length+1=(Q 0).length+1 := by
      simpa only [PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,
        List.length_append,List.length_cons,List.length_nil]
        using congrArg List.length hMap227
    exact Nat.add_right_cancel hl
  obtain ⟨M,hSource,hM,hMr,hRootMap⟩ :=
    closing_source_cut (Q 227) (Q 0) hL hReverse hMap227
  have hStateM : Terminal16State (M++[10,13]) 1 := by
    have hs := terminal16_normal_step (M++[10,13]) 5 6
      (by simpa only [hSource,List.cons_append] using hTerminal)
      (by decide) (by decide)
    exact hs
  have hRootHeads : (Q 0).headD 0=8 ∨ (Q 0).headD 0=17 ∨ (Q 0).headD 0=18 := by
    rcases hParent.2.2.root_rows with ⟨hh,_,_,_⟩ | ⟨hh,_,_,_⟩
    · rcases hh with h8 | h17
      · exact Or.inl h8
      · exact Or.inr (Or.inl h17)
    · exact Or.inr (Or.inr hh)
  obtain ⟨T,hT,hRows⟩ := closing_root_rows M (Q 0) hM hMr hRootMap hRootHeads hStateM
  have hLengthM : M.length+1=(Q 0).length := by
    simpa only [PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,
      List.length_append,List.length_cons,List.length_nil]
      using (congrArg List.length hRootMap).symm
  exact ⟨hParent,
    { source226_bounded := hA
      source227_bounded := hL
      physical226 := h226
      physical227 := h227
      phase226_map := hMap226
      phase227_map := hMap227
      closing_reverse := hReverse
      closing_terminal := hTerminal
      length226227 := hLength226
      length227zero := hLength227
      source_cut := ⟨M,T,hM,hT,hSource,hMr,hRootMap,hStateM,hLengthM,hRows⟩ }⟩

#print axioms UniformCapLeftTailDynamics.ClosingZeroSameWordTerminalState.phase226_complete_padded_map
#print axioms UniformCapLeftTailDynamics.ClosingZeroSameWordTerminalState.phase227_complete_aligned_map
#print axioms UniformCapLeftTailDynamics.ClosingZeroSameWordTerminalState.closing_source_cut
#print axioms UniformCapLeftTailDynamics.ClosingZeroSameWordTerminalState.closing_root_rows
#print axioms UniformCapLeftTailDynamics.ClosingZeroSameWordTerminalState.closing_zero_same_word_state
end ClosingZeroSameWordTerminalState
end UniformCapLeftTailDynamics
