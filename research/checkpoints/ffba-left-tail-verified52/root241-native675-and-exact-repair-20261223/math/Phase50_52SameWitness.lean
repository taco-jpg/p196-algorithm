import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyNineFiftySevenOneTerminalSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyOneFiftyThreeComplete

/-! A SAME-prefix residual through the actual phase50 terminal16 and
phase52 terminal10 maps. The complete previous physical return and the
whole accepted phase51--53 trace remain available.
DRAFT_SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtyThreeTwelveTerminalSources
open PhaseFortyThreeSevenLaterSources
open PhaseFortyTwoFortyFiveSevenOneFollowing
open PhaseFortyFiveFortyNineSevenOneFollowing
open PhaseFortyFiveFortyNineSevenOneTerminal
open PhaseFortyThreeFortyFiveSevenOneTerminalPairs
open PhaseFortyThreeFortyFiveSevenOneLength
open PhaseFortyOneFortyThreeSevenOneTerminalSources
open PhaseFortyTwoFortyNineSevenOneThreeCellRows
open PhaseFortyTwoFortyNineSevenOneThreeCellActual
open PhaseFortyThreeFortyFiveSevenOneTerminalSixteenLength
open PhaseFortyNineFiftyTwoHeadRows
open PhaseFortySixFiftyComplete
open PhaseFortyNineFiftySevenOneThreeCellActual
open PhaseFortyNineFiftySevenOneThreeCellExclusion
open PhaseFortyNineFiftySevenOneTerminalSources
open PhaseFiftyOneFiftyThreeComplete
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyNineFiftyTwoSevenOneResidual

abbrev SamePrefixFiftyTwoTrace (A D E F : List Nat) : Prop :=
  ∃ B C T : List Nat, bounded B ∧ bounded C ∧ bounded T ∧
    B≠[] ∧ C≠[] ∧ C=aligned B 1 0 ∧
    ((A=B++[4] ∧ exitCarry B 1=0 ∧
      D=C++[8] ∧ exitCarry D 0=0 ∧
      E=paddedScan C 0 0 (1+exitCarry C.reverse 0) 8) ∨
     (A=B++[8] ∧ exitCarry B 1=1 ∧
      D=C++[17] ∧ exitCarry D 0=1 ∧
      E=paddedScan C 0 1 (1+exitCarry C.reverse 1) 7)) ∧
    ((E=T++[12] ∧ exitCarry T 0=0 ∧
      F=aligned T 0 1++[5] ∧ exitCarry F 1=0) ∨
     (E=T++[16] ∧ exitCarry T 0=1 ∧
      F=aligned T 0 1++[14] ∧ exitCarry F 1=1))

theorem phase52_terminal_ten_sources
    (F G : List Nat) (hF : bounded F)
    (hMap : phase52Prefix F=G++[10]) :
    (F.getLastD 0=5 ∧ exitCarry F 1=0) ∨
      (F.getLastD 0=14 ∧ exitCarry F 1=1) := by
  have hFne : F≠[] := by
    intro hnil
    have hh := congrArg (fun L : List Nat => L.getLastD 0) hMap
    rw [hnil] at hh
    change (8 : Nat)=(G++[10]).getLastD 0 at hh
    have hBad : (8 : Nat)=10 := by
      simpa only [List.getLastD_concat] using hh
    exact (by decide : (8 : Nat)≠10) hBad
  obtain ⟨T,a,hWord⟩ := ffba_next1_tail_split_last F hFne
  have hT : bounded T := by
    intro x hx
    apply hF x
    rw [hWord]
    exact List.mem_append_left _ hx
  have ha : a≤18 := by
    apply hF a
    rw [hWord]
    exact List.mem_append_right _ (List.mem_singleton_self a)
  have hq : exitCarry T 1≤1 := exit_bound T 1 (by decide) hT
  have hLast := congrArg (fun L : List Nat => L.getLastD 0) hMap
  have hCell : 4+exitCarry F 1+(a+1)%10=10 := by
    simpa only [hWord,phase52Prefix,ffba_next1_tail_full_zip_last,
      List.getLastD_concat] using hLast
  have hExit : exitCarry F 1=(a+exitCarry T 1)/10 := by
    simp only [hWord,exit_append,exitCarry]
  have hRows := ffba_next1_tail_terminal10 a (exitCarry T 1) ha hq
    (by simpa only [hExit] using hCell)
  rcases hRows with h5 | h14
  · have hDiv : (5+exitCarry T 1)/10=0 :=
      Nat.div_eq_of_lt (by omega)
    exact Or.inl ⟨by simpa only [hWord,h5,List.getLastD_concat],
      by simpa only [h5,hDiv] using hExit⟩
  · have hDiv : (14+exitCarry T 1)/10=1 := by omega
    exact Or.inr ⟨by simpa only [hWord,h14,List.getLastD_concat],
      by simpa only [h14,hDiv] using hExit⟩

private theorem phase51_terminal_scalar
    (a q d c : Nat) (ha : a≤18) (hq : q≤1)
    (hout : (a+q)/10=1)
    (hd : d=(a+q)%10+(a+1)%10)
    (hRows : (d=5 ∧ c=0) ∨ (d=14 ∧ c=1)) :
    (a=12 ∧ q=0 ∧ c=0) ∨ (a=16 ∧ q=1 ∧ c=1) := by
  have hLine := ffba_next1_tail_aligned_linear a q ha hq hout
  simp only [←hd] at hLine
  rcases hRows with h5 | h14
  · have hPair : a=12 ∧ q=0 := by
      rcases hLine with h9 | hHigh
      · omega
      · omega
    exact Or.inl ⟨hPair.1,hPair.2,h5.2⟩
  · have hPair : a=16 ∧ q=1 := by
      rcases hLine with h9 | hHigh
      · omega
      · omega
    exact Or.inr ⟨hPair.1,hPair.2,h14.2⟩

theorem phase51_terminal_twelve_sixteen_sources
    (E F G : List Nat) (hE : bounded E) (hF : bounded F)
    (hEf : exitCarry E 0=1)
    (hFword : F=aligned E 0 1)
    (hMap : phase52Prefix F=G++[10]) :
    ∃ T : List Nat, bounded T ∧
      ((E=T++[12] ∧ exitCarry T 0=0 ∧
        F=aligned T 0 1++[5] ∧ exitCarry F 1=0) ∨
       (E=T++[16] ∧ exitCarry T 0=1 ∧
        F=aligned T 0 1++[14] ∧ exitCarry F 1=1)) := by
  have hEne : E≠[] := by
    intro hnil
    have hh := hEf
    rw [hnil] at hh
    exact (by decide : (0 : Nat)≠1) hh
  obtain ⟨T,a,hWord⟩ := ffba_next1_tail_split_last E hEne
  have hT : bounded T := by
    intro x hx
    apply hE x
    rw [hWord]
    exact List.mem_append_left _ hx
  have ha : a≤18 := by
    apply hE a
    rw [hWord]
    exact List.mem_append_right _ (List.mem_singleton_self a)
  have hq : exitCarry T 0≤1 := exit_bound T 0 (by decide) hT
  have hout : (a+exitCarry T 0)/10=1 := by
    simpa only [hWord,exit_append,exitCarry] using hEf
  have hSplit : F=aligned T 0 ((a+1)/10)++
      [(a+exitCarry T 0)%10+(a+1)%10] := by
    simpa only [hWord,ffba_next1_tail_aligned_last] using hFword
  have hDigit : F.getLastD 0=(a+exitCarry T 0)%10+(a+1)%10 := by
    have hh := congrArg (fun L : List Nat => L.getLastD 0) hSplit
    simpa only [List.getLastD_concat] using hh
  have hRows := phase51_terminal_scalar a (exitCarry T 0)
    (F.getLastD 0) (exitCarry F 1) ha hq hout hDigit
    (phase52_terminal_ten_sources F G hF hMap)
  refine ⟨T,hT,?_⟩
  rcases hRows with h12 | h16
  · refine Or.inl ⟨?_,h12.2.1,?_,h12.2.2⟩
    · simpa only [h12.1] using hWord
    · simpa only [h12.1,h12.2.1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hSplit
  · refine Or.inr ⟨?_,h16.2.1,?_,h16.2.2⟩
    · simpa only [h16.1] using hWord
    · simpa only [h16.1,h16.2.1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hSplit

theorem phase50_eight_suffix_factor
    (C : List Nat) (hC : bounded C) :
    phase50Prefix (C++[8])=
      paddedScan C 0 0 (1+exitCarry C.reverse 0) 8++[16] := by
  have hq : exitCarry C 0≤1 := exit_bound C 0 (by decide) hC
  have hm : (8+exitCarry C 0)%10=8+exitCarry C 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hd : (8+exitCarry C 0)/10=0 :=
    Nat.div_eq_of_lt (by omega)
  have hlen : (digits C 0++[8+exitCarry C 0]).length=
      ((1+exitCarry C.reverse 0)::(digits C.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [8]) (l₂' := [8]) hlen
  simpa only [phase50Prefix,paddedScan,List.reverse_append,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
    digits_append,digits,exit_append,exitCarry,hm,hd,Nat.add_zero,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.append_assoc,
    List.cons_append,List.zipWith_cons_cons,List.zipWith_nil_left] using hj

theorem phase50_seventeen_suffix_factor
    (C : List Nat) (hC : bounded C) :
    phase50Prefix (C++[17])=
      paddedScan C 0 1 (1+exitCarry C.reverse 1) 7++[16] := by
  have hq : exitCarry C 0≤1 := exit_bound C 0 (by decide) hC
  have hm : (17+exitCarry C 0)%10=7+exitCarry C 0 := by omega
  have hd : (17+exitCarry C 0)/10=1 := by omega
  have hlen : (digits C 0++[7+exitCarry C 0]).length=
      ((1+exitCarry C.reverse 1)::(digits C.reverse 1).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [9]) (l₂' := [7]) hlen
  simpa only [phase50Prefix,paddedScan,List.reverse_append,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
    digits_append,digits,exit_append,exitCarry,hm,hd,Nat.add_zero,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.append_assoc,
    List.cons_append,List.zipWith_cons_cons,List.zipWith_nil_left] using hj

theorem phase49_fiftytwo_same_prefix_residual
    (A D E F G : List Nat)
    (hPrior : Phase49FiftyTerminalTrace A D)
    (hD : bounded D) (hE : bounded E) (hF : bounded F)
    (hEf : exitCarry E 0=1)
    (h50 : phase50Prefix D=E++[16])
    (h51 : F=aligned E 0 1)
    (h52 : phase52Prefix F=G++[10]) :
    SamePrefixFiftyTwoTrace A D E F := by
  obtain ⟨B,hB,hPriorRows⟩ := hPrior
  let C := aligned B 1 0
  have hC : bounded C := by
    intro x hx
    apply hD x
    rcases hPriorRows with h4 | h8
    · rw [h4.2.2.1]
      exact List.mem_append_left _ hx
    · rw [h8.2.2.1]
      exact List.mem_append_left _ hx
  obtain ⟨T,hT,hLaterRows⟩ :=
    phase51_terminal_twelve_sixteen_sources E F G hE hF hEf h51 h52
  have hShapes :
      (A=B++[4] ∧ exitCarry B 1=0 ∧
        D=C++[8] ∧ exitCarry D 0=0 ∧
        E=paddedScan C 0 0 (1+exitCarry C.reverse 0) 8) ∨
      (A=B++[8] ∧ exitCarry B 1=1 ∧
        D=C++[17] ∧ exitCarry D 0=1 ∧
        E=paddedScan C 0 1 (1+exitCarry C.reverse 1) 7) := by
    rcases hPriorRows with h4 | h8
    · have hDword : D=C++[8] := h4.2.2.1
      have hCut :
          paddedScan C 0 0 (1+exitCarry C.reverse 0) 8++[16]=E++[16] :=
        (phase50_eight_suffix_factor C hC).symm.trans
          (by simpa only [hDword] using h50)
      exact Or.inl ⟨h4.1,h4.2.1,hDword,h4.2.2.2,
        (List.append_cancel_right hCut).symm⟩
    · have hDword : D=C++[17] := h8.2.2.1
      have hCut :
          paddedScan C 0 1 (1+exitCarry C.reverse 1) 7++[16]=E++[16] :=
        (phase50_seventeen_suffix_factor C hC).symm.trans
          (by simpa only [hDword] using h50)
      exact Or.inr ⟨h8.1,h8.2.1,hDword,h8.2.2.2,
        (List.append_cancel_right hCut).symm⟩
  have hCne : C≠[] := by
    intro hnil
    have hEword : E=[9] := by
      rcases hShapes with h4 | h8
      · simpa only [hnil,paddedScan,digits,exitCarry,List.reverse_nil,
          List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
          Nat.reduceAdd] using h4.2.2.2.2
      · simpa only [hnil,paddedScan,digits,exitCarry,List.reverse_nil,
          List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
          Nat.reduceAdd] using h8.2.2.2.2
    have hh : (0 : Nat)=1 := by
      simpa only [hEword,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hEf
    exact (by decide : (0 : Nat)≠1) hh
  have hBne : B≠[] := by
    intro hnil
    apply hCne
    simp only [C,hnil,aligned,digits,List.reverse_nil,List.zipWith_nil_left]
  exact ⟨B,C,T,hB,hC,hT,hBne,hCne,rfl,hShapes,hLaterRows⟩

theorem returning_phase39_seven_one_fiftytwo_same_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hPrefix : Q 39=11::6::10::13::7::1::W) :
  (
  (
(
(
  (
  (
  (    ((((SevenOneFortyFiveFollowingBounds Q W ∧
      ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
        SevenContinuationTrace Q ∧
        (Q 47).headD 0=16 ∧ (Q 48).headD 0=14 ∧
        (Q 49).headD 0=7 ∧ exitCarry (Q 49).tail.reverse 0=0)) ∧
      ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
        SevenOneFortyNineWords Q)) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
      SevenOneTerminalTailTrace Q ∧
      ((Q 45).getLastD 0=9 ∨ (Q 45).getLastD 0=12 ∨
       (Q 45).getLastD 0=14 ∨ (Q 45).getLastD 0=16))) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
      SevenOneFortyThreeTerminalPairs Q ∧ 8≤(Q 43).length)) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
      SevenOnePhase42LengthTrace Q ∧ 9≤(Q 43).length)
  ) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
      SevenOneEarlyTerminalTrace Q ∧
      (((Q 41).getLastD 0=10 ∧ (Q 42).getLastD 0=2) ∨
       ((Q 41).getLastD 0=15 ∧ (Q 42).getLastD 0=11)))
  ) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
      (Q 43).length=9 →
        ThreeCellLateRows [Q 43,Q 44,Q 45,Q 46,Q 47,Q 48,Q 49])
  ) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
      (Q 45).getLastD 0=16 → 10≤(Q 43).length)
  ) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
      (Q 43).length=9 →
        FortyNineFiftyTwoTrace Q ∧ ThreeCellPhaseFiftyRows (Q 49) (Q 50))
  ) ∧ FortyNineFiftyTwoTrace Q ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
      10≤(Q 43).length)
  ) ∧ Phase49FiftyTerminalTrace (Q 49) (Q 50)
  ) ∧ FiftyOneFiftyThreeTrace Q ∧
    SamePrefixFiftyTwoTrace (Q 49) (Q 50) (Q 51) (Q 52) := by
  have hKeep := returning_phase39_seven_one_phase50_terminal_sources Q h W hPrefix
  have hLate : FiftyOneFiftyThreeTrace Q :=
    (returning_phase51_fiftythree_complete Q h).2.2
  have hWords : FortyNineFiftyTwoWords (Q 49) (Q 50) (Q 51) := hKeep.1.2.1.1
  refine ⟨hKeep,hLate,?_⟩
  exact phase49_fiftytwo_same_prefix_residual
    (Q 49) (Q 50) (Q 51) (Q 52) (Q 53) hKeep.2
    hWords.2.1 hLate.2.1 hLate.2.2.1 hLate.2.2.2.2.1
    hWords.2.2.2.2.2.2.1 hLate.2.2.2.2.2.2.1
    hLate.2.2.2.2.2.2.2.1

#print axioms phase52_terminal_ten_sources
#print axioms phase51_terminal_twelve_sixteen_sources
#print axioms phase50_eight_suffix_factor
#print axioms phase50_seventeen_suffix_factor
#print axioms phase49_fiftytwo_same_prefix_residual
#print axioms returning_phase39_seven_one_fiftytwo_same_prefix

end PhaseFortyNineFiftyTwoSevenOneResidual
end UniformCapLeftTailDynamics
