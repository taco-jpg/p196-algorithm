import P196.UniformCapLeftTailDynamics.RootEightB537PhaseEightSeventeenFifteen
import P196.UniformCapLeftTailDynamics.RootEightB537RawTwentySixSeventeenFifteenSameWord
import P196.UniformCapLeftTailDynamics.RootEightPhaseThreeFiveSameWordPredecessor

/-! Attach the three phase8 source alternatives to the SAME whole parent.
V=U++[4] is kept distinct from Q7=8::U. A six-cell V prefix whose
sixth coefficient is not4 is proved to lie wholly inside U.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseSevenNineSameWordPredecessor
open PhaseThreeFiveSameWordPredecessor B537PhaseEightSeventeenFifteen
open B537Q9FourCellRigidity B537Q9RawTwentySixSixSameWord
open B537RawTwentySixSeventeenFifteenSameWord
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537RawTwentySixPhaseSevenSameWord

theorem phase7_six_nonfour_prefix
    (U V T : List Nat) (a b c d e f : Nat)
    (hV : V=U++[4])
    (hWord : V=a::b::c::d::e::f::T)
    (hf : f≠4) :
    (8::U).take 7=[8,a,b,c,d,e,f] := by
  have hTne : T≠[] := by
    intro hz
    have hEnd : V.reverse.headD 0=4 := by
      rw [hV,List.reverse_append]
      rfl
    have hBad : f=4 := by
      simpa only [hWord,hz,List.reverse_cons,List.reverse_nil,List.nil_append,
        List.cons_append,List.headD_cons] using hEnd
    exact hf hBad
  have hTLength : T.length≠0 := by
    intro hz
    exact hTne (List.length_eq_zero.mp hz)
  have hLength : 6+1≤V.length := by
    rw [hWord]
    simp only [List.length_cons]
    omega
  calc
    (8::U).take 7=8::V.take 6 :=
      phase7_take_from_terminal_four U V 6 hV hLength
    _=[8,a,b,c,d,e,f] := by rw [hWord]; rfl

def RawTwentySixQ7Cases (Q : Nat → List Nat) : Prop :=
  (Q 7).take 7=[8,13,12,16,3,9,13] ∨
    (Q 7).take 7=[8,13,12,16,8,9,3] ∨
    (Q 7).take 7=[8,13,12,16,8,9,7]

def RawTwentySixPhaseSevenResidual (Q : Nat → List Nat) : Prop :=
  ∃ U V, V=U++[4] ∧ Q 7=8::U ∧
    SeventeenFifteenVResidual V ((Q 9).drop 6++[16]) ∧ RawTwentySixQ7Cases Q

theorem closing_q9_seventeen_fifteen_phase7_cases
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 9).take 6=[15,13,10,12,17,15]) :
    ClosingOpeningWholeState Q B n ∧ RawTwentySixPhaseSevenResidual Q := by
  have hParent : PhaseSevenNinePredecessorPrefix Q B n := hWhole.1.1.1.1.1
  obtain ⟨hNine,U,V,a,A,hVWord,hU,hUne,hQ7,hUr,hUf,hQ8,hQ8f,
    hA,hAne,hQ6,ha,hPrefix6,hResidual6,hQ6f,hQ6r,hQ6Bound,hQ7Bound,
    hV,hRow8,hVf,hVr,hMap6,hMapResidual,hMap,hState7,hStateV,
    hWhole7,hWholeU,hLength7,hLength8,hLength9V,hLength7V,
    hTakeV,hTake7,hMember,hKeepV,hKeep7⟩ := hParent
  have hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 0) := by
    simpa only [hRow8] using hNine.2.1
  have hQ9Word : Q 9=15::13::10::12::17::15::(Q 9).drop 6 := by
    simpa only [hPrefix,List.cons_append,List.nil_append] using
      (List.take_append_drop 6 (Q 9)).symm
  have hQ9Padded : Q 9++[16]=
      15::13::10::12::17::15::((Q 9).drop 6++[16]) := by
    simpa only [List.cons_append] using
      congrArg (fun L : List Nat => L++[16]) hQ9Word
  have hCut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 0) 1 0
      (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned V 0 0).reverse 0) 8=
      15::13::10::12::17::15::((Q 9).drop 6++[16]) := hMap.trans hQ9Padded
  have hRest : (Q 9).drop 6++[16]≠[] := by
    intro hz
    have hLength := congrArg List.length hz
    simp only [List.length_append,List.length_cons,List.length_nil] at hLength
    omega
  have hCases := phase8_seventeen_fifteen_source_cases
    V ((Q 9).drop 6++[16]) hRest hV hImage hVr hStateV hCut
  have hSaved := hCases
  obtain ⟨T,hT,hWords⟩ := hCases
  have hQ7Cases : RawTwentySixQ7Cases Q := by
    rcases hWords with ⟨hWord,_,_,_,_⟩ | ⟨hWord,_,_,_,_⟩ | ⟨hWord,_,_,_,_⟩
    · apply Or.inl
      rw [hQ7]
      exact phase7_six_nonfour_prefix U V T 13 12 16 3 9 13
        hVWord hWord (by decide)
    · apply Or.inr
      apply Or.inl
      rw [hQ7]
      exact phase7_six_nonfour_prefix U V T 13 12 16 8 9 3
        hVWord hWord (by decide)
    · apply Or.inr
      apply Or.inr
      rw [hQ7]
      exact phase7_six_nonfour_prefix U V T 13 12 16 8 9 7
        hVWord hWord (by decide)
  exact ⟨hWhole,U,V,hVWord,hQ7,hSaved,hQ7Cases⟩

theorem closing_q11_raw_twenty_six_phase7_cases
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 11).take 9=[9,11,10,8,13,10,3,7,12]) :
    ClosingOpeningWholeState Q B n ∧
      Q9FourCellResidual (Q 9) ((Q 11).drop 4) 6 ∧
      SixResidual (Q 9) ((Q 11).drop 9) ∧
      SeventeenFifteenResidual (Q 9) ((Q 11).drop 9) ∧
      RawTwentySixPhaseSevenResidual Q := by
  have hOld := closing_q11_raw_twenty_six_seventeen_fifteen Q B n hWhole hPrefix
  have hSaved := hOld.2.2.2
  obtain ⟨A,hWord,_,_,_,_,_⟩ := hSaved
  have hPrefix6 : (Q 9).take 6=[15,13,10,12,17,15] := by
    rw [hWord]
    rfl
  have hEarlier := closing_q9_seventeen_fifteen_phase7_cases Q B n hWhole hPrefix6
  exact ⟨hWhole,hOld.2.1,hOld.2.2.1,hOld.2.2.2,hEarlier.2⟩

#print axioms phase7_six_nonfour_prefix
#print axioms closing_q9_seventeen_fifteen_phase7_cases
#print axioms closing_q11_raw_twenty_six_phase7_cases
end B537RawTwentySixPhaseSevenSameWord
end UniformCapLeftTailDynamics
