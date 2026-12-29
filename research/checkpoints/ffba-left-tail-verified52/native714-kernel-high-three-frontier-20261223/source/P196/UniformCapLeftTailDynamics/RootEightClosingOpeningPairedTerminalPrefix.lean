import P196.UniformCapLeftTailDynamics.RootEightPhaseOneFinalFourEight
import P196.UniformCapLeftTailDynamics.RootEightClosingOpeningOneTerminalPrefix
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenFifteenCarryAnnotatedPredecessor

/-! Both terminal consequences use the same actual Q1 word.
Its phase2 terminal cell forces Q1 to end in four or eight, so every strict
residual identifies the two incoming reverse carries. The empty residual
at the complete cut keeps the distinct pair (0,1).
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseOneFinalFourEight ClosingOpeningSameWordPredecessor
open ClosingOpeningOneTerminalPrefix TerminalSixteenExactReversePrefixBounds
open PhaseThirteenFifteenCarryAnnotatedPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingOpeningPairedTerminalPrefix

theorem small_final_drop_reverse_equal
    (X P : List Nat) (d k : Nat) (hWord : X=P++[d])
    (hd : d≤8) (hk : k<X.length) :
    exitCarry (X.drop k).reverse 0=exitCarry (X.drop k).reverse 1 := by
  have hLength : X.length=P.length+1 := by
    simp only [hWord,List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
  have hkP : k≤P.length := by omega
  have hDrop : X.drop k=P.drop k++[d] := by
    simpa only [hWord] using
      (List.drop_append_of_le_length (l₁:=P) (l₂:=[d]) (i:=k) hkP)
  have hZero := small_final_zero_reverse (P.drop k) d hd
  have hdOne : (d+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hOne :
      exitCarry (P.drop k++[d]).reverse 1=exitCarry (P.drop k).reverse 0 := by
    calc
      exitCarry (P.drop k++[d]).reverse 1=
          exitCarry (P.drop k).reverse (exitCarry ([d] : List Nat).reverse 1) := by
        rw [List.reverse_append,exit_append]
      _=exitCarry (P.drop k).reverse 0 := by
        simp only [List.reverse_cons,List.reverse_nil,List.nil_append,exitCarry,hdOne]
  simpa only [hDrop] using hZero.trans hOne.symm

structure OnePairedTerminalPrefixData (Q : Nat → List Nat) (k : Nat) : Prop where
  length_guard : k≤(Q 1).length
  final_source :
    ∃ P, (Q 1=P++[4] ∧ exitCarry P 1=0) ∨
      (Q 1=P++[8] ∧ exitCarry P 1=1)
  old_endpoint :
    exitCarry ((Q 1).drop k++[4,10]).reverse 1=
      exitCarry ((Q 1).drop k).reverse 0
  short_endpoint :
    exitCarry ((Q 1).drop k++[10]).reverse 1=
      exitCarry ((Q 1).drop k).reverse 1
  old_state : Terminal16State ((Q 1).take k++((Q 1).drop k++[4,10])) 4
  short_state : Terminal16State ((Q 1).take k++((Q 1).drop k++[10])) 4
  source_zero_bound : exitCarry ((Q 1).drop k).reverse 0≤1
  source_one_bound : exitCarry ((Q 1).drop k).reverse 1≤1
  old_check :
    terminal16ExactPrefixPossible ((Q 1).take k) 4
      (exitCarry ((Q 1).drop k).reverse 0)=true
  short_check :
    terminal16ExactPrefixPossible ((Q 1).take k) 4
      (exitCarry ((Q 1).drop k).reverse 1)=true
  boundary :
    (k<(Q 1).length ∧
      exitCarry ((Q 1).drop k).reverse 0=exitCarry ((Q 1).drop k).reverse 1) ∨
    (k=(Q 1).length ∧ (Q 1).drop k=[] ∧
      exitCarry ((Q 1).drop k).reverse 0=0 ∧
      exitCarry ((Q 1).drop k).reverse 1=1)

theorem closing_one_paired_terminal_prefix
    (Q : Nat → List Nat) (B : List Nat) (n k : Nat)
    (hWhole : ClosingOpeningWholeState Q B n) (hk : k≤(Q 1).length) :
    ClosingOpeningWholeState Q B n ∧ OnePairedTerminalPrefixData Q k := by
  have hOne := hWhole.1.1.2.2
  obtain ⟨_,hEnds⟩ := phase1_final_four_eight Q B n hWhole.1.1
  obtain ⟨_,_,hShortEndpoint,hShortState,hShortCheck,_⟩ :=
    closing_one_short_terminal_prefix Q B n k hWhole hk
  have hOldEndpoint := terminal_four_ten_reverse_one ((Q 1).drop k)
  have hOldFullBound : bounded (Q 1++[4,10]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hOne.one_bounded x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl <;> decide
  have hSplit :
      (Q 1).take k++((Q 1).drop k++[4,10])=Q 1++[4,10] := by
    rw [←List.append_assoc,List.take_append_drop]
  have hOldBound :
      bounded ((Q 1).take k++((Q 1).drop k++[4,10])) := by
    rw [hSplit]
    exact hOldFullBound
  have hOldState :
      Terminal16State ((Q 1).take k++((Q 1).drop k++[4,10])) 4 := by
    rw [hSplit]
    exact hOne.terminal_one
  have hOldCheck := terminal16_exact_prefix_possible_of_state
    ((Q 1).take k) ((Q 1).drop k++[4,10]) 4
    (exitCarry ((Q 1).drop k).reverse 0) hOldBound hOldState hOldEndpoint.symm
  have hTailBound : bounded ((Q 1).drop k) := by
    intro x hx
    apply hOne.one_bounded x
    have hm : x∈(Q 1).take k++(Q 1).drop k := List.mem_append.mpr (Or.inr hx)
    simpa only [List.take_append_drop] using hm
  have hReverseBound : bounded ((Q 1).drop k).reverse :=
    fun x hx => hTailBound x (List.mem_reverse.mp hx)
  have hZeroBound := exit_bound ((Q 1).drop k).reverse 0 (by decide) hReverseBound
  have hOneBound := exit_bound ((Q 1).drop k).reverse 1 (by decide) hReverseBound
  have hBoundary :
      (k<(Q 1).length ∧
        exitCarry ((Q 1).drop k).reverse 0=exitCarry ((Q 1).drop k).reverse 1) ∨
      (k=(Q 1).length ∧ (Q 1).drop k=[] ∧
        exitCarry ((Q 1).drop k).reverse 0=0 ∧
        exitCarry ((Q 1).drop k).reverse 1=1) := by
    by_cases hFull : k=(Q 1).length
    · have hEmpty : (Q 1).drop k=[] := by
        simpa only [hFull] using (List.drop_length (l:=Q 1))
      have hZero : exitCarry ((Q 1).drop k).reverse 0=0 := by
        simp only [hEmpty,List.reverse_nil,exitCarry]
      have hOneExit : exitCarry ((Q 1).drop k).reverse 1=1 := by
        simp only [hEmpty,List.reverse_nil,exitCarry]
      exact Or.inr ⟨hFull,hEmpty,hZero,hOneExit⟩
    · have hStrict : k<(Q 1).length := Nat.lt_of_le_of_ne hk hFull
      have hEqual :
          exitCarry ((Q 1).drop k).reverse 0=exitCarry ((Q 1).drop k).reverse 1 := by
        obtain ⟨P,hLast⟩ := hEnds
        rcases hLast with ⟨hWord,_⟩ | ⟨hWord,_⟩
        · exact small_final_drop_reverse_equal (Q 1) P 4 k hWord (by decide) hStrict
        · exact small_final_drop_reverse_equal (Q 1) P 8 k hWord (by decide) hStrict
      exact Or.inl ⟨hStrict,hEqual⟩
  exact ⟨hWhole,
    { length_guard := hk
      final_source := hEnds
      old_endpoint := hOldEndpoint
      short_endpoint := hShortEndpoint
      old_state := hOldState
      short_state := hShortState
      source_zero_bound := hZeroBound
      source_one_bound := hOneBound
      old_check := hOldCheck
      short_check := hShortCheck
      boundary := hBoundary }⟩

def onePairedTerminalPrefixPossible (xs : List Nat) (r0 r1 : Nat) : Bool :=
  if r0≤1 ∧ r1≤1 ∧
      (r0=r1 ∨
        (r0=0 ∧ r1=1 ∧ exitCarry xs 1=0 ∧
          (xs.reverse.headD 0=4 ∨ xs.reverse.headD 0=8))) then
    if terminal16ExactPrefixPossible xs 4 r0=true then
      terminal16ExactPrefixPossible xs 4 r1
    else false
  else false

theorem closing_one_paired_prefix_possible
    (Q : Nat → List Nat) (B : List Nat) (n k : Nat)
    (hWhole : ClosingOpeningWholeState Q B n) (hk : k≤(Q 1).length) :
    ClosingOpeningWholeState Q B n ∧ OnePairedTerminalPrefixData Q k ∧
      onePairedTerminalPrefixPossible ((Q 1).take k)
        (exitCarry ((Q 1).drop k).reverse 0)
        (exitCarry ((Q 1).drop k).reverse 1)=true := by
  obtain ⟨_,hData⟩ := closing_one_paired_terminal_prefix Q B n k hWhole hk
  have hPair :
      exitCarry ((Q 1).drop k).reverse 0=exitCarry ((Q 1).drop k).reverse 1 ∨
      (exitCarry ((Q 1).drop k).reverse 0=0 ∧
        exitCarry ((Q 1).drop k).reverse 1=1 ∧
        exitCarry ((Q 1).take k) 1=0 ∧
        (((Q 1).take k).reverse.headD 0=4 ∨
          ((Q 1).take k).reverse.headD 0=8)) := by
    rcases hData.boundary with ⟨_,hEqual⟩ | ⟨hFull,_,hZero,hOne⟩
    · exact Or.inl hEqual
    · have hForward : exitCarry ((Q 1).take k) 1=0 := by
        simpa only [hFull,List.take_length] using hWhole.1.1.2.2.one_forward
      have hLast :
          ((Q 1).take k).reverse.headD 0=4 ∨
            ((Q 1).take k).reverse.headD 0=8 := by
        obtain ⟨P,hEnds⟩ := hData.final_source
        rcases hEnds with ⟨hWord,_⟩ | ⟨hWord,_⟩
        · exact Or.inl (by
            simp only [hFull,List.take_length,hWord,List.reverse_append,
              List.reverse_cons,List.reverse_nil,List.nil_append,
              List.cons_append,List.headD_cons])
        · exact Or.inr (by
            simp only [hFull,List.take_length,hWord,List.reverse_append,
              List.reverse_cons,List.reverse_nil,List.nil_append,
              List.cons_append,List.headD_cons])
      exact Or.inr ⟨hZero,hOne,hForward,hLast⟩
  have hGuard :
      exitCarry ((Q 1).drop k).reverse 0≤1 ∧
      exitCarry ((Q 1).drop k).reverse 1≤1 ∧
      (exitCarry ((Q 1).drop k).reverse 0=exitCarry ((Q 1).drop k).reverse 1 ∨
        (exitCarry ((Q 1).drop k).reverse 0=0 ∧
          exitCarry ((Q 1).drop k).reverse 1=1 ∧
          exitCarry ((Q 1).take k) 1=0 ∧
          (((Q 1).take k).reverse.headD 0=4 ∨
            ((Q 1).take k).reverse.headD 0=8))) :=
    ⟨hData.source_zero_bound,hData.source_one_bound,hPair⟩
  have hPass :
      onePairedTerminalPrefixPossible ((Q 1).take k)
        (exitCarry ((Q 1).drop k).reverse 0)
        (exitCarry ((Q 1).drop k).reverse 1)=true := by
    rw [onePairedTerminalPrefixPossible,if_pos hGuard,if_pos hData.old_check]
    exact hData.short_check
  exact ⟨hWhole,hData,hPass⟩

#print axioms UniformCapLeftTailDynamics.ClosingOpeningPairedTerminalPrefix.small_final_drop_reverse_equal
#print axioms UniformCapLeftTailDynamics.ClosingOpeningPairedTerminalPrefix.closing_one_paired_terminal_prefix
#print axioms UniformCapLeftTailDynamics.ClosingOpeningPairedTerminalPrefix.closing_one_paired_prefix_possible
end ClosingOpeningPairedTerminalPrefix
end UniformCapLeftTailDynamics
