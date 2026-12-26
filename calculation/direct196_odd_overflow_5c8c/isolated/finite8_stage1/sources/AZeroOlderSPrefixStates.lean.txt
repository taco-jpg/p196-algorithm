import P196.Direct196Overflow.AZeroOlderRPrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED.
Complete input and original-State restrictions for any admissible
predecessor whose output starts 9,9,11. The existing uniform no-growth
theorem is reused, and every finite choice is the original stepChoices.
The same q and the same actualState are retained at all three columns.
-/
namespace Direct196Overflow.AZeroOlderSPrefixStates
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFoldedPredecessorExperiment
open Direct196Overflow.AZeroProductChoiceCompleteness
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroOlderRPrefixObstruction
set_option autoImplicit false
set_option Elab.async false

def nongrowing01 : State := ⟨0,0,1,-1,true⟩
def nongrowing11 : State := ⟨0,1,1,-1,true⟩
def nongrowing10 : State := ⟨0,1,0,-1,true⟩

private theorem first_choices :
    stepChoices (initial 0) 9=[(4,nongrowing01)] := by
  decide

private theorem second_choices :
    stepChoices nongrowing01 9=
      [(9,nongrowing01),(14,nongrowing11)] := by
  decide

private theorem third_after_nine :
    stepChoices nongrowing01 11=[(15,nongrowing11)] := by
  decide

private theorem third_after_fourteen :
    stepChoices nongrowing11 11=[(15,nongrowing10)] := by
  decide

/-- The third output determines both input15 and the complete correlated
state branch; no reverse carry, delay or started flag is discarded. -/
theorem prefix_nine_nine_eleven_complete_predecessor
    (n : Nat) (q : Nat → Nat) (ha : Admissible n q)
    (hfit : 3≤n)
    (h0 : nextColumns q n 0=9)
    (h1 : nextColumns q n 1=9)
    (h2 : nextColumns q n 2=11) :
    carry q n=0 ∧ q 0=4 ∧ q 2=15 ∧
      actualState n q 1=nongrowing01 ∧
      ((q 1=9 ∧ actualState n q 2=nongrowing01 ∧
          actualState n q 3=nongrowing11) ∨
       (q 1=14 ∧ actualState n q 2=nongrowing11 ∧
          actualState n q 3=nongrowing10)) := by
  have noGrowth := prefix_nine_nine_eleven_forces_no_growth
    n q ha hfit h0 h1 h2
  have start : actualState n q 0=initial 0 := by
    simpa only [noGrowth] using actual_initial n q ha
  have choice0 : (q 0,actualState n q 1) ∈
      stepChoices (actualState n q 0) 9 :=
    stepChoices_complete (actualState n q 0) (actualState n q 1) (q 0) 9
      (actual_transition_full n q ha 0 (by omega))
      ((actual_emit_full n q ha 0 (by omega)).trans h0)
  rw [start,first_choices] at choice0
  have firstCut : q 0=4 ∧ actualState n q 1=nongrowing01 := by
    simpa only [List.mem_singleton,Prod.mk.injEq] using choice0
  have choice1 : (q 1,actualState n q 2) ∈
      stepChoices (actualState n q 1) 9 :=
    stepChoices_complete (actualState n q 1) (actualState n q 2) (q 1) 9
      (actual_transition_full n q ha 1 (by omega))
      ((actual_emit_full n q ha 1 (by omega)).trans h1)
  rw [firstCut.2,second_choices] at choice1
  have secondCut :
      (q 1=9 ∧ actualState n q 2=nongrowing01) ∨
      (q 1=14 ∧ actualState n q 2=nongrowing11) := by
    simpa only [List.mem_cons,List.mem_singleton,List.not_mem_nil,
      or_false,Prod.mk.injEq] using choice1
  have choice2 : (q 2,actualState n q 3) ∈
      stepChoices (actualState n q 2) 11 :=
    stepChoices_complete (actualState n q 2) (actualState n q 3) (q 2) 11
      (actual_transition_full n q ha 2 (by omega))
      ((actual_emit_full n q ha 2 (by omega)).trans h2)
  rcases secondCut with nine | fourteen
  · rw [nine.2,third_after_nine] at choice2
    have thirdCut : q 2=15 ∧ actualState n q 3=nongrowing11 := by
      simpa only [List.mem_singleton,Prod.mk.injEq] using choice2
    exact ⟨noGrowth,firstCut.1,thirdCut.1,firstCut.2,Or.inl ⟨nine.1,nine.2,thirdCut.2⟩⟩
  · rw [fourteen.2,third_after_fourteen] at choice2
    have thirdCut : q 2=15 ∧ actualState n q 3=nongrowing10 := by
      simpa only [List.mem_singleton,Prod.mk.injEq] using choice2
    exact ⟨noGrowth,firstCut.1,thirdCut.1,firstCut.2,
      Or.inr ⟨fourteen.1,fourteen.2,thirdCut.2⟩⟩

#print axioms prefix_nine_nine_eleven_complete_predecessor
end Direct196Overflow.AZeroOlderSPrefixStates
