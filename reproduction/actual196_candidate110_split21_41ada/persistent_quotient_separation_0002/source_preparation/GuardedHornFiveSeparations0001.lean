import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-! Five additional concrete quotient constraints from the saved 62-state
contradiction forest. All five physical rows were already computed and none
occurs in the retained 3293-row explicit proof catalog or the prior one-row
separation source. The theorem preserves the disjunction of state separations;
it does not promote candidate-only words to genuine seed positives. -/
namespace Agent104.DFASafety.NativeRefinements.GuardedHornFiveSeparations0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def inputWords : List Word := [⟨[13,6,3], some 18⟩, ⟨[18,4], some 18⟩, ⟨[9,17,0], some 18⟩, ⟨[18,2], some 18⟩, ⟨[9,15,0], some 18⟩]
def successorWords : List Word := [⟨[4,10,9,12], none⟩, ⟨[9,13,13], none⟩, ⟨[10,7,8,9], none⟩, ⟨[9,11,11], none⟩, ⟨[10,5,6,9], none⟩]
def badWords : List Word := [⟨[5], none⟩, ⟨[9], none⟩, ⟨[1,5], none⟩, ⟨[11], none⟩, ⟨[11,0], none⟩]
def inputWord (i : Fin 5) : Word := inputWords.getD i.val ⟨[], none⟩
def successorWord (i : Fin 5) : Word := successorWords.getD i.val ⟨[], none⟩
def badWord (i : Fin 5) : Word := badWords.getD i.val ⟨[], none⟩

private theorem all_rows_checked : ∀ i : Fin 5,
    Ready (inputWord i) ∧
    stepWord (inputWord i) = successorWord i ∧
    Ready (badWord i) ∧ FiniteBad (badWord i) ∧
    (inputWord i).center = some 18 ∧
    (successorWord i).center = (badWord i).center := by
  decide +kernel

theorem accepted_input_requires_separation {N : Nat} (M : DFA N)
    (hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)
    (hs : Agent104.DFASafety.FinitePrefixCertificate.Safe M)
    (i : Fin 5) (ha : M.accepts (inputWord i)) :
    M.run M.start (successorWord i).pairs ≠
      M.run M.start (badWord i).pairs := by
  rcases all_rows_checked i with ⟨hr, hstep, hbr, hb, _, ht⟩
  have hout : M.accepts (successorWord i) := by
    rw [← hstep]
    exact ready_step_accepted M hc hr ha
  have hreject : ¬ M.accepts (badWord i) := ready_bad_rejected M hs hbr hb
  intro he
  apply hreject
  change M.final (M.run M.start (badWord i).pairs) (badWord i).center = true
  change M.final (M.run M.start (successorWord i).pairs)
    (successorWord i).center = true at hout
  rw [← ht, ← he]
  exact hout

theorem actual196_five_quotient_splits_required {N : Nat} (M : DFA N)
    (hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)
    (hs : Agent104.DFASafety.FinitePrefixCertificate.Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (i : Fin 5) :
    M.run M.start (inputWord i).pairs ≠ M.run M.start [7] ∨
    M.run M.start (successorWord i).pairs ≠
      M.run M.start (badWord i).pairs := by
  by_cases he : M.run M.start (inputWord i).pairs = M.run M.start [7]
  · right
    apply accepted_input_requires_separation M hc hs i
    have hc0 := (all_rows_checked i).2.2.2.2.1
    change M.final (M.run M.start (inputWord i).pairs) (inputWord i).center = true
    change M.final (M.run M.start [7]) (some 18) = true at hseed
    rw [hc0, he]
    exact hseed
  · exact Or.inl he

#print axioms accepted_input_requires_separation
#print axioms actual196_five_quotient_splits_required
end Agent104.DFASafety.NativeRefinements.GuardedHornFiveSeparations0001
