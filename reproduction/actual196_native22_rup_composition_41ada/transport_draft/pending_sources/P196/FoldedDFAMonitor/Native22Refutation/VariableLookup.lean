import P196.FoldedDFAMonitor.Native22Refutation.CoreData
import Init.Data.List.Lemmas
import Init.Data.Array.Lemmas
import P196.FoldedDFAMonitor.Native22Refutation.ChunkedLookup

namespace Agent104.DFASafety.Native22Refutation.LookupRepair

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def variableChunks : List (Nat × List Nat) :=
  [(256, variableBlock000), (256, variableBlock001), (256, variableBlock002), (256, variableBlock003), (256, variableBlock004), (256, variableBlock005), (256, variableBlock006), (256, variableBlock007), (256, variableBlock008), (256, variableBlock009), (256, variableBlock010), (256, variableBlock011), (256, variableBlock012), (256, variableBlock013), (256, variableBlock014), (256, variableBlock015), (256, variableBlock016), (256, variableBlock017), (256, variableBlock018), (256, variableBlock019), (256, variableBlock020), (256, variableBlock021), (256, variableBlock022), (256, variableBlock023), (256, variableBlock024), (256, variableBlock025), (256, variableBlock026), (256, variableBlock027), (256, variableBlock028), (256, variableBlock029), (256, variableBlock030), (256, variableBlock031), (256, variableBlock032), (256, variableBlock033), (256, variableBlock034), (256, variableBlock035), (256, variableBlock036), (256, variableBlock037), (256, variableBlock038), (256, variableBlock039), (256, variableBlock040), (256, variableBlock041), (256, variableBlock042), (256, variableBlock043), (256, variableBlock044), (256, variableBlock045), (256, variableBlock046), (31, variableBlock047)]

private theorem lengths_checked :
    variableChunks.all (fun c => decide (c.1 = c.2.length)) = true := by
  decide +kernel

theorem variableChunks_valid : ∀ c ∈ variableChunks, c.1 = c.2.length := by
  simpa only [List.all_eq_true, decide_eq_true_eq] using lengths_checked

theorem dimacsVariables_eq_chunks :
    dimacsVariables = (variableChunks.flatMap Prod.snd).toArray := by
  rw [List.flatMap_def]
  unfold dimacsVariables variableChunks
  rfl

private theorem natArrayLookup_eq (a : Array Nat) (i : Nat) :
    (if h : i < a.size then a[i] - 1 else 0) = a[i]?.getD 0 - 1 := by
  by_cases h : i < a.size
  · simp [h, Array.getElem?_eq_getElem h]
  · simp [h, Array.getElem?_eq_none (Nat.le_of_not_lt h)]

def fastOriginalVariable (v : Nat) : Nat :=
  (chunkedLookup variableChunks v).getD 0 - 1

theorem originalVariable_eq_fast (v : Nat) :
    originalVariable v = fastOriginalVariable v := by
  unfold originalVariable fastOriginalVariable
  rw [chunkedLookup_eq_flatMap variableChunks v variableChunks_valid]
  rw [← List.getElem?_toArray, ← dimacsVariables_eq_chunks]
  exact natArrayLookup_eq dimacsVariables v

#print axioms variableChunks_valid
#print axioms dimacsVariables_eq_chunks
#print axioms originalVariable_eq_fast
end Agent104.DFASafety.Native22Refutation.LookupRepair
