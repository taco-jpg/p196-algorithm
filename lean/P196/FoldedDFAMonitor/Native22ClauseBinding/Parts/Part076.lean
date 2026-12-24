import P196.FoldedDFAMonitor.Native22ClauseBinding.NumericBindings
import P196.FoldedDFAMonitor.Native22ClauseBinding.Facts
import P196.FoldedDFAMonitor.Native22Refutation.CoreData
import P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules

namespace Agent104.DFASafety.Native22ClauseBinding
open Agent104.DFASafety.NativeCNF
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rules076 : List (Rule 22) := [
  Rule.closureShort ⟨41, by decide⟩ ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨19, by decide⟩ ⟨15, by decide⟩,
  Rule.closureShort ⟨41, by decide⟩ ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨19, by decide⟩ ⟨18, by decide⟩,
  Rule.closureShort ⟨41, by decide⟩ ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨19, by decide⟩ ⟨20, by decide⟩,
  Rule.closureShort ⟨41, by decide⟩ ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨19, by decide⟩ ⟨21, by decide⟩,
  Rule.closureLong ⟨41, by decide⟩ ⟨9, by decide⟩ ⟨0, by decide⟩ ⟨13, by decide⟩ ⟨14, by decide⟩ ⟨12, by decide⟩ ⟨20, by decide⟩,
  Rule.closureLong ⟨41, by decide⟩ ⟨9, by decide⟩ ⟨0, by decide⟩ ⟨13, by decide⟩ ⟨14, by decide⟩ ⟨12, by decide⟩ ⟨21, by decide⟩
]


theorem rules076_checked : rules076.all (Rule.check coreFacts) = true := by
  decide +kernel

theorem block076_matches :
    Native22Refutation.selectedBlock076.relabel label = rules076.map Rule.clause := by
  decide +kernel

#print axioms rules076_checked
#print axioms block076_matches
end Agent104.DFASafety.Native22ClauseBinding
