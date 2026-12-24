import P196.FoldedDFAMonitor.Native22CoreFacts.Data

namespace Agent104.DFASafety.Native22CoreFacts.Checks.Part081
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem entries_checked : ∀ j : Fin 32,
    EntryValid wordAt (3527 + j.val) (parentAt (3527 + j.val)) := by
  decide +kernel

#print axioms entries_checked
end Agent104.DFASafety.Native22CoreFacts.Checks.Part081
