import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

namespace Agent104.DFASafety.Native22CoreFacts.ParentData.Part00
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def parents : Array (Option Nat) := #[none, none, some 366, none, none, none, none, none, none, none, some 425, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 473, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 477, none, none, none, none, some 476, none, none, none, none, none, some 478, none, none, some 779, none, none, none, some 409, none, none, none, some 792, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 1015, some 807, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 510, none, none, none, some 432, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 406, none, none, none, none, none, none, none, none, none, some 204, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 12, none, none, none, none, none, none, none, none, none, some 832, none, none, none, none, some 392, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 687, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 481, none, none, none, none, none, none, some 73, some 70, none, some 76, some 68, some 70, some 1176, some 74, none, some 110, none, some 124, none, some 122, some 672, some 129, some 84]

theorem parent_count : parents.size = 256 := by
  decide +kernel

#print axioms parent_count
end Agent104.DFASafety.Native22CoreFacts.ParentData.Part00
