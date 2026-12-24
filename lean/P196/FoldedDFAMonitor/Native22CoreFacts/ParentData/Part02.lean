import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

namespace Agent104.DFASafety.Native22CoreFacts.ParentData.Part02
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def parents : Array (Option Nat) := #[none, some 808, some 812, some 815, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 901, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 1084, some 184, none, none, none, none, some 1196, none, none, none, some 408, some 425, some 422, none, some 437, some 1062, some 443, none, none, none, none, some 449, none, none, none, none, some 365, none, none, none, some 854, none, some 367, some 370, none, none, none, none, none, none, none, none, none, none, some 424, some 434, some 438, some 437, none, none, none, none, some 435, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 166, none, none, some 217, some 1222, none, some 364, none, none, none, none, none, none, none, none, none, none, none, none, some 107, none, none, none, none, none, none, none, none, none, some 154, some 153, some 152, none, none, some 1597, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some 564, some 1237, some 1239, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]

theorem parent_count : parents.size = 256 := by
  decide +kernel

#print axioms parent_count
end Agent104.DFASafety.Native22CoreFacts.ParentData.Part02
