import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

namespace Agent104.DFASafety.Native22CoreFacts.ParentData.Part18
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def parents : Array (Option Nat) := #[some 5539, some 5540, some 5541, some 5542, some 5543, some 5544, some 5545, some 5546, some 5547, some 5548, some 5549, some 5550, some 5551, some 5552, some 5553, some 5554, some 5556, some 5557, some 5558, some 5560, some 5561, some 5562, some 5563, some 5564, some 5565, some 5566, some 5567, some 5569]

theorem parent_count : parents.size = 28 := by
  decide +kernel

#print axioms parent_count
end Agent104.DFASafety.Native22CoreFacts.ParentData.Part18
