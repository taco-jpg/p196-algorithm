import P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules
import P196.FoldedDFAMonitor.Native22CoreFacts.SelectedData

namespace Agent104.DFASafety.Native22ClauseBinding
open NativeCNF Native22CoreFacts
set_option Elab.async false

def coreFacts : Facts where
  positive := selectedPositiveWords
  negative := selectedNegativeWords
  implications := selectedPhysicalEdges
  required := selectedRequiredPrefixes
  forbidden := selectedPrefixExclusions

#print axioms coreFacts
end Agent104.DFASafety.Native22ClauseBinding
