import P196.VerticalStack.PrebadgeFixedObservationPart03

namespace Fusion196.VerticalStack.PrebadgeMacroCorrelation.SplitPart03Audit
open Agent107.FoldedTransducer Agent107.FoldedDFA

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

example :
    (boundedViews 2).all (prefixCovered prefixGroups_2 2) = true :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_coverage_2

#print axioms Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_coverage_2
end Fusion196.VerticalStack.PrebadgeMacroCorrelation.SplitPart03Audit
