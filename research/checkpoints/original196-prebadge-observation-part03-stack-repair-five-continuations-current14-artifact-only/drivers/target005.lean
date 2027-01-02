import P196.VerticalStack.PrebadgeFixedObservationPart07

namespace Fusion196.VerticalStack.PrebadgeMacroCorrelation.SplitPart07Audit
open Agent107.FoldedTransducer Agent107.FoldedDFA

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

example :
    ∀ b, b ∈ runViews 2 leftRest prefixGroup_2_2 ↔ b ∈ finalGroup_2_2 :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_2_2

example :
    ∀ b, b ∈ runViews 2 rightRest prefixGroup_2_2 ↔ b ∈ finalGroup_2_2 :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_2_2

example :
    ∀ b, b ∈ runViews 2 leftRest prefixGroup_2_3 ↔ b ∈ finalGroup_2_3 :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_2_3

example :
    ∀ b, b ∈ runViews 2 rightRest prefixGroup_2_3 ↔ b ∈ finalGroup_2_3 :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_2_3

end Fusion196.VerticalStack.PrebadgeMacroCorrelation.SplitPart07Audit
