import P196.VerticalStack.PrebadgeFixedObservationPart04

namespace Fusion196.VerticalStack.PrebadgeMacroCorrelation.SplitPart04Audit
open Agent107.FoldedTransducer Agent107.FoldedDFA

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

example :
    ∀ b, b ∈ runViews 0 leftRest prefixGroup_0_0 ↔ b ∈ finalGroup_0_0 :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_0_0

example :
    ∀ b, b ∈ runViews 0 rightRest prefixGroup_0_0 ↔ b ∈ finalGroup_0_0 :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_0_0

example :
    ∀ b, b ∈ runViews 0 leftRest prefixGroup_0_1 ↔ b ∈ finalGroup_0_1 :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_0_1

example :
    ∀ b, b ∈ runViews 0 rightRest prefixGroup_0_1 ↔ b ∈ finalGroup_0_1 :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_0_1

end Fusion196.VerticalStack.PrebadgeMacroCorrelation.SplitPart04Audit
