import P196.VerticalStack.PrebadgeFixedObservationPart05

namespace Fusion196.VerticalStack.PrebadgeMacroCorrelation.SplitPart05Audit
open Agent107.FoldedTransducer Agent107.FoldedDFA

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

example :
    ∀ b, b ∈ runViews 1 leftRest prefixGroup_1_0 ↔ b ∈ finalGroup_1_0 :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_1_0

example :
    ∀ b, b ∈ runViews 1 rightRest prefixGroup_1_0 ↔ b ∈ finalGroup_1_0 :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_1_0

example :
    ∀ b, b ∈ runViews 1 leftRest prefixGroup_1_1 ↔ b ∈ finalGroup_1_1 :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_1_1

example :
    ∀ b, b ∈ runViews 1 rightRest prefixGroup_1_1 ↔ b ∈ finalGroup_1_1 :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_1_1

end Fusion196.VerticalStack.PrebadgeMacroCorrelation.SplitPart05Audit
