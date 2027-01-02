import P196.VerticalStack.PrebadgeFixedObservationPart06

namespace Fusion196.VerticalStack.PrebadgeMacroCorrelation.SplitPart06Audit
open Agent107.FoldedTransducer Agent107.FoldedDFA

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

example :
    ∀ b, b ∈ runViews 2 leftRest prefixGroup_2_0 ↔ b ∈ finalGroup_2_0 :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_2_0

example :
    ∀ b, b ∈ runViews 2 rightRest prefixGroup_2_0 ↔ b ∈ finalGroup_2_0 :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_2_0

example :
    ∀ b, b ∈ runViews 2 leftRest prefixGroup_2_1 ↔ b ∈ finalGroup_2_1 :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_2_1

example :
    ∀ b, b ∈ runViews 2 rightRest prefixGroup_2_1 ↔ b ∈ finalGroup_2_1 :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_2_1

end Fusion196.VerticalStack.PrebadgeMacroCorrelation.SplitPart06Audit
