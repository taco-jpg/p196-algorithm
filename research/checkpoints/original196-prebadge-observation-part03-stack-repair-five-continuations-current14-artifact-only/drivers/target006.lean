import P196.VerticalStack.PrebadgeFixedObservation

namespace Fusion196.VerticalStack.PrebadgeMacroCorrelation.SplitPart08Audit
open Agent107.FoldedTransducer Agent107.FoldedDFA

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

example : prefixGroups_0.all (suffixAgrees 0) = true :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_agreement_0

example : prefixGroups_1.all (suffixAgrees 1) = true :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_agreement_1

example : prefixGroups_2.all (suffixAgrees 2) = true :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_agreement_2

example (k : Nat) (hk : k ≤ 2)
    (v : CausalView) (hv : CausalViewBound k v) (z : CausalView) :
    CausalTrace k leftPorts v z ↔ CausalTrace k rightPorts v z :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.complete_causal_relations_equal k hk v hv z

example : Array (Array Nat) :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.rawTableD

example : Array (Array Nat) :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.rawTableH

example (table : Array (Array Nat)) (q a : Nat) : Nat :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.rawStep table q a

example (table : Array (Array Nat)) : Nat → List Nat → Nat :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.rawRun table

example (table : Array (Array Nat)) (xs : List Nat) : List Nat :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.rawMap table xs

example : rawMap rawTableD leftCodes = rawMap rawTableD rightCodes :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.raw_D_transform_equal

example : rawMap rawTableH leftCodes = rawMap rawTableH rightCodes :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.raw_H_transform_equal

example :
    rawRun rawTableD 1 (leftCodes ++ [44]) = 23 ∧
    rawRun rawTableD 1 (rightCodes ++ [44]) = 23 ∧
    rawRun rawTableH 1 (leftCodes ++ [44]) = 4 ∧
    rawRun rawTableH 1 (rightCodes ++ [44]) = 4 :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.proper_terminal_badge

example (xs ys : List Nat) (badgeX badgeY : Nat) : Prop :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.CurrentObserverEquivalent xs ys badgeX badgeY

example :
    CurrentObserverEquivalent leftCodes rightCodes 44 44 :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.current_observer_equal

example :
    CausalTrace 2 leftPorts (.full [] none) (.truncated [9,5]) :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.left_input_depth_two

example (ps : List State) : Prop :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.HasSameTwoLowScans ps

example : HasSameTwoLowScans rightPorts :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.right_has_same_two_low_scans

example : ¬ HasSameTwoLowScans leftPorts :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.left_lacks_same_two_low_scans

example :
    CurrentObserverEquivalent leftCodes rightCodes 44 44 ∧
    (∃ ini ps, initStack ini ∧ Column ini 7 ps 9 ∧
      Scan (.center (some 18)) ps (.pair 2) leftPorts) ∧
    CausalTrace 2 leftPorts (.full [] none) (.truncated [9,5]) ∧
    CausalTrace 2 rightPorts (.full [] none) (.truncated [9,5]) ∧
    ¬ HasSameTwoLowScans leftPorts ∧ HasSameTwoLowScans rightPorts :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.current_observer_loses_same_successor_correlation

end Fusion196.VerticalStack.PrebadgeMacroCorrelation.SplitPart08Audit


#print axioms Fusion196.VerticalStack.PrebadgeMacroCorrelation.complete_causal_relations_equal

#print axioms Fusion196.VerticalStack.PrebadgeMacroCorrelation.raw_D_transform_equal

#print axioms Fusion196.VerticalStack.PrebadgeMacroCorrelation.raw_H_transform_equal

#print axioms Fusion196.VerticalStack.PrebadgeMacroCorrelation.proper_terminal_badge

#print axioms Fusion196.VerticalStack.PrebadgeMacroCorrelation.current_observer_equal

#print axioms Fusion196.VerticalStack.PrebadgeMacroCorrelation.left_input_depth_two

#print axioms Fusion196.VerticalStack.PrebadgeMacroCorrelation.right_has_same_two_low_scans

#print axioms Fusion196.VerticalStack.PrebadgeMacroCorrelation.left_lacks_same_two_low_scans

#print axioms Fusion196.VerticalStack.PrebadgeMacroCorrelation.current_observer_loses_same_successor_correlation
