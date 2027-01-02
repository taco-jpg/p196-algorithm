import P196.VerticalStack.PrebadgeFixedObservationPart01

namespace Fusion196.VerticalStack.PrebadgeMacroCorrelation.SplitPart01Audit
open Agent107.FoldedTransducer Agent107.FoldedDFA

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

example (a : CausalView) : List CausalView → Bool :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.containsView a

example (a : CausalView) (xs : List CausalView) :
    containsView a xs = true ↔ a ∈ xs :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.containsView_exact a xs

example : List CausalView → List CausalView :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.dedupViews

example (a : CausalView) (xs : List CausalView) :
    a ∈ dedupViews xs ↔ a ∈ xs :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.mem_dedupViews a xs

example (k : Nat) : List Nat → List CausalView → List CausalView :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.runViews k

example (k : Nat) (ps : List Nat) {xs ys : List CausalView}
    (h : ∀ a, a ∈ xs ↔ a ∈ ys) :
    ∀ b, b ∈ runViews k ps xs ↔ b ∈ runViews k ps ys :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.runViews_congr k ps xs ys h

example (k : Nat) (ps : List Nat) {xs ys : List CausalView}
    (h : ∀ a, a ∈ xs ↔ a ∈ ys) :
    ∀ b, b ∈ numericCausalRun k ps xs ↔ b ∈ numericCausalRun k ps ys :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.numericCausalRun_congr k ps xs ys h

example (k : Nat) (ps : List Nat) (xs : List CausalView)
    (b : CausalView) :
    b ∈ runViews k ps xs ↔ b ∈ numericCausalRun k ps xs :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.runViews_membership k ps xs b

example (k : Nat) (ps qs : List Nat) (xs : List CausalView) :
    runViews k (ps ++ qs) xs = runViews k qs (runViews k ps xs) :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.runViews_append k ps qs xs

example {k : Nat} {ps : List Nat} {a b : CausalView}
    (hp : ∀ p ∈ ps, p < 44) (ha : CausalViewBound k a) :
    b ∈ runViews k ps [a] ↔ CausalTrace k (ps.map portCode) a b :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.runViews_singleton_exact k ps a b hp ha

example (xs ys : List CausalView) : Bool :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.sameViews xs ys

example (xs ys : List CausalView) :
    sameViews xs ys = true ↔ ∀ a, a ∈ xs ↔ a ∈ ys :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.sameViews_exact xs ys

example : Nat → List (List Nat) :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.digitWords

example (n : Nat) (xs : List Nat) :
    xs ∈ digitWords n ↔ xs.length = n ∧ DigitBound xs :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.digitWords_complete n xs

example : List (Option Nat) :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.boundedCenters

example (c : Option Nat) :
    c ∈ boundedCenters ↔ CenterBound c :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.boundedCenters_complete c

example (k : Nat) : List CausalView :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.boundedViews k

example {k : Nat} {v : CausalView}
    (hv : CausalViewBound k v) : v ∈ boundedViews k :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.boundedViews_complete k v hv

example (groups : List (List CausalView)) (k : Nat) (v : CausalView) : Bool :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefixCovered groups k v

example {groups : List (List CausalView)} {k : Nat} {v : CausalView}
    (h : prefixCovered groups k v = true) :
    ∃ xs ∈ groups, ∀ a, a ∈ runViews k commonPrefix [v] ↔ a ∈ xs :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefixCovered_exact groups k v h

example (k : Nat) (xs : List CausalView) : Bool :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffixAgrees k xs

example {groups : List (List CausalView)} {k : Nat}
    (hc : (boundedViews k).all (prefixCovered groups k) = true)
    (hs : groups.all (suffixAgrees k) = true)
    {v : CausalView} (hv : CausalViewBound k v) (z : CausalView) :
    CausalTrace k leftPorts v z ↔ CausalTrace k rightPorts v z :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.causal_relation_of_coverage groups k hc hs v hv z

example (k : Nat) (ps qs : List Nat) (xs ys zs : List CausalView)
    (h1 : ∀ b, b ∈ runViews k ps xs ↔ b ∈ ys)
    (h2 : ∀ b, b ∈ runViews k qs ys ↔ b ∈ zs) :
    ∀ b, b ∈ runViews k (ps ++ qs) xs ↔ b ∈ zs :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.runViews_chain k ps qs xs ys zs h1 h2

example : List CausalView :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefixGroup_0_0

example : List CausalView :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.finalGroup_0_0

example : List CausalView :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefixGroup_0_1

example : List CausalView :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.finalGroup_0_1

example : List (List CausalView) :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefixGroups_0

example :
    (boundedViews 0).all (prefixCovered prefixGroups_0 0) = true :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_coverage_0

example : List CausalView :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefixGroup_1_0

example : List CausalView :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.finalGroup_1_0

example : List CausalView :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefixGroup_1_1

example : List CausalView :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.finalGroup_1_1

example : List (List CausalView) :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefixGroups_1

example :
    (boundedViews 1).all (prefixCovered prefixGroups_1 1) = true :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_coverage_1

example : List CausalView :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefixGroup_2_0

example : List CausalView :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.finalGroup_2_0

example : List CausalView :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefixGroup_2_1

example : List CausalView :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.finalGroup_2_1

example : List CausalView :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefixGroup_2_2

example : List CausalView :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.finalGroup_2_2

example : List CausalView :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefixGroup_2_3

example : List CausalView :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.finalGroup_2_3

example : List (List CausalView) :=
  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefixGroups_2

end Fusion196.VerticalStack.PrebadgeMacroCorrelation.SplitPart01Audit
