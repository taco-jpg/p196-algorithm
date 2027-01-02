import P196.OriginalCountObserver.ClockedRankWindowBoundary

#check P196.OriginalCountObserver.ClockedRankWindowBoundary.actualWord
#check P196.OriginalCountObserver.ClockedRankWindowBoundary.clockRank
#check P196.OriginalCountObserver.ClockedRankWindowBoundary.Vertex
#check P196.OriginalCountObserver.ClockedRankWindowBoundary.windowDepth
#check P196.OriginalCountObserver.ClockedRankWindowBoundary.Window
#check P196.OriginalCountObserver.ClockedRankWindowBoundary.Selector
#check P196.OriginalCountObserver.ClockedRankWindowBoundary.SafeSelector
#check P196.OriginalCountObserver.ClockedRankWindowBoundary.clocked_selector_counteredge
#check P196.OriginalCountObserver.ClockedRankWindowBoundary.safe_selector_not_forward_closed

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalCountObserver.ClockedRankWindowBoundary

example : Nat → Word := actualWord
example : Word → Nat := clockRank
example : Nat → Word → Prop := Vertex
example : Nat → Word → Nat := windowDepth
example : Nat → Word → Prop := Window
example : Nat → Word → Prop := Selector
example : Nat → Word → Prop := SafeSelector

example :
    ∃ u v : Word,
      stepWord u = v ∧
      SafeSelector 295 u ∧ Selector 296 v ∧ FiniteBad v ∧
      clockRank v = 239 ∧ windowDepth 296 v = 230 ∧
      296 - windowDepth 296 v = 66 :=
  clocked_selector_counteredge

example :
    ¬ (∀ k w, SafeSelector k w →
      SafeSelector (k + 1) (stepWord w)) :=
  safe_selector_not_forward_closed
