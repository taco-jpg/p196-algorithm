import P196.Direct196Nongrowth.Prefix1715PortModel
open P196.Direct196Nongrowth.Prefix1715PortModel
set_option autoImplicit false

example : ∃ c : List PortEdge, c ≠ [] ∧
      chainValid [1,7,15,10] c = true ∧
      chainEnd [1,7,15,10] c = [1,7,15,10] := model_fourth10_cycle

#print axioms P196.Direct196Nongrowth.Prefix1715PortModel.model_fourth10_cycle

example : ∃ p c : List PortEdge,
      chainValid [1,7,15,11] p = true ∧
      chainEnd [1,7,15,11] p = [1,7,15,10] ∧
      c ≠ [] ∧ chainValid [1,7,15,10] c = true ∧
      chainEnd [1,7,15,10] c = [1,7,15,10] := model_fourth11_reaches_cycle

#print axioms P196.Direct196Nongrowth.Prefix1715PortModel.model_fourth11_reaches_cycle

example : ∃ p c : List PortEdge,
      chainValid [1,7,15,14] p = true ∧
      chainEnd [1,7,15,14] p = [1,7,15,10] ∧
      c ≠ [] ∧ chainValid [1,7,15,10] c = true ∧
      chainEnd [1,7,15,10] c = [1,7,15,10] := model_fourth14_reaches_cycle

#print axioms P196.Direct196Nongrowth.Prefix1715PortModel.model_fourth14_reaches_cycle
