import P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalWindow
import P196.Direct196Overflow.ZeroGapBSecond

/-! SOURCE_ONLY_UNCOMPILED. Literal original finite grammar membership only. -/
namespace P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalGrammar
open Direct196Overflow
open P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalWindow
set_option autoImplicit false
set_option Elab.async false

theorem finite_word_in_original_s10 :
    finiteWord ∈ ZeroGapBSecond.language 3 ZeroGapBSecond.State.s10 := by
  decide

#print axioms P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalGrammar.finite_word_in_original_s10
end P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalGrammar
