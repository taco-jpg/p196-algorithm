import P196.Boundaries.Scalar240.WidthBounds.WidthFive
import P196.Boundaries.Scalar240.SavedCandidates.SavedPrefixCap

/-! The established minimum width removes the remaining width premise
from exclusion of the eight particular saved triple sequences. -/
namespace W20ScalarT240.ExceptionalPrefix
set_option autoImplicit false
set_option Elab.async false

/-- This excludes the saved representatives, not their head masks or all
three-column paths with those masks. -/
theorem caps_saved_trace_impossible_of_caps
    (width : Nat) (rows : List (List Nat)) (m : Fin 8)
    (h : capsB width rows = true)
    (htrace : ∀ t : Nat, t < 240 →
      (rows.getD t []).take 3 =
        OuterTriple.coeffPrefix ((OuterTriple.traceFor m.val).getD t default)) :
    False :=
  caps_saved_trace_impossible width rows m (caps_width_five width rows h) h htrace

#print axioms caps_saved_trace_impossible_of_caps
end W20ScalarT240.ExceptionalPrefix

