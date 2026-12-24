import P196.N228RootPrefix818.MinimumWidth
import P196.N228RootPrefix818.Exclusion

namespace N228RootPrefix818
set_option Elab.async false
set_option maxHeartbeats 1000000

/-- The incoming physical border supplies the width needed by the two
actual-coefficient refreshes in the opening certificate. -/
theorem first228_no_prefix818 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val)≠[8,18]++T := by
  intro hroot
  have hw := first228_prefix818_minimum_width Q h k T hroot
  exact first228_no_prefix818_width_four Q h k T hw hroot

#print axioms first228_no_prefix818
end N228RootPrefix818
