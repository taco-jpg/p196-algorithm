import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix18_17.MinimumWidth
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix18_17.Exclusion

namespace N228RootPrefix1817
set_option Elab.async false
set_option maxHeartbeats 1000000

/-- The actual incoming edge supplies the width needed by the refreshed
opening obstruction, so no external width assumption remains. -/
theorem first228_no_prefix1817_all_widths (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val) ≠ [18,17]++T := by
  intro hroot
  have hw := first228_prefix1817_min_width Q h k T hroot
  have he := N76LiteralBridge.AlternatingCharge.first228_width Q h (76*k.val) (by omega)
  have hwidth : 4 ≤ (Q 0).length := by omega
  exact first228_no_prefix1817 Q h hwidth k T hroot

#print axioms first228_no_prefix1817_all_widths
end N228RootPrefix1817
