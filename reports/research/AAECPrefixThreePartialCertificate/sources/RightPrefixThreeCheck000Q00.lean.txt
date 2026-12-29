import P196.UniformCapGluing.RightPrefixThreeDivision
namespace N76RightPrefixThree.Table
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
/-- Fixed third coefficient q=0 of kind0. The remaining18 slices are not asserted. -/
theorem check000_q00 :
    ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      KindStep (kinds.getD 0 default) a b 0 e beta := by
  have h : ∀ (a b : Fin 19) (e : Fin 1) (beta : Fin 2),
      DivKindStep (kinds.getD 0 default) a b 0 e beta := by
    decide +kernel
  intro a b e beta
  exact (kindStep_iff_div (kinds.getD 0 default) a b 0 e beta).mpr (h a b e beta)
#print axioms check000_q00
end N76RightPrefixThree.Table

