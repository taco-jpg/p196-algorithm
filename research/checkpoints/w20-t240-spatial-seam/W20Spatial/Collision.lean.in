import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-!
An ordered collision interface for two spatial cuts.
The cardinality inequality is the accepted finite-prefix theorem on main.
-/
namespace W20Spatial
set_option autoImplicit false
set_option Elab.async false

theorem fin_collision (n : Nat) (f : Fin (n+1) → Fin n) :
    ∃ i j, i.val < j.val ∧ f i = f j := by
  apply Classical.byContradiction
  intro h
  have hi : ∀ i j, f i = f j → i = j := by
    intro i j he
    by_cases hij : i.val < j.val
    · exact False.elim (h ⟨i,j,hij,he⟩)
    by_cases hji : j.val < i.val
    · exact False.elim (h ⟨j,i,hji,he.symm⟩)
    exact Fin.ext (by omega)
  have hl := Agent104.DFASafety.FinitePrefixCertificate.fin_injective_le (n+1) n f hi
  omega

end W20Spatial

