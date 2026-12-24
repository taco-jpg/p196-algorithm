import P196.ResidualCylinder10.Kernel00
import P196.ResidualCylinder10.Kernel01
import P196.ResidualCylinder10.Kernel02
import P196.ResidualCylinder10.Kernel03
import P196.ResidualCylinder10.Kernel04
import P196.ResidualCylinder10.Kernel05
import P196.ResidualCylinder10.Kernel06
import P196.ResidualCylinder10.Kernel07
import P196.ResidualCylinder10.Kernel08
import P196.ResidualCylinder10.Kernel09
import P196.ResidualCylinder10.Kernel10
import P196.ResidualCylinder10.Kernel11
import P196.ResidualCylinder10.Kernel12
import P196.ResidualCylinder10.Kernel13
import P196.ResidualCylinder10.Kernel14
import P196.ResidualCylinder10.Kernel15
import P196.ResidualCylinder10.Kernel16
import P196.ResidualCylinder10.Kernel17
import P196.ResidualCylinder10.Kernel18

namespace P196ResidualCylinder10.FiniteKernel
set_option Elab.async false

/-- Kernel-checked failure certificates for exactly the57 frozen roots. -/
theorem certificates : ∀ a : Fin 19, ∀ b : Fin 3, Certificate a.val b.val := by
  intro a b
  rcases a with ⟨a,ha⟩
  have hc : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 := by omega
  rcases hc with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst a; exact certificate_00 b
  · subst a; exact certificate_01 b
  · subst a; exact certificate_02 b
  · subst a; exact certificate_03 b
  · subst a; exact certificate_04 b
  · subst a; exact certificate_05 b
  · subst a; exact certificate_06 b
  · subst a; exact certificate_07 b
  · subst a; exact certificate_08 b
  · subst a; exact certificate_09 b
  · subst a; exact certificate_10 b
  · subst a; exact certificate_11 b
  · subst a; exact certificate_12 b
  · subst a; exact certificate_13 b
  · subst a; exact certificate_14 b
  · subst a; exact certificate_15 b
  · subst a; exact certificate_16 b
  · subst a; exact certificate_17 b
  · subst a; exact certificate_18 b

end P196ResidualCylinder10.FiniteKernel

#print axioms P196ResidualCylinder10.FiniteKernel.certificates
