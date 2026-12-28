import RefinedForwardBoundIsolated
namespace P196.Research.RefinedForwardBoundIsolatedAudit
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

open P196.Research.RefinedForwardBoundIsolated
theorem literal_refined_forward_bound_scalar
    (u a21 a22 p21 p22 x ah ph : Nat)
    (ha22 : a22 ≤ 18) (hah : ah ≤ 1) (hph : ph ≤ 1)
    (ha21 : a21 + 2 = u) (hp21 : p21 = u + 8)
    (hp22 : p22 = a22 % 10 + (a21 + (a22 + ah) / 10) % 10)
    (hx : x = (p22 + 1) % 10 + (p21 + (p22 + ph) / 10) % 10) :
    (u = 7 → 5 ≤ x ∧ x ≤ 14) ∧
      (u = 8 → 6 ≤ x ∧ x ≤ 15) :=
  refined_forward_bound_scalar u a21 a22 p21 p22 x ah ph ha22 hah hph ha21 hp21 hp22 hx

#print axioms literal_refined_forward_bound_scalar
end P196.Research.RefinedForwardBoundIsolatedAudit
