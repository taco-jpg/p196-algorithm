import RefinedFuture22ScalarIsolated
namespace P196.Research.RefinedFuture22ScalarIsolatedAudit
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

open P196.Research.RefinedFuture22ScalarIsolated
theorem literal_refined_future22_scalar
    (s q ah bh ch b21 b22 c21 c22 : Nat)
    (hah : ah ≤ 1) (hbh : bh ≤ 1) (hch : ch ≤ 1)
    (hb21 : b21 = (s + 1) % 10 + (12 + (s + (q + ah) / 10) / 10) % 10)
    (hb22 : b22 = (q + (s + 1) / 10) % 10 + (s + (q + ah) / 10) % 10)
    (hc21 : c21 = (b21 + 1) % 10 + (b21 + (b22 + bh) / 10) % 10)
    (hc22 : c22 = (b22 + (b21 + 1) / 10) % 10 + (b22 + bh) % 10)
    (hd21 : c21 % 10 + (c21 + (c22 + ch) / 10) % 10 ≤ 9)
    (hd22 : (c22 + c21 / 10) % 10 + (c22 + ch) % 10 ≤ 9) :
    (s = 6 → q ≠ 1 ∧ q ≠ 2) ∧ (s = 10 → q ≠ 9) :=
  refined_future22_scalar s q ah bh ch b21 b22 c21 c22 hah hbh hch hb21 hb22 hc21 hc22 hd21 hd22

#print axioms literal_refined_future22_scalar
end P196.Research.RefinedFuture22ScalarIsolatedAudit
