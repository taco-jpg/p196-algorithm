import MiddleRowSupportIsolated

namespace P196.Research.MiddleRowSupportIsolatedAudit
open P196.Research.MiddleRowSupportIsolated
set_option autoImplicit false
set_option Elab.async false

theorem literal
    (x q19 v w q a b c : Nat)
    (hxlo : 11 ≤ x) (hxhi : x ≤ 13)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hv : v = x % 10 + (x + a) % 10)
    (hw : w = v % 10 + (v + b) % 10)
    (hq : q = (w + 1) % 10 + (w + c) % 10)
    (h19 : q19 = 16 + (w + c) / 10)
    (hF16 : q19 = 16 → q ≠ 10 ∧ q ≠ 14 ∧ q ≠ 15)
    (hF17 : q19 = 17 → q ≠ 0 ∧ q ≠ 4 ∧ q ≠ 5 ∧
      q ≠ 7 ∧ q ≠ 8 ∧ q ≠ 9)
    (hNotAB : ¬ (a = 1 ∧ b = 1))
    (hNotZero : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    ((x = 11 ∧ q19 = 16 ∧ q = 11 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
  (x = 11 ∧ q19 = 16 ∧ q = 12 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
  (x = 11 ∧ q19 = 16 ∧ q = 13 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
  (x = 12 ∧ q19 = 16 ∧ q = 9 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
  (x = 12 ∧ q19 = 16 ∧ q = 18 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
  (x = 12 ∧ q19 = 17 ∧ q = 1 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
  (x = 12 ∧ q19 = 17 ∧ q = 2 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
  (x = 13 ∧ q19 = 17 ∧ q = 6 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
  (x = 13 ∧ q19 = 17 ∧ q = 10 ∧ a = 1 ∧ b = 0 ∧ c = 1)) :=
  checked_middle_row_support x q19 v w q a b c hxlo hxhi ha hb hc hv hw hq h19 hF16 hF17 hNotAB hNotZero
#print axioms literal
end P196.Research.MiddleRowSupportIsolatedAudit
