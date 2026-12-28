import Lean.Elab.Tactic.Omega

namespace P196.Research.MiddleRowSupportIsolated
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

def TwentiethMiddleRows (u20 q19 q20 cu ct cr : Nat) : Prop :=
  (u20 = 11 ∧ q19 = 16 ∧ q20 = 11 ∧ cu = 0 ∧ ct = 1 ∧ cr = 0) ∨
  (u20 = 11 ∧ q19 = 16 ∧ q20 = 12 ∧ cu = 0 ∧ ct = 1 ∧ cr = 1) ∨
  (u20 = 11 ∧ q19 = 16 ∧ q20 = 13 ∧ cu = 1 ∧ ct = 0 ∧ cr = 0) ∨
  (u20 = 12 ∧ q19 = 16 ∧ q20 = 9 ∧ cu = 0 ∧ ct = 1 ∧ cr = 0) ∨
  (u20 = 12 ∧ q19 = 16 ∧ q20 = 18 ∧ cu = 0 ∧ ct = 0 ∧ cr = 1) ∨
  (u20 = 12 ∧ q19 = 17 ∧ q20 = 1 ∧ cu = 1 ∧ ct = 0 ∧ cr = 0) ∨
  (u20 = 12 ∧ q19 = 17 ∧ q20 = 2 ∧ cu = 1 ∧ ct = 0 ∧ cr = 1) ∨
  (u20 = 13 ∧ q19 = 17 ∧ q20 = 6 ∧ cu = 0 ∧ ct = 0 ∧ cr = 1) ∨
  (u20 = 13 ∧ q19 = 17 ∧ q20 = 10 ∧ cu = 1 ∧ ct = 0 ∧ cr = 1)

private theorem middle_row_support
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
    TwentiethMiddleRows x q19 q a b c := by
  have hx : x = 11 ∨ x = 12 ∨ x = 13 := by
    clear ha hb hc hv hw hq h19 hF16 hF17 hNotAB hNotZero
    omega
  have hA : a = 0 ∨ a = 1 := by
    clear hxlo hxhi hb hc hv hw hq h19 hF16 hF17 hNotAB hNotZero hx
    omega
  have hB : b = 0 ∨ b = 1 := by
    clear hxlo hxhi ha hc hv hw hq h19 hF16 hF17 hNotAB hNotZero hx hA
    omega
  have hC : c = 0 ∨ c = 1 := by
    clear hxlo hxhi ha hb hv hw hq h19 hF16 hF17 hNotAB hNotZero hx hA hB
    omega
  rcases hx with rfl | rfl | rfl <;>
    rcases hA with rfl | rfl <;>
    rcases hB with rfl | rfl <;>
    rcases hC with rfl | rfl <;>
    subst v w q q19 <;>
    simp_all [TwentiethMiddleRows]


theorem checked_middle_row_support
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
    TwentiethMiddleRows x q19 q a b c :=
  middle_row_support x q19 v w q a b c hxlo hxhi ha hb hc hv hw hq h19 hF16 hF17 hNotAB hNotZero

#print axioms checked_middle_row_support
end P196.Research.MiddleRowSupportIsolated
