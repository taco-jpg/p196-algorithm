import Std

/-!
Arithmetic sublemmas for asymmetric signed-cap charge and unit-packet pairing.
Draft for Lean 4.19.0; not kernel-checked in the available environment.
No orbit closure or existence claim. The README supplies the exact decimal
concatenation argument that instantiates these integer hypotheses.
-/

namespace AsymmetricBorrowColoredReentry

theorem pal_cap_residue
    (A C P c d H D : Int)
    (hc : c = 0 ∨ c = 1)
    (hp : P % 9 = 1)
    (hH : H = A - d)
    (hD : D = -C + c * P)
    (hpal : H % 9 = D % 9) :
    (A + C - c - d) % 9 = 0 := by
  rcases hc with hc | hc
  · subst c
    simp at hD
    omega
  · subst c
    simp at hD
    omega

theorem robust_cap_barrier
    (A C P c d H D : Int)
    (hc : c = 0 ∨ c = 1)
    (hd : d = 0 ∨ d = 1)
    (hp : P % 9 = 1)
    (hH : H = A - d)
    (hD : D = -C + c * P)
    (hbad : (A + C) % 9 ≠ 0 ∧
      (A + C) % 9 ≠ 1 ∧ (A + C) % 9 ≠ 2) :
    H % 9 ≠ D % 9 := by
  intro heq
  have hh := pal_cap_residue A C P c d H D hc hp hH hD heq
  rcases hc with hc | hc <;> rcases hd with hd | hd <;>
    subst c <;> subst d <;> omega

theorem reverse_add_cap_charge
    (A C P c d H D rH rD A0 C0 : Int)
    (hc : c = 0 ∨ c = 1)
    (hd : d = 0 ∨ d = 1)
    (hp : P % 9 = 1)
    (hH : H = A - d)
    (hD : D = -C + c * P)
    (hrH : rH % 9 = H % 9)
    (hrD : rD % 9 = D % 9)
    (hA0 : A0 = A + rD + c)
    (hC0 : C0 = C - rH + d * P) :
    (A0 + C0 - 2 * (c + d)) % 9 = 0 := by
  rcases hc with hc | hc <;> rcases hd with hd | hd <;>
    subst c <;> subst d <;> simp at hD hC0 <;> omega

theorem one_debt_repayment
    (A0 C0 A1 C1 P alpha beta : Int)
    (hp : P % 9 = 1)
    (hcharge : (A0 + C0) % 9 = 4)
    (ha : 0 ≤ alpha ∧ alpha ≤ 1)
    (hb : 0 ≤ beta ∧ beta ≤ 1)
    (hbudget : alpha + beta ≤ 1)
    (hA : A1 = A0 - beta)
    (hC : C1 = C0 - alpha * P) :
    (A1 + C1) % 9 = 3 ∨ (A1 + C1) % 9 = 4 := by
  have ha' : alpha = 0 ∨ alpha = 1 := by omega
  rcases ha' with ha' | ha'
  · subst alpha
    simp at hC
    omega
  · subst alpha
    simp at hC
    omega

theorem correction_preserves_charge
    (A C u v : Int) :
    (A + 99 * u + C + 99 * v) % 9 = (A + C) % 9 := by
  omega

theorem opposite_unit_digits
    (a b t D D' : Int)
    (hD : D = a - b + 10 * t)
    (hD' : D' = -a - (1-b) + 10 * (1-t)) :
    D' = 9 - D := by
  omega

theorem opposite_unit_reverse_coefficients
    (D D' b t rho rho' : Int)
    (hD : D' = 9 - D)
    (hr : rho = D + t - 10*b)
    (hr' : rho' = D' + (1-t) - 10*(1-b)) :
    rho' = -rho := by
  omega

#print axioms pal_cap_residue
#print axioms robust_cap_barrier
#print axioms reverse_add_cap_charge
#print axioms one_debt_repayment
#print axioms correction_preserves_charge
#print axioms opposite_unit_reverse_coefficients

end AsymmetricBorrowColoredReentry
