import Std

/-! Local integer carry lemmas for the paper in README.md.
Uncompiled draft, not a canonical import and not a kernel verification claim.
The variables are ordinary folded cut bits and decimal digits. -/

namespace Opp9ContactPeriod3

theorem growthNineCut
    (l h l' h' x x' q : Int)
    (hl : 0 ≤ l ∧ l ≤ 1) (hh : 0 ≤ h ∧ h ≤ 1)
    (hl' : 0 ≤ l' ∧ l' ≤ 1) (hh' : 0 ≤ h' ∧ h' ≤ 1)
    (hx : 0 ≤ x ∧ x ≤ 9) (hx' : 0 ≤ x' ∧ x' ≤ 9)
    (hq : 0 ≤ q ∧ q ≤ 18)
    (ha : q = x - l + 10 * l')
    (hb : q + h' - 10 * h = 9 - x') :
    (x-l+h = -1 ∧ x'-l'+h' = -1 ∧ q = 9) ∨
    (x-l+h = 10 ∧ x'-l'+h' = 10 ∧ q = 9) ∨
    (0 ≤ x-l+h ∧ x-l+h ≤ 9 ∧
      0 ≤ x'-l'+h' ∧ x'-l'+h' ≤ 9 ∧
      (x-l+h)+(x'-l'+h') = 9) := by
  omega

theorem oddComplementCycleImpossible
    (z : Nat → Int) (k : Nat)
    (hs : ∀ i : Nat, z i + z (i+1) = 9)
    (hc : z (2*k+1) = z 0) : False := by
  have he : ∀ j : Nat, z (2*j) = z 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := hs (2*j)
      have h2 := hs (2*j+1)
      rw [show 2 * (j+1) = (2*j+1)+1 by omega]
      omega
  have h1 := hs (2*k)
  have h2 := he k
  omega

theorem flatTwoNonNineNoCollapse
    (x a b : Int) (hx : 0 ≤ x ∧ x ≤ 8)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hab : a = b) : 2*x+a+b ≠ 9 := by
  omega

end Opp9ContactPeriod3
