import P196.Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn

namespace Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumnFullAudit

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn

set_option autoImplicit false
set_option Elab.async false

example (P : Nat) (g : Nat → Nat) :
    FourthGuardCases P g ↔
      ((carry g (P - 3) = 0 ∧
    carry (nextColumns g P) (P - 2) = 1 ∧
    ((g 3 ≤ 4 ∧
      LowSource (g 4 % 10 + g 3 + carry g (P - 4)) ∧
      ((g 4 % 10 + g 3 + carry g (P - 4) = 4 ∨
        g 4 % 10 + g 3 + carry g (P - 4) = 14) →
        carry (nextColumns g P) (P - 4) = 0)) ∨
    (g 3 = 9 ∧ carry g (P - 4) = 0 ∧
      carry (nextColumns g P) (P - 3) = 1 ∧
      (g 4 ≤ 4 ∨
        (g 4 = 9 ∧ carry g (P - 5) = 0 ∧
          carry (nextColumns g P) (P - 4) = 1))))) ∨
  (carry g (P - 3) = 1 ∧
    carry (nextColumns g P) (P - 2) = 0 ∧
    9 ≤ g 3 ∧ g 3 ≤ 11 ∧
    ((carry g (P - 4) = 0 ∧ 10 ≤ g 3 ∧ g 4 ≤ 9 ∧
      (g 4 + g 3 ≤ 13 ∨ 18 ≤ g 4 + g 3)) ∨
     (carry g (P - 4) = 1 ∧ 9 ≤ g 4 ∧ g 4 ≤ 18 ∧
      (g 4 + g 3 ≤ 22 ∨ 27 ≤ g 4 + g 3))))) := Iff.rfl

example (H P : Nat) (h p g : Nat → Nat) :
    Third349CarryCases H P h p g ↔
      (((h 3 = 9 ∨ h 3 = 14) ∧
    carry h (H - 4) = 1 ∧ carry p (P - 4) = 1 ∧ p 3 = 9 ∧ g 3 = 9) ∨
  (h 3 = 15 ∧ p 3 = 10 + carry h (H - 4) ∧
    g 3 = 2 * carry h (H - 4) + carry p (P - 4)) ∨
  (h 3 = 16 ∧ carry h (H - 4) = 0 ∧ carry p (P - 4) = 0 ∧
    p 3 = 12 ∧ g 3 = 4) ∨
  (h 3 = 17 ∧
    ((carry h (H - 4) = 0 ∧ carry p (P - 4) = 1 ∧ p 3 = 14 ∧ g 3 = 9) ∨
     (carry h (H - 4) = 1 ∧ p 3 = 15 ∧ g 3 = 10 + carry p (P - 4))))) := Iff.rfl

example (H P : Nat) (h p g : Nat → Nat) :
    Next349FourthData H P h p g ↔
      (Next349GuardPorts H P h p g ∧
  Third349CarryCases H P h p g ∧
  5 ≤ H ∧
  carry h 4 = h 3 / 10 ∧
  carry p 4 = p 3 / 10 ∧
  carry g 4 = (g 3 + 1) / 10 ∧
  carry (nextColumns g P) 4 = nextColumns g P 3 / 10 ∧
  p 4 + 10 * (carry h 5 + carry h (H - 4)) =
    2 * h 4 + carry h 4 + carry h (H - 5) ∧
  g 4 + 10 * (carry p 5 + carry p (P - 4)) =
    2 * p 4 + carry p 4 + carry p (P - 5) ∧
  nextColumns g P 4 + 10 * (carry g 5 + carry g (P - 3)) =
    g 4 + g 3 + carry g 4 + carry g (P - 4) ∧
  carry h (H - 4) = (h 4 + carry h (H - 5)) / 10 ∧
  carry p (P - 4) = (p 4 + carry p (P - 5)) / 10 ∧
  carry g (P - 4) = (g 4 + carry g (P - 5)) / 10 ∧
  carry (nextColumns g P) (P - 3) =
    (nextColumns g P 4 + carry (nextColumns g P) (P - 4)) / 10 ∧
  LowGuard (nextColumns g P 4) (carry (nextColumns g P) 4)
    (carry (nextColumns g P) (P - 4)) ∧
  FourthGuardCases P g) := Iff.rfl

example
    (H P : Nat) (h p g : Nat → Nat) (growing : Bool)
    (hpr : SameGuardProjection H P h p g growing
      (carry h (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry (nextColumns g P) (P - 2)))
    (hH5 : 5 ≤ H)
    (hprefix : wordPrefix h 3 = [3,4,9])
    (hsurv : Survives growing (h 1) (h 2)
      (carry h (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry (nextColumns g P) (P - 2)))
    (hports : Next349GuardPorts H P h p g) :
    Next349FourthData H P h p g :=
  next_guard_fourth H P h p g growing hpr hH5 hprefix hsurv hports

example
    (P : Nat) (g : Nat → Nat)
    (hcases : FourthGuardCases P g)
    (hupper : carry g (P - 3) = 1) :
    g 4 ≠ 4 ∧ g 4 ≠ 5 ∧ g 4 ≠ 6 ∧ g 4 ≠ 14 ∧ g 4 ≠ 15 :=
  upper_port_excludes_fourth P g hcases hupper

#print axioms Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.FourthGuardCases
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.Third349CarryCases
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.Next349FourthData
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.next_guard_fourth
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.upper_port_excludes_fourth

end Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumnFullAudit
