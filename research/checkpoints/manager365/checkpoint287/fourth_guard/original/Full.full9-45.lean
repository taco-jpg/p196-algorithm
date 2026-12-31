import P196.Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
import P196.Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual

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

namespace Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActualFullAudit

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.TwoEntryActualPrefixResidual
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenCompatibilityActual
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardActual
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual

set_option autoImplicit false
set_option Elab.async false

example (tau W : Nat) (g : Nat → Nat) :
    HeadThirteen349FourthAncestry tau W g ↔
      (∃ p P h H,
      Canonical (orbit 196 (tau - 1)) p P ∧
      Canonical (orbit 196 (tau - 2)) h H ∧
      P = W ∧ carry (columnSum p P) P = 0 ∧
      columnSum p P 0 = 6 ∧ carry (columnSum p P) (P - 1) = 1 ∧
      SameIncomingDigits h p H P ∧ SameIncomingDigits p g P W ∧
      ((H = P ∧ carry (columnSum h H) H = 0 ∧
      columnSum h H 0 = 3 ∧ carry (columnSum h H) (H - 1) = 0 ∧
      p 0 = 3 ∧ p (P - 1) = 3) ∨
    (P = H + 1 ∧ carry (columnSum h H) H = 1 ∧
      columnSum h H 0 = 15 ∧ p 0 = 5 ∧ p (P - 1) = 1))
      ∧ 100 ≤ tau - 2 ∧ 3 ≤ H ∧
      ∃ growing : Bool,
        SameGuardProjection H P (columnSum h H) (columnSum p P) (columnSum g W)
          growing (carry (columnSum h H) (H - 3))
          (carry (columnSum p P) (P - 3)) (carry (columnSum g W) (W - 3))
          (carry (nextColumns (columnSum g W) W) (W - 2)) ∧
        Survives growing (columnSum h H 1) (columnSum h H 2)
          (carry (columnSum h H) (H - 3))
          (carry (columnSum p P) (P - 3)) (carry (columnSum g W) (W - 3))
          (carry (nextColumns (columnSum g W) W) (W - 2)) ∧
        (wordPrefix (columnSum h H) 3 = [3,4,9] →
          Actual349Ancestry (tau - 2) H h)
        ∧ (wordPrefix (columnSum h H) 3 = [3,4,9] →
          Actual349FurtherAncestry (tau - 2) H h)
        ∧ (wordPrefix (columnSum h H) 3 = [3,4,9] →
          Next349GuardPorts H P (columnSum h H) (columnSum p P) (columnSum g W))
        ∧ (wordPrefix (columnSum h H) 3 = [3,4,9] →
          Next349FourthData H P (columnSum h H) (columnSum p P) (columnSum g W))) := Iff.rfl

example (t L : Nat) (d : Nat → Nat) :
    Compatible349FourthEntryCases t L d ↔
      ((carry (columnSum d L) L = 1 ∧
    (FirstHitReduction.NonfullA t L d ∨ EntryFrontier.NonfullB t L d)) ∨
  (carry (columnSum d L) L = 0 ∧
    (∀ i, i < L → columnSum d L i ≤ 9) ∧
    ∃ (k : Nat) (g : Nat → Nat) (W : Nat) (e : Nat → Nat),
      1 ≤ k ∧ k ≤ 4 ∧ Canonical (orbit 196 (t - k)) g W ∧
      carry (columnSum g W) W = 1 ∧
      (∀ s, t - k < s → s ≤ t → ∀ (f : Nat → Nat) (K : Nat),
        Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0) ∧
      IncomingEntryProfiledRun t L k W d e g ∧
      (k = 2 → TwoSourceResidual L W e g) ∧
      (k = 2 → columnSum g W 0 = 13 →
        HeadThirteen349FourthAncestry (t - 2) W g))) := Iff.rfl

example
    (tau W : Nat) (g : Nat → Nat)
    (ht : 108 ≤ tau) (hOld : HeadThirteen349GuardAncestry tau W g) :
    HeadThirteen349GuardAncestry tau W g ∧ HeadThirteen349FourthAncestry tau W g :=
  same_head13_fourth_column tau W g ht hOld

example
    (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    (
    (
    (
    ((IncomingEntryCases t L d ∧ RefinedEntryCases t L d) ∧
      CompatibleEntryCases t L d) ∧ Compatible349EntryCases t L d
    ) ∧ Compatible349FurtherEntryCases t L d
    ) ∧ Compatible349GuardEntryCases t L d
    ) ∧ Compatible349FourthEntryCases t L d :=
  first_hit_two_source_fourth_guard t L d ht hcan hfirst hpal

#print axioms Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual.HeadThirteen349FourthAncestry
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual.Compatible349FourthEntryCases
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual.same_head13_fourth_column
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual.first_hit_two_source_fourth_guard

end Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActualFullAudit
