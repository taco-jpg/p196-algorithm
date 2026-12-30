import P196.Direct196Nongrowth.TwoEntryWholeGuardForwardFixture

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryWholeGuardForwardFixture

set_option autoImplicit false
set_option Elab.async false

example (a b c H P : Nat) (h p g : Nat → Nat) :
    WholeGuardCriterion a b c H P h p g ↔
    (47 ≤ H ∧
      Canonical a h H ∧ Canonical b p P ∧ Canonical c g P ∧
      step a = b ∧ step b = c ∧
      SameIncomingDigits h p H P ∧ SameIncomingDigits p g P P ∧
      ((H = P ∧ carry (columnSum h H) H = 0 ∧
          columnSum h H 0 = 3 ∧ carry (columnSum h H) (H - 1) = 0 ∧
          p 0 = 3 ∧ p (P - 1) = 3) ∨
        (P = H + 1 ∧ carry (columnSum h H) H = 1 ∧
          columnSum h H 0 = 15 ∧ p 0 = 5 ∧ p (P - 1) = 1)) ∧
      carry (columnSum p P) P = 0 ∧ columnSum p P 0 = 6 ∧
      carry (columnSum p P) (P - 1) = 1 ∧
      carry (columnSum g P) P = 1 ∧ columnSum g P 0 = 13 ∧
      carry (nextColumns (columnSum g P) P) (P + 1) = 0 ∧
      carry (nextColumns (nextColumns (columnSum g P) P) (P + 1))
        (P + 1) = 0 ∧
      Direct196History100.SourceGuard (columnSum g P) P ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum h H) 3) ∧
      (∀ j, j < 5 → ¬ Palindrome (orbit a j)) ∧ Palindrome (orbit a 5) ∧
      (∀ j, j < 3 → ¬ Palindrome (orbit c j)) ∧ Palindrome (orbit c 3) ∧
      a % 99 = 44 ∧ b % 99 = 88 ∧ c % 99 = 77) := Iff.rfl

example :
    ∃ h p g r s f : Nat → Nat,
      WholeGuardCriterion
        249999999999999999999959595555555555555555550001
        350055555555555555555555555555555555555555549943
        700001111111111111111111111111111111111111099996 48 48 h p g ∧
      Canonical 1399991222222222222222222222222222222222222200003 r 49 ∧
      Canonical 4400013444444444444444444444444444444444444199934 s 49 ∧
      Canonical 8799927888888888888888888888888888888888887299978 f 49 ∧
      step 700001111111111111111111111111111111111111099996 = 1399991222222222222222222222222222222222222200003 ∧
      step 1399991222222222222222222222222222222222222200003 = 4400013444444444444444444444444444444444444199934 ∧
      step 4400013444444444444444444444444444444444444199934 = 8799927888888888888888888888888888888888887299978 ∧
      wordPrefix (columnSum h 48) 3 = [3,4,9] ∧
      carry (columnSum h 48) 45 = 1 ∧
      carry (columnSum p 48) 45 = 1 ∧
      carry (columnSum g 48) 45 = 0 ∧
      carry (nextColumns (columnSum g 48) 48) 46 = 1 ∧
      nextColumns (columnSum g 48) 48 24 = 4 ∧
      carry (nextColumns (columnSum g 48) 48) 24 = 0 ∧
      1399991222222222222222222222222222222222222200003 % 99 = 55 ∧
      4400013444444444444444444444444444444444444199934 % 99 = 11 ∧
      8799927888888888888888888888888888888888887299978 % 99 = 22 :=
  Direct196Nongrowth.TwoEntryWholeGuardForwardFixture.wide_whole_guard_certificate

example :
    ¬ (∀ (a b c H P : Nat) (h p g : Nat → Nat),
      WholeGuardCriterion a b c H P h p g → False) :=
  Direct196Nongrowth.TwoEntryWholeGuardForwardFixture.no_all_width_local_exclusion

#print axioms Direct196Nongrowth.TwoEntryWholeGuardForwardFixture.WholeGuardCriterion
#print axioms Direct196Nongrowth.TwoEntryWholeGuardForwardFixture.wide_whole_guard_certificate
#print axioms Direct196Nongrowth.TwoEntryWholeGuardForwardFixture.no_all_width_local_exclusion
