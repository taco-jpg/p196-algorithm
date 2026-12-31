import P196.Direct196Nongrowth.TwoEntryTwoAncestorBoundary

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryTwoAncestorBoundary

set_option autoImplicit false
set_option Elab.async false

example
    (a b H L : Nat) (h p : Nat → Nat)
    (hh : Canonical a h H) (hp : Canonical b p L)
    (hstep : step a = b) (h6 : columnSum p L 0 = 6) :
    ((H = L ∧ carry (columnSum h H) H = 0 ∧
      columnSum h H 0 = 3 ∧ carry (columnSum h H) (H - 1) = 0 ∧
      p 0 = 3 ∧ p (L - 1) = 3) ∨
    (L = H + 1 ∧ carry (columnSum h H) H = 1 ∧
      columnSum h H 0 = 15 ∧ p 0 = 5 ∧ p (L - 1) = 1)) :=
  Direct196Nongrowth.TwoEntryTwoAncestorBoundary.head_six_image_modes a b H L h p hh hp hstep h6

example
    (t L : Nat) (g : Nat → Nat)
    (ht : 2 ≤ t) (hg : Canonical (orbit 196 t) g L)
    (h13 : columnSum g L 0 = 13) :
    ∃ p P h H,
      Canonical (orbit 196 (t - 1)) p P ∧
      Canonical (orbit 196 (t - 2)) h H ∧
      P = L ∧ carry (columnSum p P) P = 0 ∧
      columnSum p P 0 = 6 ∧ carry (columnSum p P) (P - 1) = 1 ∧
      SameIncomingDigits h p H P ∧ SameIncomingDigits p g P L ∧
      ((H = P ∧ carry (columnSum h H) H = 0 ∧
      columnSum h H 0 = 3 ∧ carry (columnSum h H) (H - 1) = 0 ∧
      p 0 = 3 ∧ p (P - 1) = 3) ∨
    (P = H + 1 ∧ carry (columnSum h H) H = 1 ∧
      columnSum h H 0 = 15 ∧ p 0 = 5 ∧ p (P - 1) = 1)) :=
  Direct196Nongrowth.TwoEntryTwoAncestorBoundary.actual_head_thirteen_two_ancestors t L g ht hg h13

example (a b c H P G : Nat) (h p g : Nat → Nat) :
    FixedTwoAncestorBoundary a b c H P G h p g ↔
      (Canonical a h H ∧ Canonical b p P ∧ Canonical c g G ∧
  step a = b ∧ step b = c ∧
  SameIncomingDigits h p H P ∧ SameIncomingDigits p g P G ∧
  carry (columnSum h H) H = 1 ∧ columnSum h H 0 = 15 ∧
  carry (columnSum p P) P = 0 ∧ columnSum p P 0 = 6 ∧
  carry (columnSum p P) (P - 1) = 1 ∧ p 0 = 5 ∧ p (P - 1) = 1 ∧
  carry (columnSum g G) G = 1 ∧
  carry (nextColumns (columnSum g G) G) (G + 1) = 0 ∧
  carry (nextColumns (nextColumns (columnSum g G) G) (G + 1)) (G + 1) = 0 ∧
  columnSum g G 0 = 13 ∧ Direct196History100.SourceGuard (columnSum g G) G ∧
  (∀ j, j < 5 → ¬ Palindrome (orbit a j)) ∧ Palindrome (orbit a 5) ∧
  (∀ j, j < 3 → ¬ Palindrome (orbit c j)) ∧ Palindrome (orbit c 3)) := Iff.rfl

example (i : Nat) :
    smallHDigit i = ([6,3,3,9] : List Nat).getD i 0 := rfl

example (i : Nat) :
    smallPDigit i = ([5,7,6,5,1] : List Nat).getD i 0 := rfl

example (i : Nat) :
    smallGDigit i = ([6,2,3,3,7] : List Nat).getD i 0 := rfl

example (i : Nat) :
    largeHDigit i = ([6,3,2,3,2,3,5,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,4,3,3,9] : List Nat).getD i 0 := rfl

example (i : Nat) :
    largePDigit i = ([5,7,5,7,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,5,7,5,6,5,1] : List Nat).getD i 0 := rfl

example (i : Nat) :
    largeGDigit i = ([6,2,2,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,2,3,7] : List Nat).getD i 0 := rfl

example :
    FixedTwoAncestorBoundary 9336 15675
      73326 4 5 5 smallHDigit smallPDigit smallGDigit :=
  Direct196Nongrowth.TwoEntryTwoAncestorBoundary.small_certificate

example :
    FixedTwoAncestorBoundary 933433133333333333333333333333333333333335323236 1565756666666666666666666666666666666666666657575
      7323323333333333333333333333333333333333333233226 48 49 49 largeHDigit largePDigit largeGDigit :=
  Direct196Nongrowth.TwoEntryTwoAncestorBoundary.large_certificate

example :
    933433133333333333333333333333333333333335323236 % 99 = 44 ∧
    1565756666666666666666666666666666666666666657575 % 99 = 88 ∧
    7323323333333333333333333333333333333333333233226 % 99 = 77 ∧
    13546646666666666666666666666666666666666666466463 % 99 = 55 ∧
    50013113333333333333333333333333333333333331130994 % 99 = 11 ∧
    99916226666666666666666666666666666666666662261999 % 99 = 22 ∧
    wordPrefix (columnSum largeHDigit 48) 3 = [15,6,5] ∧
    wordPrefix (columnSum largePDigit 49) 3 = [6,12,11] ∧
    wordPrefix (columnSum largeGDigit 49) 3 = [13,5,4] ∧
    ¬ Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum largeHDigit 48) 3) ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum largePDigit 49) 3) ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum largeGDigit 49) 3) :=
  Direct196Nongrowth.TwoEntryTwoAncestorBoundary.large_scalar_and_prefix_boundary

example
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (hc : carry q L = 0) (hroom : 3 < L)
    (h0 : q 0 = 6) (h1 : q 1 = 8) (h2 : q 2 = 7) (h3 : q 3 = 15) :
    nextColumns q L 0 = 12 ∧ nextColumns q L 1 = 16 ∧
    nextColumns q L 2 = 15 ∧
    (nextColumns q L 3 = 10 ∨ nextColumns q L 3 = 11) ∧
    ¬ Direct196History100.AllowedPair (nextColumns q L 2) (nextColumns q L 3) :=
  Direct196Nongrowth.TwoEntryTwoAncestorBoundary.nongrowing_68715_boundary L q ha hc hroom h0 h1 h2 h3

#print axioms Direct196Nongrowth.TwoEntryTwoAncestorBoundary.head_six_image_modes
#print axioms Direct196Nongrowth.TwoEntryTwoAncestorBoundary.actual_head_thirteen_two_ancestors
#print axioms Direct196Nongrowth.TwoEntryTwoAncestorBoundary.FixedTwoAncestorBoundary
#print axioms Direct196Nongrowth.TwoEntryTwoAncestorBoundary.smallHDigit
#print axioms Direct196Nongrowth.TwoEntryTwoAncestorBoundary.smallPDigit
#print axioms Direct196Nongrowth.TwoEntryTwoAncestorBoundary.smallGDigit
#print axioms Direct196Nongrowth.TwoEntryTwoAncestorBoundary.largeHDigit
#print axioms Direct196Nongrowth.TwoEntryTwoAncestorBoundary.largePDigit
#print axioms Direct196Nongrowth.TwoEntryTwoAncestorBoundary.largeGDigit
#print axioms Direct196Nongrowth.TwoEntryTwoAncestorBoundary.small_certificate
#print axioms Direct196Nongrowth.TwoEntryTwoAncestorBoundary.large_certificate
#print axioms Direct196Nongrowth.TwoEntryTwoAncestorBoundary.large_scalar_and_prefix_boundary
#print axioms Direct196Nongrowth.TwoEntryTwoAncestorBoundary.nongrowing_68715_boundary
