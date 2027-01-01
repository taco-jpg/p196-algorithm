import P196.OriginalMotifSubsequence

open Agent107.FoldedTransducer (Word)
open P196.OriginalMotifInsertion (actualHalfWord)
open P196.OriginalMotifSubsequence

set_option autoImplicit false
set_option Elab.async false

example : (Nat → List Nat) → (Nat → Nat) → Nat → List Nat :=
  P196.OriginalMotifSubsequence.slotsWord

example : ∀ (blocks : Nat → List Nat) (copies added : Nat → Nat) (m : Nat),
    List.Sublist (slotsWord blocks copies m)
      (slotsWord blocks (fun i => copies i + added i) m) :=
  P196.OriginalMotifSubsequence.slotsWord_sublist_add

example : Word → Word → Prop :=
  P196.OriginalMotifSubsequence.HalfSubsequence

example : ∀ (q : Nat → Nat) (L n period m : Nat)
    (blocks : Nat → List Nat) (copies first second : Nat → Nat)
    (center : Option Nat)
    (h0 : actualHalfWord q L n =
      (⟨slotsWord blocks copies m, center⟩ : Word))
    (h1 : actualHalfWord q L (n + period) =
      (⟨slotsWord blocks (fun i => copies i + first i) m, center⟩ : Word))
    (h2 : actualHalfWord q L ((n + period) + period) =
      (⟨slotsWord blocks (fun i => (copies i + first i) + second i) m,
        center⟩ : Word)),
    HalfSubsequence (actualHalfWord q L n)
      (actualHalfWord q L (n + period)) ∧
    HalfSubsequence (actualHalfWord q L (n + period))
      (actualHalfWord q L ((n + period) + period)) :=
  P196.OriginalMotifSubsequence.two_returns_require_subsequence

#print axioms P196.OriginalMotifSubsequence.slotsWord_sublist_add
#print axioms P196.OriginalMotifSubsequence.two_returns_require_subsequence
