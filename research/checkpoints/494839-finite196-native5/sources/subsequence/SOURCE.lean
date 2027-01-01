import P196.OriginalMotifInsertion

/-!
A necessary two-return test for fixed-order nonnegative motif insertions.
Constant gaps are slots whose increments are zero. Initial copy counts may
also be zero. The original actual half-row and true center are unchanged.

The finite cloud grid is not evaluated here. The theorem supplies the
preservation implication needed to interpret its exact second-return test.
It does not cover symbol evolution, deletion, replacement, or reordering.
-/
namespace P196.OriginalMotifSubsequence

open Agent107.FoldedTransducer (Word)
open P196.OriginalMotifCertificate (motifPower)
open P196.OriginalMotifInsertion (actualHalfWord)

set_option autoImplicit false
set_option Elab.async false

/-- Fixed ordered blocks; only their natural copy counts vary. -/
def slotsWord (blocks : Nat → List Nat) (copies : Nat → Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => slotsWord blocks copies m ++ motifPower (blocks m) (copies m)

private theorem power_sublist_add (B : List Nat) (k added : Nat) :
    List.Sublist (motifPower B k) (motifPower B (k + added)) := by
  induction k with
  | zero => exact List.nil_sublist _
  | succ k ih =>
    simpa only [Nat.succ_add, motifPower] using
      (List.Sublist.refl B).append ih

/-- Existing Sublist append facts transport each slot's nonnegative gain. -/
theorem slotsWord_sublist_add
    (blocks : Nat → List Nat) (copies added : Nat → Nat) (m : Nat) :
    List.Sublist (slotsWord blocks copies m)
      (slotsWord blocks (fun i => copies i + added i) m) := by
  induction m with
  | zero => exact List.Sublist.refl []
  | succ m ih =>
    exact ih.append (power_sublist_add (blocks m) (copies m) (added m))

/-- The necessary relation retains the original true center. -/
def HalfSubsequence (u v : Word) : Prop :=
  u.center = v.center ∧ List.Sublist u.pairs v.pairs

/-- A same-phase fixed-order insertion family must pass both returns.
Every supplied equality refers to the same original q, L, and starting n. -/
theorem two_returns_require_subsequence
    (q : Nat → Nat) (L n period m : Nat)
    (blocks : Nat → List Nat) (copies first second : Nat → Nat)
    (center : Option Nat)
    (h0 : actualHalfWord q L n =
      (⟨slotsWord blocks copies m, center⟩ : Word))
    (h1 : actualHalfWord q L (n + period) =
      (⟨slotsWord blocks (fun i => copies i + first i) m, center⟩ : Word))
    (h2 : actualHalfWord q L ((n + period) + period) =
      (⟨slotsWord blocks (fun i => (copies i + first i) + second i) m,
        center⟩ : Word)) :
    HalfSubsequence (actualHalfWord q L n)
      (actualHalfWord q L (n + period)) ∧
    HalfSubsequence (actualHalfWord q L (n + period))
      (actualHalfWord q L ((n + period) + period)) := by
  rw [h0, h1, h2]
  exact ⟨⟨rfl, slotsWord_sublist_add blocks copies first m⟩,
    ⟨rfl, slotsWord_sublist_add blocks (fun i => copies i + first i) second m⟩⟩

end P196.OriginalMotifSubsequence

#print axioms P196.OriginalMotifSubsequence.slotsWord_sublist_add
#print axioms P196.OriginalMotifSubsequence.two_returns_require_subsequence
