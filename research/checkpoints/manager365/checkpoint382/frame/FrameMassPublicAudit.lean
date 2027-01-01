import P196.Direct196Overflow.TerminalRenewalFrameMass

open Lychrel196 DecimalDigits FoldedDecimal DecimalMass
open Agent107.FoldedTransducer
open P196.Direct196Overflow.TerminalRenewalFrameMass

set_option autoImplicit false
set_option Elab.async false

example (xs : List Nat) :
    P196.Direct196Overflow.TerminalRenewalFrameMass.pairMass xs =
    (match xs with
  | [] => 0
  | a :: rest => a + pairMass rest) := by
  cases xs <;> rfl

example (n L : Nat) (d q : Nat → Nat) (xs : List Nat)
    (hcan : Canonical n d L)
    (hrep : ∀ j, j < L → columnSum d L j = q j)
    (hfold : foldPrefix L q = (⟨xs, none⟩ : Word)) :
    digitSum n = pairMass xs := by
  exact P196.Direct196Overflow.TerminalRenewalFrameMass.canonical_even_fold_mass n L d q xs hcan hrep hfold

example (head : List Nat) (M : Nat) :
    P196.Direct196Overflow.TerminalRenewalFrameMass.evenFrame head M =
    (⟨(head ++ List.replicate M 9) ++ [4, 9, 11], none⟩) := by
  exact rfl

example (M : Nat) :
    P196.Direct196Overflow.TerminalRenewalFrameMass.P0Frame M =
    (evenFrame [17, 9, 7, 7, 9, 14, 9, 9] M) := by
  exact rfl

example (M : Nat) :
    P196.Direct196Overflow.TerminalRenewalFrameMass.O0Frame M =
    (evenFrame [18, 6, 16, 3, 12, 9, 9, 14] (M + 2)) := by
  exact rfl

example (M : Nat) :
    P196.Direct196Overflow.TerminalRenewalFrameMass.P1Frame M =
    (evenFrame [17, 1, 7, 7, 9, 9, 14, 9] M) := by
  exact rfl

example (M : Nat) :
    P196.Direct196Overflow.TerminalRenewalFrameMass.O1Frame M =
    (evenFrame [17, 0, 13, 12, 17, 1, 3, 14] (M + 2)) := by
  exact rfl

example (n M L : Nat) (d q : Nat → Nat)
    (hcan : Canonical (orbit 196 n) d L)
    (hrep : ∀ j, j < L → columnSum d L j = q j) :
    foldPrefix L q ≠ P0Frame M := by
  exact P196.Direct196Overflow.TerminalRenewalFrameMass.decimal196_p0_frame_impossible n M L d q hcan hrep

example (n M L : Nat) (d q : Nat → Nat)
    (hcan : Canonical (orbit 196 n) d L)
    (hrep : ∀ j, j < L → columnSum d L j = q j) :
    foldPrefix L q ≠ O0Frame M := by
  exact P196.Direct196Overflow.TerminalRenewalFrameMass.decimal196_o0_frame_impossible n M L d q hcan hrep

example (n M L : Nat) (d q : Nat → Nat)
    (hcan : Canonical (orbit 196 n) d L)
    (hrep : ∀ j, j < L → columnSum d L j = q j)
    (hfold : foldPrefix L q = P1Frame M) :
    n % 6 = 0 := by
  exact P196.Direct196Overflow.TerminalRenewalFrameMass.decimal196_p1_frame_phase n M L d q hcan hrep hfold

example (n M L : Nat) (d q : Nat → Nat)
    (hcan : Canonical (orbit 196 n) d L)
    (hrep : ∀ j, j < L → columnSum d L j = q j)
    (hfold : foldPrefix L q = O1Frame M) :
    n % 6 = 3 := by
  exact P196.Direct196Overflow.TerminalRenewalFrameMass.decimal196_o1_frame_phase n M L d q hcan hrep hfold

example (n t M N L K : Nat)
    (d q e r : Nat → Nat)
    (hcanFirst : Canonical (orbit 196 n) d L)
    (hrepFirst : ∀ j, j < L → columnSum d L j = q j)
    (hfoldFirst : foldPrefix L q = P1Frame M)
    (hcanLast : Canonical (orbit 196 (n + 9 + t)) e K)
    (hrepLast : ∀ j, j < K → columnSum e K j = r j)
    (hfoldLast : foldPrefix K r = P1Frame N) :
    t % 6 = 3 := by
  exact P196.Direct196Overflow.TerminalRenewalFrameMass.decimal196_p1_frames_second_leg n t M N L K d q e r hcanFirst hrepFirst hfoldFirst hcanLast hrepLast hfoldLast

#print axioms P196.Direct196Overflow.TerminalRenewalFrameMass.pairMass
#print axioms P196.Direct196Overflow.TerminalRenewalFrameMass.canonical_even_fold_mass
#print axioms P196.Direct196Overflow.TerminalRenewalFrameMass.evenFrame
#print axioms P196.Direct196Overflow.TerminalRenewalFrameMass.P0Frame
#print axioms P196.Direct196Overflow.TerminalRenewalFrameMass.O0Frame
#print axioms P196.Direct196Overflow.TerminalRenewalFrameMass.P1Frame
#print axioms P196.Direct196Overflow.TerminalRenewalFrameMass.O1Frame
#print axioms P196.Direct196Overflow.TerminalRenewalFrameMass.decimal196_p0_frame_impossible
#print axioms P196.Direct196Overflow.TerminalRenewalFrameMass.decimal196_o0_frame_impossible
#print axioms P196.Direct196Overflow.TerminalRenewalFrameMass.decimal196_p1_frame_phase
#print axioms P196.Direct196Overflow.TerminalRenewalFrameMass.decimal196_o1_frame_phase
#print axioms P196.Direct196Overflow.TerminalRenewalFrameMass.decimal196_p1_frames_second_leg
