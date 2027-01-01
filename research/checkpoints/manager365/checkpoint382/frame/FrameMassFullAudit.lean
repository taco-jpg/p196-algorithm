import P196.Direct196Overflow.TerminalRenewalMassGate
import P196.Agent107FoldedTransducer.Agent107TransducerDefs

/-! SOURCE_ONLY_UNCOMPILED.
Canonical digit representations connect an even original folded input row
to its input digit mass. The encoded value of the folded word is the NEXT
reverse-and-add value; no equality with that value's digit mass is used.
The four literal BBBD frames yield necessary original196 occurrence filters.
No frame occurrence, macro return, finite certificate, or infinite safety
is asserted. Every original196 conclusion retains its representation.
-/

namespace P196.Direct196Overflow.TerminalRenewalFrameMass

open Lychrel196 DecimalDigits FoldedDecimal DecimalMass
open Agent107.FoldedTransducer
open P196.Direct196Overflow.TerminalRenewalMassGate

set_option autoImplicit false
set_option Elab.async false

def pairMass (xs : List Nat) : Nat :=
  match xs with
  | [] => 0
  | a :: rest => a + pairMass rest

private theorem pairMass_append (xs ys : List Nat) :
    pairMass (xs ++ ys) = pairMass xs + pairMass ys := by
  induction xs with
  | nil => exact (Nat.zero_add (pairMass ys)).symm
  | cons a xs ih =>
    change a + pairMass (xs ++ ys) = (a + pairMass xs) + pairMass ys
    rw [ih]
    omega

private theorem pairMass_replicate (M : Nat) :
    pairMass (List.replicate M 9) = 9 * M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    change 9 + pairMass (List.replicate M 9) = 9 * (M + 1)
    rw [ih]
    omega

private theorem pairMass_ofFn (q : Nat → Nat) (k : Nat) :
    pairMass (List.ofFn (fun i : Fin k => q i.val)) = wordSum q k := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ]
    change q 0 + pairMass (List.ofFn (fun i : Fin k => q (i.val + 1))) =
      wordSum q (k + 1)
    rw [wordSum_shift]
    exact congrArg (fun z => q 0 + z) (ih (fun i => q (i + 1)))

private theorem half_columns_mass (d : Nat → Nat) (k : Nat) :
    wordSum (columnSum d (2 * k)) k = wordSum d (2 * k) := by
  change wordSum (fun i => d i + reflected d (2 * k) i) k = _
  rw [wordSum_add]
  have hr : wordSum (reflected d (2 * k)) k =
      wordSum (reflected (fun i => d (k + i)) k) k := by
    apply wordSum_congr
    intro i hi
    simp only [reflected]
    congr 1
    omega
  rw [hr, wordSum_reflected]
  have hs := DecimalUnboundedMass.wordSum_split d k k
  have hk : k + k = 2 * k := by omega
  rw [hk] at hs
  exact hs.symm

theorem canonical_even_fold_mass (n L : Nat) (d q : Nat → Nat) (xs : List Nat)
    (hcan : Canonical n d L)
    (hrep : ∀ j, j < L → columnSum d L j = q j)
    (hfold : foldPrefix L q = (⟨xs, none⟩ : Word)) :
    digitSum n = pairMass xs := by
  have hc : inputCenter L q = none := congrArg Word.center hfold
  have he : L % 2 = 0 := by
    by_cases even : L % 2 = 0
    · exact even
    · simp only [inputCenter, if_neg even] at hc
      cases hc
  have hl : 2 * (L / 2) = L := by omega
  have hp : List.ofFn (fun i : Fin (L / 2) => q i.val) = xs :=
    congrArg Word.pairs hfold
  have hq : wordSum q (L / 2) = wordSum (columnSum d L) (L / 2) := by
    apply wordSum_congr
    intro j hj
    exact (hrep j (by omega)).symm
  have hh := half_columns_mass d (L / 2)
  rw [hl] at hh
  have hm : digitSum n = wordSum q (L / 2) := by
    rw [← hcan.2.2.2, digitSum_value d L hcan.2.1]
    exact hh.symm.trans hq.symm
  calc
    digitSum n = wordSum q (L / 2) := hm
    _ = pairMass (List.ofFn (fun i : Fin (L / 2) => q i.val)) :=
      (pairMass_ofFn q (L / 2)).symm
    _ = pairMass xs := congrArg pairMass hp

def evenFrame (head : List Nat) (M : Nat) : Word :=
  ⟨(head ++ List.replicate M 9) ++ [4, 9, 11], none⟩

def P0Frame (M : Nat) : Word :=
  evenFrame [17, 9, 7, 7, 9, 14, 9, 9] M

def O0Frame (M : Nat) : Word :=
  evenFrame [18, 6, 16, 3, 12, 9, 9, 14] (M + 2)

def P1Frame (M : Nat) : Word :=
  evenFrame [17, 1, 7, 7, 9, 9, 14, 9] M

def O1Frame (M : Nat) : Word :=
  evenFrame [17, 0, 13, 12, 17, 1, 3, 14] (M + 2)

private theorem evenFrame_mass (head : List Nat) (M : Nat) :
    pairMass (evenFrame head M).pairs = pairMass head + 9 * M + 24 := by
  change pairMass ((head ++ List.replicate M 9) ++ [4, 9, 11]) = _
  rw [pairMass_append, pairMass_append, pairMass_replicate]
  rfl

private theorem p0_frame_mass (M : Nat) :
    pairMass (P0Frame M).pairs = 105 + 9 * M := by
  unfold P0Frame
  rw [evenFrame_mass]
  change 81 + 9 * M + 24 = 105 + 9 * M
  omega

private theorem o0_frame_mass (M : Nat) :
    pairMass (O0Frame M).pairs = 129 + 9 * M := by
  unfold O0Frame
  rw [evenFrame_mass]
  change 87 + 9 * (M + 2) + 24 = 129 + 9 * M
  omega

private theorem p1_frame_mass (M : Nat) :
    pairMass (P1Frame M).pairs = 97 + 9 * M := by
  unfold P1Frame
  rw [evenFrame_mass]
  change 73 + 9 * M + 24 = 97 + 9 * M
  omega

private theorem o1_frame_mass (M : Nat) :
    pairMass (O1Frame M).pairs = 119 + 9 * M := by
  unfold O1Frame
  rw [evenFrame_mass]
  change 77 + 9 * (M + 2) + 24 = 119 + 9 * M
  omega

theorem decimal196_p0_frame_impossible (n M L : Nat) (d q : Nat → Nat)
    (hcan : Canonical (orbit 196 n) d L)
    (hrep : ∀ j, j < L → columnSum d L j = q j) :
    foldPrefix L q ≠ P0Frame M := by
  intro hfold
  have hm := canonical_even_fold_mass (orbit 196 n) L d q (P0Frame M).pairs
    hcan hrep hfold
  exact decimal196_p0_mass_impossible n M (hm.trans (p0_frame_mass M))

theorem decimal196_o0_frame_impossible (n M L : Nat) (d q : Nat → Nat)
    (hcan : Canonical (orbit 196 n) d L)
    (hrep : ∀ j, j < L → columnSum d L j = q j) :
    foldPrefix L q ≠ O0Frame M := by
  intro hfold
  have hm := canonical_even_fold_mass (orbit 196 n) L d q (O0Frame M).pairs
    hcan hrep hfold
  exact decimal196_o0_mass_impossible n M (hm.trans (o0_frame_mass M))

theorem decimal196_p1_frame_phase (n M L : Nat) (d q : Nat → Nat)
    (hcan : Canonical (orbit 196 n) d L)
    (hrep : ∀ j, j < L → columnSum d L j = q j)
    (hfold : foldPrefix L q = P1Frame M) :
    n % 6 = 0 := by
  have hm := canonical_even_fold_mass (orbit 196 n) L d q (P1Frame M).pairs
    hcan hrep hfold
  exact decimal196_p1_mass_phase n M (hm.trans (p1_frame_mass M))

theorem decimal196_o1_frame_phase (n M L : Nat) (d q : Nat → Nat)
    (hcan : Canonical (orbit 196 n) d L)
    (hrep : ∀ j, j < L → columnSum d L j = q j)
    (hfold : foldPrefix L q = O1Frame M) :
    n % 6 = 3 := by
  have hm := canonical_even_fold_mass (orbit 196 n) L d q (O1Frame M).pairs
    hcan hrep hfold
  exact decimal196_o1_mass_phase n M (hm.trans (o1_frame_mass M))

theorem decimal196_p1_frames_second_leg (n t M N L K : Nat)
    (d q e r : Nat → Nat)
    (hcanFirst : Canonical (orbit 196 n) d L)
    (hrepFirst : ∀ j, j < L → columnSum d L j = q j)
    (hfoldFirst : foldPrefix L q = P1Frame M)
    (hcanLast : Canonical (orbit 196 (n + 9 + t)) e K)
    (hrepLast : ∀ j, j < K → columnSum e K j = r j)
    (hfoldLast : foldPrefix K r = P1Frame N) :
    t % 6 = 3 := by
  have first := canonical_even_fold_mass (orbit 196 n) L d q (P1Frame M).pairs
    hcanFirst hrepFirst hfoldFirst
  have last := canonical_even_fold_mass (orbit 196 (n + 9 + t)) K e r (P1Frame N).pairs
    hcanLast hrepLast hfoldLast
  exact decimal196_p1_closed_second_leg n t M N
    (first.trans (p1_frame_mass M)) (last.trans (p1_frame_mass N))

#print axioms pairMass
#print axioms canonical_even_fold_mass
#print axioms decimal196_p0_frame_impossible
#print axioms decimal196_o0_frame_impossible
#print axioms decimal196_p1_frame_phase
#print axioms decimal196_o1_frame_phase
#print axioms decimal196_p1_frames_second_leg

end P196.Direct196Overflow.TerminalRenewalFrameMass

namespace P196.Direct196Overflow.TerminalRenewalFrameMass

open Lychrel196 DecimalDigits FoldedDecimal DecimalMass
open Agent107.FoldedTransducer
open P196.Direct196Overflow.TerminalRenewalMassGate

set_option autoImplicit false
set_option Elab.async false

example (xs : List Nat) :
    P196.Direct196Overflow.TerminalRenewalFrameMass.pairMass xs =
    (match xs with
  | [] => 0
  | a :: rest => a + pairMass rest) := by
  cases xs <;> rfl

example (xs ys : List Nat) :
    pairMass (xs ++ ys) = pairMass xs + pairMass ys := by
  exact P196.Direct196Overflow.TerminalRenewalFrameMass.pairMass_append xs ys

example (M : Nat) :
    pairMass (List.replicate M 9) = 9 * M := by
  exact P196.Direct196Overflow.TerminalRenewalFrameMass.pairMass_replicate M

example (q : Nat → Nat) (k : Nat) :
    pairMass (List.ofFn (fun i : Fin k => q i.val)) = wordSum q k := by
  exact P196.Direct196Overflow.TerminalRenewalFrameMass.pairMass_ofFn q k

example (d : Nat → Nat) (k : Nat) :
    wordSum (columnSum d (2 * k)) k = wordSum d (2 * k) := by
  exact P196.Direct196Overflow.TerminalRenewalFrameMass.half_columns_mass d k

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

example (head : List Nat) (M : Nat) :
    pairMass (evenFrame head M).pairs = pairMass head + 9 * M + 24 := by
  exact P196.Direct196Overflow.TerminalRenewalFrameMass.evenFrame_mass head M

example (M : Nat) :
    pairMass (P0Frame M).pairs = 105 + 9 * M := by
  exact P196.Direct196Overflow.TerminalRenewalFrameMass.p0_frame_mass M

example (M : Nat) :
    pairMass (O0Frame M).pairs = 129 + 9 * M := by
  exact P196.Direct196Overflow.TerminalRenewalFrameMass.o0_frame_mass M

example (M : Nat) :
    pairMass (P1Frame M).pairs = 97 + 9 * M := by
  exact P196.Direct196Overflow.TerminalRenewalFrameMass.p1_frame_mass M

example (M : Nat) :
    pairMass (O1Frame M).pairs = 119 + 9 * M := by
  exact P196.Direct196Overflow.TerminalRenewalFrameMass.o1_frame_mass M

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

#print axioms pairMass_append
#print axioms pairMass_replicate
#print axioms pairMass_ofFn
#print axioms half_columns_mass
#print axioms evenFrame
#print axioms P0Frame
#print axioms O0Frame
#print axioms P1Frame
#print axioms O1Frame
#print axioms evenFrame_mass
#print axioms p0_frame_mass
#print axioms o0_frame_mass
#print axioms p1_frame_mass
#print axioms o1_frame_mass

end P196.Direct196Overflow.TerminalRenewalFrameMass
