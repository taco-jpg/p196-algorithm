import P196.Periodic.Bulk.ConditionalInterface124.Basic
import P196.Certificates.Encoding.DecimalColumnEncoding.Reachability

/-!
The five physical cuts of the existing U5 conditional bulk.
All 620 phase/column transitions are checked against ordinary decimal carries.
This supplies no rooted exterior and no all-time ordinary-integer orbit.
-/

namespace U5Cuts

open Agent120.Neutral DecimalColumnEncoding DecimalColumnReachability

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def frame (t : Fin 124) : U5Interface.Frame :=
  U5Interface.frames.getD t.val default

def growth (t : Fin 124) : Bool := (frame t).gamma == 1

def carryAt (j : Fin 5) (t : Fin 124) : Nat :=
  (norm 10 ((frame t).bulk.take j.val) (frame t).low).2

def reflectedCut (j : Fin 5) (t : Fin 124) : Fin 5 :=
  ⟨((frame t).axis + 6 - j.val) % 5, Nat.mod_lt _ (by decide)⟩

def rawDigit (j : Fin 5) (t : Fin 124) : Nat :=
  (frame t).digits.getD j.val 0

def rawCoefficient (j : Fin 5) (t : Fin 124) : Nat :=
  (frame t).bulk.getD j.val 0

theorem digit_bounds : ∀ j t, rawDigit j t < 10 := by decide +kernel
theorem coefficient_bounds : ∀ j t, rawCoefficient j t < 19 := by decide +kernel
theorem carry_bounds : ∀ j t, carryAt j t ≤ 1 := by decide +kernel

def cut (j : Fin 5) : Interface 124 :=
  { low := fun t => carryAt j t == 1
    high := fun t => carryAt (reflectedCut j t) t == 1
    lag := fun t => ⟨rawDigit (reflectedCut j t) t, digit_bounds _ _⟩ }

def column (j : Fin 5) (t : Fin 124) : Fin 19 :=
  ⟨rawCoefficient j t, coefficient_bounds _ _⟩

def nextCut (j : Fin 5) : Fin 5 :=
  ⟨(j.val + 1) % 5, Nat.mod_lt _ (by decide)⟩

theorem exact_carry_values : ∀ j t,
    carry ((cut j).low t) = carryAt j t ∧
    carry ((cut j).high t) = carryAt (reflectedCut j t) t ∧
    carry (growth t) = (frame t).gamma := by
  decide +kernel

/-- Every cut advances by one exact physical bulk column at every temporal phase. -/
theorem all_bulk_column_steps : ∀ j,
    ColumnStep growth (cut j) (cut (nextCut j)) (column j) := by
  unfold ColumnStep LocalDecimal
  decide +kernel

theorem original_cut_values : ∀ t,
    carry ((cut 0).low t) = (frame t).low ∧
    carry ((cut 0).high t) = (frame t).high ∧
    (growth t = true → ((cut 0).lag t).val = (frame t).lag) := by
  decide +kernel

def advance (j : Fin 5) (n : Nat) : Fin 5 :=
  ⟨(j.val + n) % 5, Nat.mod_lt _ (by decide)⟩

def paddingLength (j : Fin 5) : Nat :=
  if j.val = 0 then 0 else 5 - j.val

theorem padding_lengths :
    (List.finRange 5).map paddingLength = [0, 4, 3, 2, 1] := by decide +kernel

theorem advance_zero (j : Fin 5) : advance j 0 = j := by
  apply Fin.ext
  simp only [advance, Nat.add_zero, Nat.mod_eq_of_lt j.isLt]

theorem advance_next (j : Fin 5) (n : Nat) :
    nextCut (advance j n) = advance j (n + 1) := by
  apply Fin.ext
  simp only [nextCut, advance]
  omega

theorem padding_end : ∀ j, advance j (paddingLength j) = 0 := by
  decide +kernel

theorem padding_steps (j : Fin 5) (i : Fin (paddingLength j)) :
    ColumnStep growth (cut (advance j i.val))
      (cut (advance j (i.val + 1))) (column (advance j i.val)) := by
  simpa only [advance_next] using all_bulk_column_steps (advance j i.val)

theorem reachable_advance (j : Fin 5) (width : Nat) (positive_width : 0 < width)
    (reachable : Reachable growth width (cut j)) (n : Nat) :
    Reachable growth (width + n) (cut (advance j n)) := by
  induction n with
  | zero => simpa only [Nat.add_zero, advance_zero] using reachable
  | succ n ih =>
    have hp : width + n = 0 → ∀ t, 0 < (column (advance j n) t).val := by
      intro h
      omega
    have hn := Reachable.append (column (advance j n)) ih
      (all_bulk_column_steps (advance j n)) hp
    simpa only [advance_next, Nat.add_assoc] using hn

/-- Any positive-width root path ending at a cut pads back to the original interface. -/
theorem reachable_original_cut (j : Fin 5) (width : Nat) (positive_width : 0 < width)
    (reachable : Reachable growth width (cut j)) :
    Reachable growth (width + paddingLength j) (cut 0) := by
  simpa only [padding_end] using
    reachable_advance j width positive_width reachable (paddingLength j)

#print axioms all_bulk_column_steps
#print axioms original_cut_values
#print axioms padding_steps
#print axioms reachable_original_cut

end U5Cuts
