import P196.Periodic.Bulk.SpatialWeightsMod198.PeriodicCarries
import P196.Periodic.Bulk.FiniteControls.K1Charges

/-! The literal eight-phase rec2 test domain. The289 slots at each phase
are the reference row,96 signed one-site perturbations, and192 signed
adjacent-pair perturbations. Invalid coefficients are removed, exactly
as in the source's `model.py`; carries below are genuine cyclic carries. -/

namespace PaperSpatialWeightsMod198

def phase (tag : Nat) : Nat := tag / 289
def slot (tag : Nat) : Nat := tag % 289
def reference (t j : Nat) : Int := (K1Charges.W2.getD t []).getD j 0

def site (tag : Nat) : Nat :=
  if slot tag = 0 then 48 else
    if slot tag ≤ 96 then (slot tag - 1) / 2 else (slot tag - 97) / 4

def firstDelta (tag : Nat) : Int :=
  if slot tag = 0 then 0 else
    if slot tag ≤ 96 then (if (slot tag - 1) % 2 = 0 then -1 else 1)
    else if (slot tag - 97) % 4 < 2 then -1 else 1

def secondDelta (tag : Nat) : Int :=
  if slot tag ≤ 96 then 0 else
    if (slot tag - 97) % 2 = 0 then -1 else 1

def input (tag j : Nat) : Int :=
  reference (phase tag) j + (if j = site tag then firstDelta tag else 0) +
    (if j = (site tag + 1) % 48 then secondDelta tag else 0)

def validTag (tag : Nat) : Bool :=
  decide (tag < 2312) && (List.range 48).all (fun j => decide (0 ≤ input tag j ∧ input tag j ≤ 18))

def testTags : List Nat := (List.range 2312).filter validTag

def clock (tag : Nat) : Bool := phase tag % 2 == 0
def multiplier (tag : Nat) : Int := if clock tag then 11 else 2
def nextPhase (tag : Nat) : Nat := (phase tag + 1) % 8

def actualStep (g : Bool) (P a d : Nat → Int) (j : Nat) : Int :=
  (P j + a j) % 10 +
    (if g then (P (next48 false j) + d (next48 false j)) % 10 else (P j + d j) % 10)

/-- A compact binary carry witness, to be checked by the kernel against
the original recurrence at every cell. The masks are data, not premises. -/
structure CarryWitness where
  ascending : Nat
  descending : Nat
  nextAscending : Nat
  nextDescending : Nat
  nextAnchor : Nat
deriving DecidableEq, Repr

def emptyWitness : CarryWitness := ⟨0, 0, 0, 0, 0⟩
def bit (mask j : Nat) : Int := ((mask / 2 ^ j) % 2 : Nat)
def output (tag : Nat) (w : CarryWitness) : Nat → Int :=
  actualStep (clock tag) (input tag) (bit w.ascending) (bit w.descending)

def witnessOK (tag : Nat) (w : CarryWitness) : Bool :=
  decide (input tag 0 ≠ 9 ∧ w.nextAnchor < 48 ∧ output tag w w.nextAnchor ≠ 9) &&
    (List.range 48).all (fun j => decide (
      bit w.ascending (next48 true j) = (if input tag j + bit w.ascending j ≥ 10 then 1 else 0) ∧
      bit w.descending (next48 false j) = (if input tag j + bit w.descending j ≥ 10 then 1 else 0) ∧
      bit w.nextAscending (next48 true j) = (if output tag w j + bit w.nextAscending j ≥ 10 then 1 else 0) ∧
      bit w.nextDescending (next48 false j) = (if output tag w j + bit w.nextDescending j ≥ 10 then 1 else 0)))

def phaseOK (t : Nat) (table : List CarryWitness) : Bool :=
  (List.range 289).all (fun k => !validTag (289 * t + k) ||
    witnessOK (289 * t + k) (table.getD k emptyWitness))

def phaseRangeOK (t : Nat) (table : List CarryWitness) (start count : Nat) : Bool :=
  (List.range count).all (fun k => !validTag (289 * t + (start + k)) ||
    witnessOK (289 * t + (start + k)) (table.getD (start + k) emptyWitness))

theorem phaseRangeOK_sound (t : Nat) (table : List CarryWitness) (start count k : Nat)
    (h : phaseRangeOK t table start count = true) (hlo : start ≤ k) (hhi : k < start + count)
    (hv : validTag (289 * t + k) = true) :
    witnessOK (289 * t + k) (table.getD k emptyWitness) = true := by
  have hk : k - start < count := by omega
  have he : start + (k - start) = k := by omega
  have hh := (List.all_eq_true.mp h) (k - start) (List.mem_range.mpr hk)
  simpa only [he, hv, Bool.not_true, Bool.false_or] using hh

theorem phaseOK_of_checked (t : Nat) (table : List CarryWitness)
    (h : ∀ k, k < 289 → validTag (289 * t + k) = true →
      witnessOK (289 * t + k) (table.getD k emptyWitness) = true) :
    phaseOK t table = true := by
  apply List.all_eq_true.mpr
  intro k hk
  have hb := List.mem_range.mp hk
  cases hv : validTag (289 * t + k) with
  | false => simp only [hv, Bool.not_false, Bool.true_or]
  | true => simpa only [hv, Bool.not_true, Bool.false_or] using h k hb hv

theorem bit_binary (mask j : Nat) : bit mask j = 0 ∨ bit mask j = 1 := by
  have h := Nat.mod_lt (mask / 2 ^ j) (by decide : 0 < 2)
  unfold bit
  omega

theorem validTag_bounds (tag : Nat) (h : validTag tag = true) :
    tag < 2312 ∧ ∀ j, j < 48 → 0 ≤ input tag j ∧ input tag j ≤ 18 := by
  have hh := Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true hh.1, ?_⟩
  intro j hj
  exact of_decide_eq_true ((List.all_eq_true.mp hh.2) j (List.mem_range.mpr hj))

theorem actualStep_bounds (g : Bool) (P a d : Nat → Int) (j : Nat) :
    0 ≤ actualStep g P a d j ∧ actualStep g P a d j ≤ 18 := by
  have hl := Int.emod_nonneg (P j + a j) (by decide : (10 : Int) ≠ 0)
  have hl' := Int.emod_lt_of_pos (P j + a j) (by decide : (0 : Int) < 10)
  have hr := Int.emod_nonneg (P j + d j) (by decide : (10 : Int) ≠ 0)
  have hr' := Int.emod_lt_of_pos (P j + d j) (by decide : (0 : Int) < 10)
  have hp := Int.emod_nonneg (P (next48 false j) + d (next48 false j)) (by decide : (10 : Int) ≠ 0)
  have hp' := Int.emod_lt_of_pos (P (next48 false j) + d (next48 false j)) (by decide : (0 : Int) < 10)
  cases g <;> simp only [actualStep, Bool.false_eq_true, if_false, if_true] <;> omega

theorem witnessOK_semantics (tag : Nat) (w : CarryWitness) (h : witnessOK tag w = true) :
    (input tag 0 ≠ 9 ∧ w.nextAnchor < 48 ∧ output tag w w.nextAnchor ≠ 9) ∧
    CyclicCarry true (input tag) (bit w.ascending) ∧
    CyclicCarry false (input tag) (bit w.descending) ∧
    CyclicCarry true (output tag w) (bit w.nextAscending) ∧
    CyclicCarry false (output tag w) (bit w.nextDescending) := by
  have hh := Bool.and_eq_true_iff.mp h
  have hr (j : Nat) (hj : j < 48) :=
    of_decide_eq_true ((List.all_eq_true.mp hh.2) j (List.mem_range.mpr hj))
  refine ⟨of_decide_eq_true hh.1, ⟨fun j _ => bit_binary _ j, ?_⟩,
    ⟨fun j _ => bit_binary _ j, ?_⟩, ⟨fun j _ => bit_binary _ j, ?_⟩,
    ⟨fun j _ => bit_binary _ j, ?_⟩⟩
  · intro j hj; exact (hr j hj).1
  · intro j hj; exact (hr j hj).2.1
  · intro j hj; exact (hr j hj).2.2.1
  · intro j hj; exact (hr j hj).2.2.2

end PaperSpatialWeightsMod198
