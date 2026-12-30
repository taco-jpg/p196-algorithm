import P196.CarryArithmetic.SpatialWeightsMod198.CarryTables
import P196.CarryArithmetic.SpatialWeightsMod198.Domain
import P196.CarryArithmetic.SpatialWeightsMod198.Linear

/-! The exact768-variable equation for each literal test. Perturbation
equations subtract the unperturbed equation at the same phase, matching
the committed sparse integer certificate generator. -/

namespace PaperSpatialWeightsMod198

open PaperBulkLinearCharges MovingCorridorFlux PaperAffineRuns

def carryTable : Nat → List CarryWitness
  | 0 => carryTable0
  | 1 => carryTable1
  | 2 => carryTable2
  | 3 => carryTable3
  | 4 => carryTable4
  | 5 => carryTable5
  | 6 => carryTable6
  | _ => carryTable7

def witness (tag : Nat) : CarryWitness :=
  (carryTable (phase tag)).getD (slot tag) emptyWitness

def oldD (tag : Nat) : Nat → Int := bit (witness tag).descending
def newD (tag : Nat) : Nat → Int := bit (witness tag).nextDescending
def newRow (tag : Nat) : Nat → Int := output tag (witness tag)

def charge (x : Nat → Int) (t : Nat) (P d : Nat → Int) : Int :=
  prefixSum (fun j => P j * x (48 * t + j) + d j * x (384 + 48 * t + j)) 48

def signature (x : Nat → Int) (tag : Nat) : Int :=
  charge x (nextPhase tag) (newRow tag) (newD tag) -
    multiplier tag * charge x (phase tag) (input tag) (oldD tag)

def difference (f : Nat → Nat → Int) (tag j : Nat) : Int :=
  if slot tag = 0 then f tag j else f tag j - f (baseTag (phase tag)) j

theorem difference_eq (f : Nat → Nat → Int) (tag : Nat) :
    difference f tag = if slot tag = 0 then f tag else
      (fun j => f tag j - f (baseTag (phase tag)) j) := by
  funext j
  by_cases h : slot tag = 0 <;> simp only [difference, h, if_true, if_false]

def cellTerms (tag j : Nat) : Terms := [
  (48 * nextPhase tag + j, difference newRow tag j),
  (48 * phase tag + j, -multiplier tag * difference input tag j),
  (384 + 48 * nextPhase tag + j, difference newD tag j),
  (384 + 48 * phase tag + j, -multiplier tag * difference oldD tag j)]

def equationTerms (tag : Nat) : Terms :=
  ((List.range 48).flatMap (cellTerms tag)).filter (fun term => term.2 != 0)

def equationValue (x : Nat → Int) (tag : Nat) : Int :=
  charge x (nextPhase tag) (difference newRow tag) (difference newD tag) -
    multiplier tag * charge x (phase tag) (difference input tag) (difference oldD tag)

theorem evaluate_nonzero_filter (ts : Terms) (x : Nat → Int) :
    evaluate (ts.filter (fun term => term.2 != 0)) x = evaluate ts x := by
  induction ts with
  | nil => rfl
  | cons term ts ih =>
    rcases term with ⟨i, c⟩
    by_cases hc : c = 0
    · simp [hc, evaluate, ih]
    · simp [hc, evaluate, ih]

theorem evaluate_range (n : Nat) (f : Nat → Terms) (x : Nat → Int) :
    evaluate ((List.range n).flatMap f) x = prefixSum (fun j => evaluate (f j) x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton,
      evaluate_append, prefixSum, ih]

theorem equationTerms_evaluate (x : Nat → Int) (tag : Nat) :
    evaluate (equationTerms tag) x = equationValue x tag := by
  unfold equationTerms
  rw [evaluate_nonzero_filter, evaluate_range]
  unfold equationValue charge
  rw [← sum_mul_left, ← sum_sub]
  apply sum_congr
  intro j _
  simp only [cellTerms, evaluate, Int.add_zero]
  simp only [Int.neg_mul, Int.mul_assoc, Int.mul_add]
  omega

theorem charge_sub (x : Nat → Int) (t : Nat) (P Q d e : Nat → Int) :
    charge x t (fun j => P j - Q j) (fun j => d j - e j) =
      charge x t P d - charge x t Q e := by
  unfold charge
  rw [← sum_sub]
  apply sum_congr
  intro j _
  rw [Int.sub_mul, Int.sub_mul]
  omega

theorem reference_phase_data (tag : Nat) :
    phase (baseTag (phase tag)) = phase tag ∧
      nextPhase (baseTag (phase tag)) = nextPhase tag ∧
      multiplier (baseTag (phase tag)) = multiplier tag := by
  have hp := (baseTag_data (phase tag)).1
  simp only [nextPhase, multiplier, clock, hp, and_self]

theorem equationValue_signature (x : Nat → Int) (tag : Nat) :
    equationValue x tag = if slot tag = 0 then signature x tag else
      signature x tag - signature x (baseTag (phase tag)) := by
  obtain ⟨hp, hn, hm⟩ := reference_phase_data tag
  by_cases hz : slot tag = 0
  · simp only [equationValue, difference_eq, hz, if_true, signature]
  · simp only [equationValue, difference_eq, hz, if_false, signature, hp, hn, hm]
    rw [charge_sub, charge_sub, Int.mul_sub]
    omega

theorem source_equation_cong (M : Int) (x : Nat → Int) (tag : Nat)
    (ht : Cong M (signature x tag) 0)
    (hb : Cong M (signature x (baseTag (phase tag))) 0) :
    Cong M (evaluate (equationTerms tag) x) 0 := by
  rw [equationTerms_evaluate, equationValue_signature]
  split
  · exact ht
  · simpa only [Int.sub_zero] using ht.sub hb

end PaperSpatialWeightsMod198
