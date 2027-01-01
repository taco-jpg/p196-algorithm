import P196.Foundations.LychrelDigitSums
import P196.DigitCarry.RunDynamics.CarrySwitch.DifferencePropagation

namespace N152CarrySeparation.CarrySwitchPhysicalEvolution
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open CarrySwitchDifferencePropagation
set_option Elab.async false

/-- The original complete pair-sum row, with no alteration of its carry input. -/
def rows (q : Nat → Nat) (L t : Nat) : Nat → Nat :=
  (iterPairs q L t).2

def fullWidth (q : Nat → Nat) (L t : Nat) : Nat :=
  (iterPairs q L t).1

/-- Only the strict outward half-word is used for adjacent differences. -/
def halfWidth (q : Nat → Nat) (L t : Nat) : Nat :=
  fullWidth q L t / 2

def low (q : Nat → Nat) (L t i : Nat) : Nat :=
  carry (rows q L t) i

def high (q : Nat → Nat) (L t i : Nat) : Nat :=
  carry (rows q L t) (fullWidth q L t - i)

/-- F is selected by the original full-word final carry being zero. -/
def isF (q : Nat → Nat) (L t : Nat) : Bool :=
  decide (carry (rows q L t) (fullWidth q L t) = 0)

/-- Every actual F step doubles the modulus; every actual G step preserves it. -/
def modulus (q : Nat → Nat) (L t : Nat) : Int :=
  (2 : Int) ^ noOverflowCount (rows q L) (fullWidth q L) t

/-- The exact original recurrence supplies all four RowStep clauses.
The G equation is used only at its original positive interior indices. -/
theorem original_row_step (q : Nat → Nat) (L t : Nat)
    (ha : Admissible L q) :
    RowStep (rows q L t) (rows q L (t+1))
      (low q L t) (high q L t)
      (halfWidth q L t) (halfWidth q L (t+1)) (isF q L t) := by
  let Q := rows q L t
  let W := fullWidth q L t
  have had : Admissible W Q := iterPairs_admissible q L t ha
  change RowStep Q (nextColumns Q W) (carry Q)
    (fun i => carry Q (W-i)) (W/2) (nextWidth Q W/2)
    (decide (carry Q W = 0))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hF
    have hc : carry Q W = 0 := of_decide_eq_true hF
    simp only [nextWidth, if_pos hc]
  · intro hG
    have hc : carry Q W ≠ 0 := of_decide_eq_false hG
    simp only [nextWidth, if_neg hc]
    omega
  · intro hF i hi
    have hc : carry Q W = 0 := of_decide_eq_true hF
    have hiW : i < W := by omega
    have hind : W-(i+1) = W-1-i := by omega
    simpa only [hind] using
      next_column_no_overflow Q W i hiW had.2.2.2.1 hc
  · intro hG i hi0 hi
    have hc0 : carry Q W ≠ 0 := of_decide_eq_false hG
    have hcBound : carry Q W ≤ 1 :=
      carry_bounded Q W had.2.2.1 W (Nat.le_refl W)
    have hc : carry Q W = 1 := by omega
    have hiW : i < W := by omega
    have hind : W-(i-1) = W-i+1 := by omega
    simpa only [hind] using
      next_column_overflow_interior Q W i hi0 hiW had.2.2.2.1 hc

/-- Admissibility and both carry-bit bounds come from the same original row.
No nonempty half-word is required. -/
theorem original_row_bounds (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) :
    ∀ t, Admissible (fullWidth q L t) (rows q L t) ∧
      (∀ i, i < halfWidth q L t → rows q L t i ≤ 18) ∧
      (∀ i, i ≤ halfWidth q L t →
        low q L t i ≤ 1 ∧ high q L t i ≤ 1) := by
  intro t
  have had : Admissible (fullWidth q L t) (rows q L t) :=
    iterPairs_admissible q L t ha
  refine ⟨had, ?_, ?_⟩
  · intro i hi
    have hiW : i < fullWidth q L t := by
      change i < fullWidth q L t / 2 at hi
      omega
    exact had.2.2.1 i hiW
  · intro i hi
    have hiW : i ≤ fullWidth q L t := by
      change i ≤ fullWidth q L t / 2 at hi
      omega
    change carry (rows q L t) i ≤ 1 ∧
      carry (rows q L t) (fullWidth q L t-i) ≤ 1
    exact ⟨carry_bounded _ _ had.2.2.1 _ hiW,
      carry_bounded _ _ had.2.2.1 _ (by omega)⟩

private theorem thirty_two_dvd_two_pow (n : Nat) (hn : 5 ≤ n) :
    (32 : Int) ∣ (2 : Int)^n := by
  have hAll : ∀ d : Nat, (32 : Int) ∣ (2 : Int)^(5+d) := by
    intro d
    induction d with
    | zero => exact ⟨1, by decide⟩
    | succ d ih =>
      obtain ⟨a, ha⟩ := ih
      refine ⟨a*2, ?_⟩
      calc
        (2 : Int)^(5+(d+1)) = (2 : Int)^(5+d)*2 := by
          simpa only [Nat.add_succ] using (Int.pow_succ (2 : Int) (5+d))
        _ = (32*a)*2 := congrArg (fun z : Int => z*2) ha
        _ = 32*(a*2) := Int.mul_assoc _ _ _
  have hSplit : n = 5+(n-5) := by omega
  simpa only [← hSplit] using hAll (n-5)

/-- The already-proved original scheduler supplies at least five F steps
within twelve steps. This theorem does not prove a new scheduler bound. -/
theorem original_modulus_relations (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) :
    modulus q L 0 = 1 ∧
    (∀ t, isF q L t = true →
      modulus q L (t+1) = 2*modulus q L t) ∧
    (∀ t, isF q L t = false →
      modulus q L (t+1) = modulus q L t) ∧
    5 ≤ noOverflowCount (rows q L) (fullWidth q L) 12 ∧
    (32 : Int) ∣ modulus q L 12 := by
  have hSchedule := nonoverflow_growth_bound q L 12 ha
  change 12 ≤ 2*noOverflowCount (rows q L) (fullWidth q L) 12+3
    at hSchedule
  have hFive : 5 ≤ noOverflowCount (rows q L) (fullWidth q L) 12 := by
    omega
  refine ⟨rfl, ?_, ?_, hFive, ?_⟩
  · intro t hF
    have hc : carry (rows q L t) (fullWidth q L t) = 0 :=
      of_decide_eq_true hF
    change (2 : Int)^noOverflowCount (rows q L) (fullWidth q L) (t+1) =
      2*(2 : Int)^noOverflowCount (rows q L) (fullWidth q L) t
    simp only [noOverflowCount, if_pos hc]
    exact Int.pow_succ' _ _
  · intro t hG
    have hc : carry (rows q L t) (fullWidth q L t) ≠ 0 :=
      of_decide_eq_false hG
    change (2 : Int)^noOverflowCount (rows q L) (fullWidth q L) (t+1) =
      (2 : Int)^noOverflowCount (rows q L) (fullWidth q L) t
    simp only [noOverflowCount, if_neg hc, Nat.add_zero]
  · exact thirty_two_dvd_two_pow _ hFive

#print axioms original_row_step
#print axioms original_row_bounds
#print axioms original_modulus_relations

end N152CarrySeparation.CarrySwitchPhysicalEvolution
