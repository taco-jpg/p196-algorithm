import P196.Periodic.Bulk.BulkExamples.Table
import P196.Periodic.AffineReturns.PermutationReturns.Cycles

/-! Actual bidirectional schoolbook carries for the saturated forced-overflow
bulk map in REPORT_214 Section 5. These are periodic interior rows, not a claim
that a finite decimal integer can overflow at every ordinary step. -/

namespace PaperForcedOverflow

open PaperBulkFixedPoints PaperMixedCarries PaperBulkExamples PaperAffineDynamics
open PaperPermutationReturns

def Saturated (q : Row) : Prop := ∀ i, 0 < q i ∧ q i < 18 ∧ q i ≠ 9

def forced (q : Row) : Row := fun i => q i % 9 + q (i - 1) % 9

def lowCarry (q : Row) : Row := fun i => q (i - 1) / 10
def highCarry (q : Row) : Row := fun i => q i / 10

theorem carry_reset (q c : Nat) (hq : q ≤ 18) (hn : q ≠ 9) (hc : c ≤ 1) :
    (q + c) / 10 = q / 10 := by omega

theorem adjacent_digits (a b : Nat) (ha0 : 0 < a) (ha : a < 18) (ha9 : a ≠ 9)
    (hb0 : 0 < b) (hb : b < 18) (hb9 : b ≠ 9) :
    (a + b / 10) % 10 + (b + a / 10) % 10 = a % 9 + b % 9 := by omega

theorem saturated_output {q v c h : Row} (s : Step true q v c h)
    (hq : Saturated q) : v = forced q := by
  funext i
  have hi := hq i
  have hp := hq (i - 1)
  have hc := s.low (i - 1)
  rw [Int.sub_add_cancel, carry_reset _ _ (by omega) hp.2.2 (s.lowBit _)] at hc
  have hh := s.high i
  rw [carry_reset _ _ (by omega) hi.2.2 (s.highBit _)] at hh
  rw [s.output i]
  simp only [if_true, lowerDigit, upperDigit, Int.sub_add_cancel, hc, hh, forced]
  exact adjacent_digits _ _ hi.1 hi.2.1 hi.2.2 hp.1 hp.2.1 hp.2.2

/-- Conversely the derived adjacent-residue map always has genuine compatible
schoolbook carries as long as its input belongs to the stated alphabet. -/
theorem saturated_step (q : Row) (hq : Saturated q) :
    Step true q (forced q) (lowCarry q) (highCarry q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; have := hq i; omega
  · intro i; have := hq (i - 1); unfold lowCarry; omega
  · intro i; have := hq i; unfold highCarry; omega
  · intro i
    simp only [lowCarry, Int.add_sub_cancel]
    have hi := hq i
    have hp := hq (i - 1)
    exact (carry_reset _ _ (by omega) hi.2.2 (by omega)).symm
  · intro i
    have hi := hq i
    have hp := hq (i + 1)
    exact (carry_reset _ _ (by omega) hi.2.2 (by unfold highCarry; omega)).symm
  · intro i
    have hi := hq i
    have hp := hq (i - 1)
    simp only [forced, if_true, lowerDigit, upperDigit, lowCarry, highCarry, Int.sub_add_cancel]
    exact (adjacent_digits _ _ hi.1 hi.2.1 hi.2.2 hp.1 hp.2.1 hp.2.2).symm

theorem saturated_cyclic_step (p : Nat) (hp : 0 < p) (q : Row)
    (hq : Saturated q) (hperiod : ∀ i, q (i + (p : Int)) = q i) :
    CyclicStep p true q (forced q) (lowCarry q) (highCarry q) := by
  refine ⟨saturated_step q hq, hp, hperiod, ?_, ?_⟩
  · intro i
    unfold lowCarry
    rw [show i + (p : Int) - 1 = (i - 1) + (p : Int) by omega, hperiod]
  · intro i; unfold highCarry; rw [hperiod]

theorem periodic_integer_multiple (q : Row) (p : Nat)
    (hperiod : ∀ i, q (i + (p : Int)) = q i) (i n : Int) :
    q (i + (p : Int) * n) = q i := by
  have hf : ∀ n : Int, q (i + (p : Int) * (n + 1)) = q (i + (p : Int) * n) := by
    intro n
    rw [Int.mul_add, Int.mul_one, ← Int.add_assoc, hperiod]
  have he := constant_of_next (fun n => q (i + (p : Int) * n)) hf n
  simpa using he

theorem periodic_index (q : Row) (p : Nat) (hp : 0 < p)
    (hperiod : ∀ i, q (i + (p : Int)) = q i) (i : Int) :
    q i = q (index p i : Int) := by
  have he := periodic_integer_multiple q p hperiod (i % (p : Int)) (i / (p : Int))
  rw [Int.emod_add_ediv] at he
  have hr : 0 ≤ i % (p : Int) := Int.emod_nonneg _ (by omega)
  simpa only [index, Int.toNat_of_nonneg hr] using he

theorem forced_periodic (q : Row) (p : Nat)
    (hperiod : ∀ i, q (i + (p : Int)) = q i) :
    ∀ i, forced q (i + (p : Int)) = forced q i := by
  intro i
  unfold forced
  rw [hperiod, show i + (p : Int) - 1 = (i - 1) + (p : Int) by omega, hperiod]

theorem actual_orbit_eq (q : Nat → Row) (c h : Nat → Row)
    (hs : ∀ t, Step true (q t) (q (t + 1)) (c t) (h t))
    (ha : ∀ t, Saturated (q t)) (t : Nat) : q t = iter forced (q 0) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [saturated_output (hs t) (ha t), ih]
    rfl

#print axioms saturated_output
#print axioms saturated_cyclic_step
#print axioms actual_orbit_eq

end PaperForcedOverflow
