import P196.Agent104P620Witness.ActualPrefix

/-!
A coherent three-column lift of the four-step, one-overflow prefix cycle.
Every transition uses the existing exact forwardPrefix with one binary
inward carry. The three retained columns evolve together; no independent
carry is assigned between the second and third columns. This is a finite
prefix relaxation certificate, not an ordinary decimal periodic orbit.
-/

namespace X07AdaptiveZeros.OuterThreeCycle
open SevenColumnProjection

def p0 : List Nat := [1,5,10]
def p1 : List Nat := [2,11,1]
def p2 : List Nat := [5,2,3]
def p3 : List Nat := [10,4,6]

def PrefixOK (s : List Nat) : Prop :=
  s.length=3 ∧ 0<s.headD 0 ∧ ∀ a ∈ s, a≤18

theorem cycle_domains :
    PrefixOK p0 ∧ PrefixOK p1 ∧ PrefixOK p2 ∧ PrefixOK p3 := by
  simp [PrefixOK,p0,p1,p2,p3]

theorem three_cycle_forward :
    forwardPrefix p0 1=p1 ∧ forwardPrefix p1 0=p2 ∧
    forwardPrefix p2 0=p3 ∧ forwardPrefix p3 0=p0 := by
  decide

theorem three_cycle_overflows :
    (highDigits p0 1).1=0 ∧ (highDigits p1 0).1=0 ∧
    (highDigits p2 0).1=0 ∧ (highDigits p3 0).1=1 := by
  decide

/-- The displayed two-column cycle and its boundary carries are obtained
by restricting this single coherent three-column trajectory. -/
theorem coherent_two_column_lift :
    p0.take 2=[1,5] ∧ p1.take 2=[2,11] ∧
    p2.take 2=[5,2] ∧ p3.take 2=[10,4] ∧
    (highDigits (p0.drop 2) 1).1=1 ∧
    (highDigits (p1.drop 2) 0).1=0 ∧
    (highDigits (p2.drop 2) 0).1=0 ∧
    (highDigits (p3.drop 2) 0).1=0 := by
  decide

/-- An arbitrary signed potential on three retained columns cannot improve
the coefficient four in the time-per-overflow inequality on all admitted
prefix edges. Additional full-word compatibility could still remove edges. -/
theorem three_prefix_potential_rate_lower_bound (weight allowance : Int)
    (H : List Nat → Int)
    (hbound : ∀ s e, PrefixOK s → e≤1 →
      H (forwardPrefix s e)+weight≤H s+allowance*((highDigits s e).1:Int)) :
    4*weight≤allowance := by
  have h0 := hbound p0 1 cycle_domains.1 (by decide)
  have h1 := hbound p1 0 cycle_domains.2.1 (by decide)
  have h2 := hbound p2 0 cycle_domains.2.2.1 (by decide)
  have h3 := hbound p3 0 cycle_domains.2.2.2 (by decide)
  rw [three_cycle_forward.1,three_cycle_overflows.1] at h0
  rw [three_cycle_forward.2.1,three_cycle_overflows.2.1] at h1
  rw [three_cycle_forward.2.2.1,three_cycle_overflows.2.2.1] at h2
  rw [three_cycle_forward.2.2.2,three_cycle_overflows.2.2.2] at h3
  simp only [Int.natCast_zero,Int.natCast_one,Int.mul_zero,Int.mul_one,
    Int.add_zero] at h0 h1 h2 h3
  omega

theorem no_stronger_three_prefix_coefficient (allowance : Int)
    (H : List Nat → Int) (hlt : allowance<4) :
    ¬(∀ s e, PrefixOK s → e≤1 →
      H (forwardPrefix s e)+1≤H s+allowance*((highDigits s e).1:Int)) := by
  intro h
  have hb := three_prefix_potential_rate_lower_bound 1 allowance H h
  omega

#print axioms cycle_domains
#print axioms three_cycle_forward
#print axioms three_cycle_overflows
#print axioms coherent_two_column_lift
#print axioms three_prefix_potential_rate_lower_bound
#print axioms no_stronger_three_prefix_coefficient

end X07AdaptiveZeros.OuterThreeCycle
