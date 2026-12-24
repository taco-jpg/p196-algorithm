import P196.Agent1PeriodicEighteenReturn.RunAncestry
import P196.Drafts.Agent106RunBirths.ModuleAttempt01
import P196.Drafts.Agent106RunBirths.OverflowBirths

/-!
# The actual ancestry of a nine-eighteen exterior

At every source width at least two, an actual next paired word begins
with nine and eighteen exactly when the complete original paired word
begins with two eighteens. The actual transition necessarily overflows.

The extreme-coefficient classifications are imported, not reproved.
The additional constraint couples them to the physical outer column.
No claim of entry into the orbit starting at 196 is made.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry

/-- The complete actual predecessor of a nine-eighteen prefix must
overflow and must itself start with eighteen, eighteen. -/
theorem incoming_nine_eighteen (r : Nat → Nat) (L : Nat)
    (ha : Admissible L r) (hL : 2 ≤ L)
    (hhead : nextColumns r L 0 = 9)
    (hsecond : nextColumns r L 1 = 18) :
    carry r L = 1 ∧ r 0 = 18 ∧ r 1 = 18 := by
  have hrange := ha.2.2.1 0 ha.1
  have hterminal := carry_bounded r L ha.2.2.1 L (by omega)
  have hhighBit := carry_bounded r L ha.2.2.1 (L - 1) (by omega)
  have htop := carry_top r L ha
  by_cases hg : carry r L = 0
  · exfalso
    have hroot := next_no_overflow r L 0 ha hg ha.1
    simp only [carry, Nat.add_zero, Nat.sub_zero] at hroot
    rw [hg] at htop
    have hrootData : r 0 = 4 ∧ carry r (L - 1) = 1 := by omega
    obtain ⟨hr0, hhigh⟩ := hrootData
    have hlow : carry r 1 = 0 := by
      change (r 0 + 0) / 10 = 0
      rw [hr0]
    have hclass := (Agent106.NoOverflowBirths.next_eighteen_iff_bits
      r L 1 ha (by omega) hg).1 hsecond
    rcases hclass with ⟨_, hlowOne, _⟩ | ⟨hr1, _, hinnerZero⟩
    · omega
    · have hback := (folded_carry_transition r L 1 (by omega) ha.2.2.2.1).2
      rw [hr1, hinnerZero] at hback
      omega
  · have hover : carry r L = 1 := by omega
    have hroot := next_overflow_zero r L ha hover
    rw [hover] at htop
    have hr0 : r 0 = 18 := by omega
    have hclass := (RunBirths.Overflow.next_column_eighteen_iff
      r L 1 ha (by omega) (by omega) hover).1 hsecond
    simp only [Nat.sub_self] at hclass
    exact ⟨hover, hr0, by omega⟩

/-- Exact exterior-preimage characterization at the original physical
width. The reverse direction also derives the actual overflow. -/
theorem next_nine_eighteen_iff (r : Nat → Nat) (L : Nat)
    (ha : Admissible L r) (hL : 2 ≤ L) :
    (nextColumns r L 0 = 9 ∧ nextColumns r L 1 = 18) ↔
      (r 0 = 18 ∧ r 1 = 18) := by
  constructor
  · rintro ⟨hhead, hsecond⟩
    exact (incoming_nine_eighteen r L ha hL hhead hsecond).2
  · rintro ⟨hr0, hr1⟩
    have hhighBit := carry_bounded r L ha.2.2.1 (L - 1) (by omega)
    have htop := carry_top r L ha
    rw [hr0] at htop
    have hover : carry r L = 1 := by omega
    constructor
    · simpa [hr0] using next_overflow_zero r L ha hover
    · exact (RunBirths.Overflow.next_column_eighteen_iff
        r L 1 ha (by omega) (by omega) hover).2 (Or.inl ⟨hr0, hr1⟩)

#print axioms incoming_nine_eighteen
#print axioms next_nine_eighteen_iff

end Direct196Nongrowth
