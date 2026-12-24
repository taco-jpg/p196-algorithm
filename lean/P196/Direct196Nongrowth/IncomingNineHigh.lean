import P196.Agent1PeriodicEighteenReturn.RunAncestry
import P196.Agent104P620Witness.PrefixInverse

/-!
# Complete predecessors of a nine-high exterior

For an actual complete admissible word, the target prefix nine, a with
10 <= a <= 18 has three source branches. The nongrowth branch retains
the actual reflected carry at L - 2; the two overflow branches retain
the actual terminal carry and source coefficients.

The existing SevenColumn.overflowFirst_eq supplies the overflowing root
inverse. The new second-column classification uses the physical emission
and reflected-carry equations, with no independently selected carry port.
No inverse enumerator is evaluated and no orbit-entry claim is made.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry

set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Every actual predecessor of a nine-high prefix belongs to the stated
nongrowth or overflow branch. The nongrowth parity is the actual carry
at the complete source's reflected inner position. -/
theorem incoming_nine_high (r : Nat → Nat) (L a : Nat)
    (ha : Admissible L r) (hL : 2 ≤ L) (hlo : 10 ≤ a) (hhi : a ≤ 18)
    (hhead : nextColumns r L 0 = 9) (hsecond : nextColumns r L 1 = a) :
    (carry r L = 0 ∧ r 0 = 4 ∧ r 1 = 10 + a / 2 ∧
      carry r (L - 2) = a % 2 ∧ a ≤ 17) ∨
    (carry r L = 1 ∧ r 0 = 18 ∧
      (r 1 = a ∨ (r 1 = a - 9 ∧ a ≤ 17))) := by
  have hrangeZero := ha.2.2.1 0 ha.1
  have hrangeOne := ha.2.2.1 1 (by omega)
  have hterminal := carry_bounded r L ha.2.2.1 L (by omega)
  have hhighBit := carry_bounded r L ha.2.2.1 (L - 1) (by omega)
  have hinnerBit := carry_bounded r L ha.2.2.1 (L - 2) (by omega)
  have htop := carry_top r L ha
  have hback := (folded_carry_transition r L 1 (by omega) ha.2.2.2.1).2
  rw [show L - 1 - 1 = L - 2 by omega] at hback
  by_cases hg : carry r L = 0
  · left
    have hroot := next_no_overflow r L 0 ha hg ha.1
    simp only [carry, Nat.add_zero, Nat.sub_zero] at hroot
    rw [hg] at htop
    have hrootData : r 0 = 4 ∧ carry r (L - 1) = 1 := by omega
    obtain ⟨hr0, hhigh⟩ := hrootData
    have hc1 : carry r 1 = 0 := by simp [carry, hr0]
    have hemit := next_no_overflow r L 1 ha hg (by omega)
    rw [show L - 1 - 1 = L - 2 by omega, hsecond, hc1] at hemit
    simp only [Nat.add_zero] at hemit
    rw [hhigh] at hback
    have hhighDigit : (r 1 + carry r (L - 2)) % 10 =
        r 1 + carry r (L - 2) - 10 := by omega
    rw [hhighDigit] at hemit
    have hsourceHigh : 10 ≤ r 1 := by
      apply Classical.byContradiction
      intro hsmall
      have hmod : r 1 % 10 = r 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hemit
      omega
    have hlowDigit : r 1 % 10 = r 1 - 10 := by omega
    rw [hlowDigit] at hemit
    have hvalue : a = 2 * (r 1 - 10) + carry r (L - 2) := by omega
    have hquot : a / 2 = r 1 - 10 := by omega
    have hrem : a % 2 = carry r (L - 2) := by omega
    exact ⟨hg, hr0, by omega, hrem.symm, by omega⟩
  · right
    have hover : carry r L = 1 := by omega
    have hboundary := next_overflow_zero r L ha hover
    have hrootCarry : SevenColumn.carry (r 0) (carry r (L - 1)) = 1 := by
      change (r 0 + carry r (L - 1)) / 10 = 1
      omega
    have hrootValue : 9 = 1 + SevenColumn.lowDigit (r 0) 0 := by
      simp only [SevenColumn.lowDigit, Nat.add_zero]
      omega
    have hroot := SevenColumn.overflowFirst_eq
      (by omega : r 0 < 19) (by omega : carry r (L - 1) < 2)
      hrootCarry hrootValue
    have hr0 : r 0 = 18 := by
      simpa [SevenColumn.overflowFirst] using hroot.2.symm
    have hc1 : carry r 1 = 1 := by simp [carry, hr0]
    have hemit := next_overflow_pos r L 1 ha hover (by decide) (by omega)
    simp only [Nat.reduceSub] at hemit
    rw [hsecond, hc1, hr0] at hemit
    refine ⟨hover, hr0, ?_⟩
    by_cases hsourceHigh : 10 ≤ r 1
    · left
      have hhigh : carry r (L - 1) = 1 := by omega
      rw [hhigh] at hemit
      omega
    · right
      have hsourceLow : r 1 ≤ 8 := by
        by_cases hnine : r 1 = 9
        · rw [hnine] at hemit
          omega
        · omega
      have hhigh : carry r (L - 1) = 0 := by omega
      rw [hhigh] at hemit
      exact ⟨by omega, by omega⟩

/-- Exact complete-word inverse classification of the nine-high prefix.
Each carry in the source description is computed from the same `r`.
The width-two case is included without treating its reflected carry as free. -/
theorem next_nine_high_iff (r : Nat → Nat) (L a : Nat)
    (ha : Admissible L r) (hL : 2 ≤ L) (hlo : 10 ≤ a) (hhi : a ≤ 18) :
    (nextColumns r L 0 = 9 ∧ nextColumns r L 1 = a) ↔
      ((carry r L = 0 ∧ r 0 = 4 ∧ r 1 = 10 + a / 2 ∧
        carry r (L - 2) = a % 2 ∧ a ≤ 17) ∨
       (carry r L = 1 ∧ r 0 = 18 ∧
        (r 1 = a ∨ (r 1 = a - 9 ∧ a ≤ 17)))) := by
  constructor
  · rintro ⟨hhead, hsecond⟩
    exact incoming_nine_high r L a ha hL hlo hhi hhead hsecond
  · intro hshape
    have hrangeOne := ha.2.2.1 1 (by omega)
    have hinnerBit := carry_bounded r L ha.2.2.1 (L - 2) (by omega)
    have hback := (folded_carry_transition r L 1 (by omega) ha.2.2.2.1).2
    rw [show L - 1 - 1 = L - 2 by omega] at hback
    rcases hshape with ⟨hg, hr0, hr1, hinner, hsmall⟩ | ⟨hg, hr0, hsource⟩
    · have hsourceHigh : 10 ≤ r 1 := by omega
      have hhigh : carry r (L - 1) = 1 := by omega
      have hc1 : carry r 1 = 0 := by simp [carry, hr0]
      constructor
      · have hroot := next_no_overflow r L 0 ha hg ha.1
        simp only [carry, Nat.add_zero, Nat.sub_zero] at hroot
        rw [hr0, hhigh] at hroot
        simpa using hroot
      · have hemit := next_no_overflow r L 1 ha hg (by omega)
        rw [show L - 1 - 1 = L - 2 by omega, hc1, hr1, hinner] at hemit
        simp only [Nat.add_zero] at hemit
        have hquotBound : a / 2 ≤ 8 := by omega
        have hremBound : a % 2 ≤ 1 := by omega
        have hlowDigit : (10 + a / 2) % 10 = a / 2 := by omega
        have hhighDigit : (10 + a / 2 + a % 2) % 10 = a / 2 + a % 2 := by omega
        rw [hlowDigit, hhighDigit] at hemit
        have hdecomp := Nat.mod_add_div a 2
        omega
    · have hc1 : carry r 1 = 1 := by simp [carry, hr0]
      constructor
      · simpa [hr0] using next_overflow_zero r L ha hg
      · have hemit := next_overflow_pos r L 1 ha hg (by decide) (by omega)
        simp only [Nat.reduceSub] at hemit
        rw [hc1, hr0] at hemit
        rcases hsource with hr1 | ⟨hr1, hsmall⟩
        · have hsourceHigh : 10 ≤ r 1 := by omega
          have hhigh : carry r (L - 1) = 1 := by omega
          rw [hr1, hhigh] at hemit
          omega
        · have hsourceLow : r 1 ≤ 8 := by omega
          have hhigh : carry r (L - 1) = 0 := by omega
          rw [hr1, hhigh] at hemit
          omega

#print axioms incoming_nine_high
#print axioms next_nine_high_iff

end Direct196Nongrowth
