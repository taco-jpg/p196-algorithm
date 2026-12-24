import P196.Agent1PeriodicEighteenReturn.RunAncestry
import P196.Agent104P620Witness.PrefixInverse
import P196.Drafts.Agent19Session8ff2acAgent19Session8ff2ac.ResidualFivePredecessorFilter

/-!
# Actual predecessors of the exceptional nine-nine exterior

The existing six-row ValidEdge nine-sum classification is reused for
both nongrowth columns. The overflow root is supplied by the existing
SevenColumn inverse. Every inner carry below is computed from the same
complete admissible source, including at overlapping small widths.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry Agent105DecoderLocal9df76b

set_option Elab.async false
set_option maxHeartbeats 2000000

/-- The original decoder edge with all four ports fixed to actual carries.
This is an application of the two physical column equations. -/
private theorem nine_nine_actual_pair_edge (r : Nat → Nat) (L i : Nat)
    (ha : Admissible L r) (hi : i < L) :
    ValidEdge ((r i + carry r i) % 10)
      ((r i + carry r (L - 1 - i)) % 10)
      (carry r i) (carry r (L - i))
      ⟨r i, carry r (i + 1), carry r (L - 1 - i)⟩ := by
  obtain ⟨hlow, hhigh⟩ := folded_carry_transition r L i hi ha.2.2.2.1
  refine ⟨ha.2.2.1 i hi,
    carry_bounded r L ha.2.2.1 (i + 1) (by omega),
    carry_bounded r L ha.2.2.1 (L - 1 - i) (by omega), ?_, ?_⟩
  · rw [hlow]
    exact (Nat.mod_add_div (r i + carry r i) 10).symm
  · rw [hhigh]
    exact (Nat.mod_add_div (r i + carry r (L - 1 - i)) 10).symm

/-- The exceptional nine-nine target has the stated two actual carry
branches. Its complete source has width at least three, so width two
cannot satisfy either branch. -/
theorem incoming_nine_nine (r : Nat → Nat) (L : Nat)
    (ha : Admissible L r) (hL : 2 ≤ L)
    (hhead : nextColumns r L 0 = 9) (hsecond : nextColumns r L 1 = 9) :
    3 ≤ L ∧
      ((carry r L = 0 ∧ r 0 = 4 ∧ (r 1 = 9 ∨ r 1 = 14) ∧
        carry r (L - 2) = 1) ∨
       (carry r L = 1 ∧ r 0 = 18 ∧
        (r 1 = 0 ∨ (r 1 = 9 ∧ carry r (L - 2) = 1)))) := by
  have hrangeZero := ha.2.2.1 0 ha.1
  have hrangeOne := ha.2.2.1 1 (by omega)
  have hterminal := carry_bounded r L ha.2.2.1 L (by omega)
  have hhighBit := carry_bounded r L ha.2.2.1 (L - 1) (by omega)
  have hinnerBit := carry_bounded r L ha.2.2.1 (L - 2) (by omega)
  have htop := carry_top r L ha
  have hback := (folded_carry_transition r L 1 (by omega) ha.2.2.2.1).2
  rw [show L - 1 - 1 = L - 2 by omega] at hback
  have hbranches :
      (carry r L = 0 ∧ r 0 = 4 ∧ (r 1 = 9 ∨ r 1 = 14) ∧
        carry r (L - 2) = 1) ∨
      (carry r L = 1 ∧ r 0 = 18 ∧
        (r 1 = 0 ∨ (r 1 = 9 ∧ carry r (L - 2) = 1))) := by
    by_cases hg : carry r L = 0
    · left
      have hrootSum := (next_no_overflow r L 0 ha hg ha.1).symm.trans hhead
      have hrootEdge := nine_nine_actual_pair_edge r L 0 ha ha.1
      have hrootClass :=
        (Agent103.ResidualFivePredecessorFilter.validEdge_sum_nine_iff hrootSum
          (carry_bounded r L ha.2.2.1 0 (by omega))
          (carry_bounded r L ha.2.2.1 (L - 0) (by omega))).mp hrootEdge
      dsimp only at hrootClass
      simp only [Nat.sub_zero, Nat.zero_add, Nat.add_zero,
        show carry r 0 = 0 from rfl, hg] at hrootClass
      have hrootData : r 0 = 4 ∧ carry r (L - 1) = 1 := by omega
      obtain ⟨hr0, hhigh⟩ := hrootData
      have hc1 : carry r 1 = 0 := by simp [carry, hr0]
      have hsum := (next_no_overflow r L 1 ha hg (by omega)).symm.trans hsecond
      have hedge := nine_nine_actual_pair_edge r L 1 ha (by omega)
      have hclass :=
        (Agent103.ResidualFivePredecessorFilter.validEdge_sum_nine_iff hsum
          (carry_bounded r L ha.2.2.1 1 (by omega)) hhighBit).mp hedge
      dsimp only at hclass
      rw [show L - 1 - 1 = L - 2 by omega, hc1, hhigh] at hclass
      have hsource : (r 1 = 9 ∨ r 1 = 14) ∧ carry r (L - 2) = 1 := by omega
      exact ⟨hg, hr0, hsource.1, hsource.2⟩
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
      by_cases hnine : r 1 = 9
      · right
        refine ⟨hnine, ?_⟩
        rw [hnine] at hemit hback
        omega
      · left
        have hhigh : carry r (L - 1) = 0 := by
          by_cases hone : carry r (L - 1) = 1
          · rw [hone] at hemit hback
            omega
          · omega
        rw [hhigh] at hemit hback
        omega
  have hwide : 3 ≤ L := by
    by_cases htwo : L = 2
    · have hs := ha.2.2.2.1 0 ha.1
      rw [show L - 1 - 0 = 1 by omega] at hs
      rcases hbranches with ⟨_, hr0, hr1, _⟩ | ⟨_, hr0, hr1⟩ <;> omega
    · omega
  exact ⟨hwide, hbranches⟩

/-- Exact inverse of the actual nine-nine prefix. The nongrowth source
four-nine or four-fourteen branch requires its actual reflected carry to
be one. The overflowing eighteen-zero branch allows either inner carry;
the eighteen-nine branch requires the actual inner carry to be one. -/
theorem next_nine_nine_iff (r : Nat → Nat) (L : Nat)
    (ha : Admissible L r) (hL : 2 ≤ L) :
    (nextColumns r L 0 = 9 ∧ nextColumns r L 1 = 9) ↔
      ((carry r L = 0 ∧ r 0 = 4 ∧ (r 1 = 9 ∨ r 1 = 14) ∧
        carry r (L - 2) = 1) ∨
       (carry r L = 1 ∧ r 0 = 18 ∧
        (r 1 = 0 ∨ (r 1 = 9 ∧ carry r (L - 2) = 1)))) := by
  constructor
  · rintro ⟨hhead, hsecond⟩
    exact (incoming_nine_nine r L ha hL hhead hsecond).2
  · intro hshape
    have hinnerBit := carry_bounded r L ha.2.2.1 (L - 2) (by omega)
    have hback := (folded_carry_transition r L 1 (by omega) ha.2.2.2.1).2
    rw [show L - 1 - 1 = L - 2 by omega] at hback
    rcases hshape with ⟨hg, hr0, hvalues, hinner⟩ | ⟨hg, hr0, hvalues⟩
    · have hc1 : carry r 1 = 0 := by simp [carry, hr0]
      have hhigh : carry r (L - 1) = 1 := by
        rcases hvalues with hv | hv <;> rw [hv, hinner] at hback <;> omega
      constructor
      · have hroot := next_no_overflow r L 0 ha hg ha.1
        simp only [carry, Nat.add_zero, Nat.sub_zero] at hroot
        rw [hr0, hhigh] at hroot
        simpa using hroot
      · have hemit := next_no_overflow r L 1 ha hg (by omega)
        rw [show L - 1 - 1 = L - 2 by omega, hc1, hinner] at hemit
        rcases hvalues with hv | hv <;> rw [hv] at hemit <;> simpa using hemit
    · have hc1 : carry r 1 = 1 := by simp [carry, hr0]
      constructor
      · simpa [hr0] using next_overflow_zero r L ha hg
      · have hemit := next_overflow_pos r L 1 ha hg (by decide) (by omega)
        simp only [Nat.reduceSub] at hemit
        rw [hc1, hr0] at hemit
        rcases hvalues with hzero | ⟨hnine, hinner⟩
        · have hhigh : carry r (L - 1) = 0 := by
            rw [hzero] at hback
            omega
          rw [hzero, hhigh] at hemit
          simpa using hemit
        · have hhigh : carry r (L - 1) = 1 := by
            rw [hnine, hinner] at hback
            omega
          rw [hnine, hhigh] at hemit
          simpa using hemit

#print axioms incoming_nine_nine
#print axioms next_nine_nine_iff

end Direct196Nongrowth
