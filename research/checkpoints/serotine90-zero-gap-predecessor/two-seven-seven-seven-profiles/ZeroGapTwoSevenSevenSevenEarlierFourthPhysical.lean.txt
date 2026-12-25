import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourth

/-!
Physical transfer for the distinct fourth emission5+9*c.
The common first-three prefix theorem is a separate dependency. This adapter
retains its actual low/high third cuts as hypotheses and does not reprove it.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourthPhysical

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourth

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Transfer the scalar fourth alternative onto the SAME actual source row.
The low/high third cuts are supplied explicitly; no ancestor existence
or orbit membership follows from this conditional local statement. -/
theorem nongrowth_fourth_five_affine_actual_cuts
    (q : Nat → Nat) (L a b c : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (hng : carry q L = 0)
    (haBit : a ≤ 1) (hbBit : b ≤ 1) (hcBit : c ≤ 1)
    (hl3 : carry q 3 = 1-a)
    (hr3 : carry q (L-3) = 1-b)
    (he3 : nextColumns q L 3 = 5+9*c) :
    carry q 4 = 1-b ∧
    ((c = 0 ∧ q 3 = 2+10*(1-b) ∧ carry q (L-4) = a) ∨
     (c = 1 ∧ q 3 = 6+a+10*(1-b) ∧ carry q (L-4) = 1-a)) := by
  have hi : 3 < L := by omega
  have hbound := carry_bounded q L ha.2.2.1
  have hh : carry q (L-4) ≤ 1 := hbound (L-4) (by omega)
  have hhigh : 1-b = (q 3+carry q (L-4))/10 := by
    simpa only [Nat.sub_sub, hr3] using
      (folded_carry_transition q L 3 hi ha.2.2.2.1).2
  have hemit : 5+9*c =
      (q 3+(1-a))%10 + (q 3+carry q (L-4))%10 := by
    simpa only [Nat.sub_sub, hl3, he3] using
      folded_emission_no_overflow q L 3 hi ha.2.2.2.1 hng
  obtain ⟨hnext, hcases⟩ := nongrowth_fourth_five_affine
    (q 3) a b c (carry q (L-4))
    (ha.2.2.1 3 hi) haBit hbBit hcBit hh hhigh hemit
  have hlow : carry q 4 = (q 3+(1-a))/10 := by
    simpa only [hl3] using
      (folded_carry_transition q L 3 hi ha.2.2.2.1).1
  exact ⟨hlow.trans hnext, hcases⟩

#print axioms nongrowth_fourth_five_affine_actual_cuts

end P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourthPhysical
