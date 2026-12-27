import P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions
import P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoCombinedExclusion

/-!
SOURCE ONLY, UNCOMPILED.
The SAME right-anchored phase-eight eighteen interval supplies the exact
phase-seven nine entry consumed by the standalone crop-seam bounds.
The already preserved combined exclusion and actual oddness leave four
first-cap coefficients at margin two. No interval occurrence, freely
selected residue, or new abstract graph calculation is used.
-/
namespace NeutralNineCap.EightBulkRightAnchoredMarginTwoFourHeads

open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkNineIntervalExactProfile
open NeutralNineCap.EightBulkRightAnchoredEighteenProfile
open NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions
open NeutralNineCap.EightBulkRightAnchoredMarginTwoCombinedExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

theorem returning_margin_two_first_cap_odd
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18) :
    cell (fullRow k R 8) 8%2=1 := by
  have profile := returning_right_anchored_eighteen_interval_profile
    k R hk h 2 n hn hanchor hrun
  have nine : cell (fullRow k R 7) 11=9 := by
    simpa only [Nat.add_zero] using profile.1 0 (by omega)
  have exact_profile := returning_phase_eight_eighteen_interval_nine_exact_profile
    k R hk h 2 n hn (by omega) hrun nine
  have low : lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 11=0 :=
    exact_profile.1.2.1
  have first : cell (fullRow k R 8) 10=18 := by
    simpa only [Nat.add_zero] using hrun 0 (by omega)
  exact returning_phase_eight_first_cap_odd_of_nine_entry
    k R hk h (by omega) nine low first

theorem returning_margin_two_first_cap_four_cases
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18) :
    cell (fullRow k R 8) 8=3 ∨ cell (fullRow k R 8) 8=5 ∨
      cell (fullRow k R 8) 8=11 ∨ cell (fullRow k R 8) 8=13 := by
  have remaining := returning_margin_two_first_cap_remaining_range
    k R hk h n hn hanchor hrun
  have odd := returning_margin_two_first_cap_odd k R hk h n hn hanchor hrun
  have lower := returning_phase_eight_first_cap_lower_bound k R hk h (by omega)
  omega

theorem returning_right_anchored_eighteen_four_head_cases
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hn : 3≤n) (hanchor : r+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18) :
    3≤r ∨
      (r=2 ∧
        (cell (fullRow k R 8) 8=3 ∨ cell (fullRow k R 8) 8=5 ∨
         cell (fullRow k R 8) 8=11 ∨ cell (fullRow k R 8) 8=13)) := by
  have remaining := returning_right_anchored_eighteen_remaining_cases
    k R hk h r n hn hanchor hrun
  rcases remaining with large | ⟨two,_head⟩
  · exact Or.inl large
  · subst r
    exact Or.inr ⟨rfl,
      returning_margin_two_first_cap_four_cases k R hk h n hn hanchor hrun⟩

#print axioms returning_margin_two_first_cap_odd
#print axioms returning_margin_two_first_cap_four_cases
#print axioms returning_right_anchored_eighteen_four_head_cases
end NeutralNineCap.EightBulkRightAnchoredMarginTwoFourHeads
