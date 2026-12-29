import P196.Actual196TwoFourteenOuterOneZeroTenThreeSixteenHistory

/-!
Exact extraction of the two incoming-mode exclusions from the pending
FiveFamilyHistory source. These scalar statements preserve the original
same-constructor reverse ports. No actual-orbit exclusion is claimed here.
The complete same-history continuation remains in the successor module.
This source is pending its own strict/replay/imported gate and peer review.
-/
namespace Actual196TwoFourteenOuterOneZero

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceEighteenZeroReturn
  (short_forward_nongrowing actual_nongrowing_four_relation)
open Actual196FourteenSourceNineReturnSlice
  (nongrowing_uncons overflow_uncons image_four growing_four_frame
    actual_width_four_positive)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000



/-- The p=0 branch has a second output below four; the p=1 branch's
fourth output contradicts the same delayed source coefficient. -/
theorem five_family_growing_impossible
    (p e : Nat) (hp : p < 2) (hpe : p = 1 → e = 0)
    (s : List Nat)
    (h : OverflowTail [1+5*p,18-10*p,4+5*e] s 14 1 1) : False := by
  have hp01 : p = 0 ∨ p = 1 := by omega
  rcases hp01 with rfl | rfl
  · obtain ⟨a,z,_s1,_hs1,_ha,hz,hy,he,_tail⟩ := overflow_uncons h
    have hb := growing_output_bounds 5 1 1 a z (by decide) hz hy he
    omega
  · have hezero : e = 0 := hpe rfl
    subst e
    obtain ⟨a,z,_s1,_hs1,ha,hz,hy1,he1,tail1⟩ := overflow_uncons h
    obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,he2,tail2⟩ := overflow_uncons tail1
    obtain ⟨hfirst,hlow1⟩ := growing_source_balance 5 1 1 a z w
      (by decide) (by decide) (by decide) ha hz hw hy1 he1 hy2
    rw [hlow1,hfirst] at he2
    rw [hfirst] at hy2
    rw [hlow1] at tail2
    obtain ⟨c,r,_s3,_hs3,_hc,hr,hy3,he3,_tail3⟩ := overflow_uncons tail2
    obtain ⟨hsecond,hlow2⟩ := growing_source_balance 1 7 z b w r
      (by decide) (by decide) hz hb hw hr hy2 he2 hy3
    rw [hlow2,hsecond] at he3
    rw [hsecond] at hy3
    have hbound := growing_output_bounds 7 w 4 c r hw hr hy3 he3
    omega

/-- A small scalar boundary isolates the only emitted-eighteen case.
It carries no actual-orbit or whole-word conclusion. -/
private theorem eight_eighteen_reverse_boundary
    (z b w r : Nat) (hz : z < 2) (hb : b < 19)
    (hw : w < 2) (hr : r < 2)
    (_hy : SevenColumn.carry (8+9*z) w = z)
    (he : 18 = lowDigit b z + lowDigit (8+9*z) w)
    (hnext : SevenColumn.carry b r = w) :
    z = 0 ∧ b = 9 ∧ w = 1 ∧ r = 1 ∧ SevenColumn.carry b z = 0 := by
  have hz01 : z = 0 ∨ z = 1 := by omega
  have hw01 : w = 0 ∨ w = 1 := by omega
  rcases hz01 with hz0 | hz1
  · have he0 : 18 = lowDigit b 0 + lowDigit 8 w := by
      simpa only [hz0] using he
    have hlow8 : lowDigit 8 w = 8+w := by
      unfold SevenColumn.lowDigit
      exact Nat.mod_eq_of_lt (by omega)
    rw [hlow8] at he0
    have hmod := Nat.mod_lt b (by decide : 0 < 10)
    simp only [SevenColumn.lowDigit,Nat.add_zero] at he0
    have hw1 : w = 1 := by omega
    rw [hw1] at he0 hnext
    have hb9 : b = 9 := by omega
    rw [hb9] at hnext
    have hr1 : r = 1 := by
      simp only [SevenColumn.carry] at hnext
      omega
    exact ⟨hz0,hb9,hw1,hr1,by rw [hb9,hz0]; decide⟩
  · have he1 : 18 = lowDigit b 1 + lowDigit 17 w := by
      simpa only [hz1] using he
    have hlow17 : lowDigit 17 w = 7+w := by
      rcases hw01 with hw0 | hw1
      · rw [hw0]; decide
      · rw [hw1]; decide
    rw [hlow17] at he1
    have hmod := Nat.mod_lt (b+1) (by decide : 0 < 10)
    simp only [SevenColumn.lowDigit] at he1
    omega

/-- In the p=0 branch, emitted eighteen forces the source-nine reverse port,
so the following output is at most nine. The p=1 second output exceeds eleven. -/
theorem two_family_growing_impossible
    (p e : Nat) (hp : p < 2) (s : List Nat)
    (h : OverflowTail [10+3*p,18-15*p,11+3*e+p] s 11 1 1) : False := by
  have hp01 : p = 0 ∨ p = 1 := by omega
  rcases hp01 with rfl | rfl
  · obtain ⟨a,z,_s1,_hs1,ha,hz,hy1,he1,tail1⟩ := overflow_uncons h
    obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,he2,tail2⟩ := overflow_uncons tail1
    obtain ⟨hfirst,hlow1⟩ := growing_source_balance 2 8 1 a z w
      (by decide) (by decide) (by decide) ha hz hw hy1 he1 hy2
    rw [hlow1,hfirst] at he2
    rw [hfirst] at hy2
    rw [hlow1] at tail2
    obtain ⟨c,r,_s3,_hs3,_hc,hr,hy3,he3,_tail3⟩ := overflow_uncons tail2
    obtain ⟨_hz0,hb9,_hw1,hr1,hlow2⟩ :=
      eight_eighteen_reverse_boundary z b w r hz hb hw hr hy2 he2 hy3
    rw [hlow2,hb9,hr1] at he3
    change 11+3*e = c%10 at he3
    have hmod := Nat.mod_lt c (by decide : 0 < 10)
    omega
  · obtain ⟨a,z,_s1,_hs1,_ha,hz,hy,he,_tail⟩ := overflow_uncons h
    have hb := growing_output_bounds 2 1 13 a z (by decide) hz hy he
    omega


#print axioms five_family_growing_impossible
#print axioms two_family_growing_impossible

end Actual196TwoFourteenOuterOneZero
