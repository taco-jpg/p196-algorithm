import Lean
import P196.Direct196Overflow.BThirteenNineNineReturn
import P196.Direct196Overflow.BSixFourteenFourteenReturn
import P196.Actual196FourteenSourceNineReturnSlice05

/-!
SOURCE_ONLY arbitrary-fourth bound for the352 branch retained by6105.
The original conditional CP162352 history requires fourth2..4 and is not used.
Existing scalar inverse, physical growing emission and public interior/equal
balance APIs are consumed directly; no accepted supplier proof is copied.
-/
namespace Direct196Overflow.BThreeFiveTwoFourthBound
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail lowDigit)
open Actual196FourteenSourceNineReturnSlice
  (prefix_three prefix_four image_four growing_four_frame
   growing_actual_interior_balance growing_actual_equal_balance
   actual_width_five_three actual_one_large_impossible)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Lean in
macro "accepted352InverseAt" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BThirteenNineNineReturn
    `Direct196Overflow.BThirteenNineNineReturn.nongrowing_inverse_at))
open Lean in
macro "accepted352GrowingEmission" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BSixFourteenFourteenReturn
    `Direct196Overflow.BSixFourteenFourteenReturn.growing_emission))

/-- Every actual canonical352 row has fourth at most10. The fourth is
arbitrary at entry, and no condition on its incoming mode is assumed. -/
theorem actual_three_five_two_fourth_le_ten
    (t n B : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[3,5,2,B]) : B≤10 := by
  have clock := actual_width_five_three t n d room can
  obtain ⟨r,R,canR,next,mapR⟩ :=
    ZeroGapASecondActual.previous_columns t n d (by omega) can
  let q := columnSum r R
  have adR : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  have growthBound : nextWidth q R≤R+1 := by
    unfold nextWidth
    split <;> omega
  have roomR : 4≤R := by omega
  have image := (image_four q R n d (by omega) mapR).trans head
  have y0 : nextColumns q R 0=3 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) image
  have y1 : nextColumns q R 1=5 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) image
  have y2 : nextColumns q R 2=2 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) image
  have y3 : nextColumns q R 3=B :=
    congrArg (fun xs : List Nat => xs.getD 3 0) image
  have one : carry q R=1 := by
    by_cases zero : carry q R=0
    · have width : R=n := by simpa [nextWidth,zero] using next
      obtain ⟨q0,far1,low1⟩ := accepted352InverseAt q R 0 3 0 0
        adR (by omega) zero rfl (by simpa using zero) y0
        (by decide) (by decide) (by decide) (by decide)
      change q 0=1 at q0
      change carry q (R-1)=1 at far1
      change carry q 1=0 at low1
      obtain ⟨q1,_far2,_low2⟩ := accepted352InverseAt q R 1 5 0 1
        adR (by omega) zero low1 far1 y1
        (by decide) (by decide) (by decide) (by decide)
      change q 1=12 at q1
      have priorClock := actual_width_five_three (t-1) R r (by omega) canR
      exact False.elim (actual_one_large_impossible (t-1) R r (by omega)
        (by omega) canR q0 (by change 11≤q 1; omega))
    · have bit := carry_bounded q R adR.2.2.1 R (Nat.le_refl R)
      omega
  obtain ⟨q0,_tail⟩ := growing_four_frame 3 5 2 B
    (by decide) (by decide) q R adR roomR one image
  have low1 : carry q 1=1 := by
    change (q 0+0)/10=1
    rw [q0]
  let a := carry q (R-1)
  let b := carry q (R-2)
  let z := carry q (R-3)
  have abit : a<2 := by
    have bit := carry_bounded q R adR.2.2.1 (R-1) (Nat.sub_le R 1)
    change carry q (R-1)<2
    omega
  have bbit : b<2 := by
    have bit := carry_bounded q R adR.2.2.1 (R-2) (Nat.sub_le R 2)
    change carry q (R-2)<2
    omega
  have zbit : z<2 := by
    have bit := carry_bounded q R adR.2.2.1 (R-3) (Nat.sub_le R 3)
    change carry q (R-3)<2
    omega
  have upper1 : carry q (R-1+1)=1 := by
    rw [show R-1+1=R by omega]
    exact one
  obtain ⟨q1,low2⟩ := growing_actual_interior_balance q R 1 3 2 1
    adR (by decide) (by omega) one (by decide) (by decide) (by decide)
    (by simpa using q0) low1 upper1 (by simpa using y1)
  have upper2 : carry q (R-2+1)=a := by
    rw [show R-2+1=R-1 by omega]
  obtain ⟨q2,low3,_order⟩ := growing_actual_equal_balance q R 2 2 a
    adR (by decide) (by omega) one abit
    (by simpa using q1) low2 upper2 y2
  change q 2=9*b at q2
  change carry q 3=b at low3
  have reverse := (folded_carry_transition q R 2 (by omega) adR.2.2.2.1).2
  rw [show R-1-2=R-3 by omega,q2] at reverse
  change b=SevenColumn.carry (9*b) z at reverse
  have order : b≤z := by
    rcases (show b=0 ∨ b=1 by omega) with b0 | b1
    · omega
    · rw [b1] at reverse
      simp only [SevenColumn.carry,Nat.mul_one] at reverse
      omega
  have delayBound : (9*b+z)%10≤1 := by
    rcases (show b=0 ∨ b=1 by omega) with b0 | b1
    · simp only [b0,Nat.mul_zero,Nat.zero_add]
      omega
    · have z1 : z=1 := by omega
      simpa only [b1,z1,Nat.mul_one] using (show (9+1)%10≤1 by decide)
  have emission := accepted352GrowingEmission q R 3 adR (by omega) (by omega) one
  change nextColumns q R 3=(q 3+carry q 3)%10+(q 2+carry q (R-3))%10 at emission
  rw [y3,low3,q2] at emission
  have residueBound := Nat.mod_lt (q 3+b) (by decide : 0<10)
  change B=(q 3+b)%10+(9*b+z)%10 at emission
  omega

end Direct196Overflow.BThreeFiveTwoFourthBound

#print axioms Direct196Overflow.BThreeFiveTwoFourthBound.actual_three_five_two_fourth_le_ten
