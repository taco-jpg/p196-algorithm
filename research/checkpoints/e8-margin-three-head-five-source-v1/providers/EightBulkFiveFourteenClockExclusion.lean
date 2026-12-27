import P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
import P196.NeutralNineCap.EightBulkFifteenPrefixExclusion

/-!
SOURCE ONLY, UNCOMPILED.
The SAME actual five/fourteen/eighteen/eighteen prefix reaches a
phase-fifteen seven/nine pair. The accepted Crop reverse port and its
SAME successor scan force the cropped phase-sixteen first cell to nine.
The existing actual phase-sixteen/seventeen late-clock API then gives
incompatible bounds. No interval occurrence, Carry hypothesis, exterior
inlet choice, graph census, or phase-twenty-two argument is required.
-/
namespace NeutralNineCap.EightBulkFiveFourteenClockExclusion

open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkLeftBoundaryCropClock

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingFiveFourteenTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.PrefixTrace))

macro "existingFiveFourteenActualTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.actual_prefix_trace))

macro "existingFiveFourteenLateTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFifteenPrefixExclusion
    `NeutralNineCap.EightBulkFifteenPrefixExclusion.actual_late_trace))

macro "existingFiveFourteenCrop15" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFifteenPrefixExclusion
    `NeutralNineCap.EightBulkFifteenPrefixExclusion.first_after_crop15))

macro "existingFiveFourteenNineSmall" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFifteenPrefixExclusion
    `NeutralNineCap.EightBulkFifteenPrefixExclusion.even_nine_first_small))

macro "existingFiveFourteenOddLower" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFifteenPrefixExclusion
    `NeutralNineCap.EightBulkFifteenPrefixExclusion.late_odd_first_lower))

private theorem step_five_fourteen_8
    (A L H : Nat → Nat → Nat) (tr : existingFiveFourteenTrace A L H)
    (_a0 : A 8 8=5)
    (_a1 : A 8 9=14)
    (_a2 : A 8 10=18)
    (_a3 : A 8 11=18) :
    A 9 8=5 ∧ A 9 9=10 ∧ A 9 10=14 ∧ A 9 11=18 := by
  have _l8 : L 8 8=0 := tr.left_low 8 (by decide) (by decide)
  have _l9_0 : L 8 9=0 := by
    have eqn := tr.low 8 8 (by decide) (by decide)
    omega
  have _l10_0 : L 8 10=1 := by
    have eqn := tr.low 8 9 (by decide) (by decide)
    omega
  have _l11_0 : L 8 11=1 := by
    have eqn := tr.low 8 10 (by decide) (by decide)
    omega
  have _tail_bit : H 8 12≤1 := tr.high_bits 8 12
  have _h11_0 : H 8 11=1 := by
    have eqn := tr.high 8 11 (by decide) (by decide)
    omega
  have _h10_0 : H 8 10=1 := by
    have eqn := tr.high 8 10 (by decide) (by decide)
    omega
  have _h9_0 : H 8 9=1 := by
    have eqn := tr.high 8 9 (by decide) (by decide)
    omega
  have _h8_0 : H 8 8=0 := by
    have eqn := tr.high 8 8 (by decide) (by decide)
    omega
  have _bulk : A 8 7=0 := tr.even_bulk 8 (by omega)
  have eq8 := tr.step 8 (by decide) (by decide) 8 (by decide) (by decide)
  change A 9 8=(A 8 8+L 8 8)%10+(A 8 7+H 8 8)%10 at eq8
  have eq9 := tr.step 8 (by decide) (by decide) 9 (by decide) (by decide)
  change A 9 9=(A 8 9+L 8 9)%10+(A 8 8+H 8 9)%10 at eq9
  have eq10 := tr.step 8 (by decide) (by decide) 10 (by decide) (by decide)
  change A 9 10=(A 8 10+L 8 10)%10+(A 8 9+H 8 10)%10 at eq10
  have eq11 := tr.step 8 (by decide) (by decide) 11 (by decide) (by decide)
  change A 9 11=(A 8 11+L 8 11)%10+(A 8 10+H 8 11)%10 at eq11
  omega

private theorem step_five_fourteen_9
    (A L H : Nat → Nat → Nat) (tr : existingFiveFourteenTrace A L H)
    (_a0 : A 9 8=5)
    (_a1 : A 9 9=10)
    (_a2 : A 9 10=14)
    (_a3 : A 9 11=18) :
    A 10 8=12 ∧ A 10 9=1 ∧ A 10 10=10 ∧ 17≤A 10 11 ∧ A 10 11≤18 := by
  have _l8 : L 9 8=1 := tr.left_low 9 (by decide) (by decide)
  have _l9_0 : L 9 9=0 := by
    have eqn := tr.low 9 8 (by decide) (by decide)
    omega
  have _l10_0 : L 9 10=1 := by
    have eqn := tr.low 9 9 (by decide) (by decide)
    omega
  have _l11_0 : L 9 11=1 := by
    have eqn := tr.low 9 10 (by decide) (by decide)
    omega
  have _tail_bit : H 9 12≤1 := tr.high_bits 9 12
  have _h11_0 : H 9 11=1 := by
    have eqn := tr.high 9 11 (by decide) (by decide)
    omega
  have _h10_0 : H 9 10=1 := by
    have eqn := tr.high 9 10 (by decide) (by decide)
    omega
  have _h9_0 : H 9 9=1 := by
    have eqn := tr.high 9 9 (by decide) (by decide)
    omega
  have _h8_0 : H 9 8=0 := by
    have eqn := tr.high 9 8 (by decide) (by decide)
    omega
  have eq8 := tr.step 9 (by decide) (by decide) 8 (by decide) (by decide)
  change A 10 8=(A 9 8+L 9 8)%10+(A 9 8+H 9 9)%10 at eq8
  have eq9 := tr.step 9 (by decide) (by decide) 9 (by decide) (by decide)
  change A 10 9=(A 9 9+L 9 9)%10+(A 9 9+H 9 10)%10 at eq9
  have eq10 := tr.step 9 (by decide) (by decide) 10 (by decide) (by decide)
  change A 10 10=(A 9 10+L 9 10)%10+(A 9 10+H 9 11)%10 at eq10
  have eq11 := tr.step 9 (by decide) (by decide) 11 (by decide) (by decide)
  change A 10 11=(A 9 11+L 9 11)%10+(A 9 11+H 9 12)%10 at eq11
  omega

private theorem step_five_fourteen_10
    (A L H : Nat → Nat → Nat) (tr : existingFiveFourteenTrace A L H)
    (_a0 : A 10 8=12)
    (_a1 : A 10 9=1)
    (_a2 : A 10 10=10)
    (_a3 : 17≤A 10 11)
    (_a4 : A 10 11≤18) :
    A 11 8=3 ∧ A 11 9=4 ∧ A 11 10=2 ∧ 9≤A 11 11 ∧ A 11 11≤10 := by
  have _l8 : L 10 8=0 := tr.left_low 10 (by decide) (by decide)
  have _l9_0 : L 10 9=1 := by
    have eqn := tr.low 10 8 (by decide) (by decide)
    omega
  have _l10_0 : L 10 10=0 := by
    have eqn := tr.low 10 9 (by decide) (by decide)
    omega
  have _l11_0 : L 10 11=1 := by
    have eqn := tr.low 10 10 (by decide) (by decide)
    omega
  have _tail_bit : H 10 12≤1 := tr.high_bits 10 12
  have _h11_0 : H 10 11=1 := by
    have eqn := tr.high 10 11 (by decide) (by decide)
    omega
  have _h10_0 : H 10 10=1 := by
    have eqn := tr.high 10 10 (by decide) (by decide)
    omega
  have _h9_0 : H 10 9=0 := by
    have eqn := tr.high 10 9 (by decide) (by decide)
    omega
  have _h8_0 : H 10 8=1 := by
    have eqn := tr.high 10 8 (by decide) (by decide)
    omega
  have _bulk : A 10 7=0 := tr.even_bulk 10 (by omega)
  have eq8 := tr.step 10 (by decide) (by decide) 8 (by decide) (by decide)
  change A 11 8=(A 10 8+L 10 8)%10+(A 10 7+H 10 8)%10 at eq8
  have eq9 := tr.step 10 (by decide) (by decide) 9 (by decide) (by decide)
  change A 11 9=(A 10 9+L 10 9)%10+(A 10 8+H 10 9)%10 at eq9
  have eq10 := tr.step 10 (by decide) (by decide) 10 (by decide) (by decide)
  change A 11 10=(A 10 10+L 10 10)%10+(A 10 9+H 10 10)%10 at eq10
  have eq11 := tr.step 10 (by decide) (by decide) 11 (by decide) (by decide)
  change A 11 11=(A 10 11+L 10 11)%10+(A 10 10+H 10 11)%10 at eq11
  omega

private theorem step_five_fourteen_11
    (A L H : Nat → Nat → Nat) (tr : existingFiveFourteenTrace A L H)
    (_a0 : A 11 8=3)
    (_a1 : A 11 9=4)
    (_a2 : A 11 10=2)
    (_a3 : 9≤A 11 11)
    (_a4 : A 11 11≤10) :
    A 12 8=7 ∧ A 12 9=8 ∧ 4≤A 12 10 ∧ A 12 10≤5 := by
  have _l8 : L 11 8=1 := tr.left_low 11 (by decide) (by decide)
  have _l9_0 : L 11 9=0 := by
    have eqn := tr.low 11 8 (by decide) (by decide)
    omega
  have _l10_0 : L 11 10=0 := by
    have eqn := tr.low 11 9 (by decide) (by decide)
    omega
  have _tail_bit : H 11 12≤1 := tr.high_bits 11 12
  have _h11_0 : 0≤H 11 11 := by
    have eqn := tr.high 11 11 (by decide) (by decide)
    omega
  have _h11_1 : H 11 11≤1 := by
    have eqn := tr.high 11 11 (by decide) (by decide)
    omega
  have _h10_0 : H 11 10=0 := by
    have eqn := tr.high 11 10 (by decide) (by decide)
    omega
  have _h9_0 : H 11 9=0 := by
    have eqn := tr.high 11 9 (by decide) (by decide)
    omega
  have _h8_0 : H 11 8=0 := by
    have eqn := tr.high 11 8 (by decide) (by decide)
    omega
  have eq8 := tr.step 11 (by decide) (by decide) 8 (by decide) (by decide)
  change A 12 8=(A 11 8+L 11 8)%10+(A 11 8+H 11 9)%10 at eq8
  have eq9 := tr.step 11 (by decide) (by decide) 9 (by decide) (by decide)
  change A 12 9=(A 11 9+L 11 9)%10+(A 11 9+H 11 10)%10 at eq9
  have eq10 := tr.step 11 (by decide) (by decide) 10 (by decide) (by decide)
  change A 12 10=(A 11 10+L 11 10)%10+(A 11 10+H 11 11)%10 at eq10
  omega

private theorem step_five_fourteen_12
    (A L H : Nat → Nat → Nat) (tr : existingFiveFourteenTrace A L H)
    (_a0 : A 12 8=7)
    (_a1 : A 12 9=8)
    (_a2 : 4≤A 12 10)
    (_a3 : A 12 10≤5) :
    A 13 8=7 ∧ A 13 9=15 ∧ 12≤A 13 10 ∧ A 13 10≤13 := by
  have _l8 : L 12 8=0 := tr.left_low 12 (by decide) (by decide)
  have _l9_0 : L 12 9=0 := by
    have eqn := tr.low 12 8 (by decide) (by decide)
    omega
  have _l10_0 : L 12 10=0 := by
    have eqn := tr.low 12 9 (by decide) (by decide)
    omega
  have _tail_bit : H 12 11≤1 := tr.high_bits 12 11
  have _h10_0 : H 12 10=0 := by
    have eqn := tr.high 12 10 (by decide) (by decide)
    omega
  have _h9_0 : H 12 9=0 := by
    have eqn := tr.high 12 9 (by decide) (by decide)
    omega
  have _h8_0 : H 12 8=0 := by
    have eqn := tr.high 12 8 (by decide) (by decide)
    omega
  have _bulk : A 12 7=0 := tr.even_bulk 12 (by omega)
  have eq8 := tr.step 12 (by decide) (by decide) 8 (by decide) (by decide)
  change A 13 8=(A 12 8+L 12 8)%10+(A 12 7+H 12 8)%10 at eq8
  have eq9 := tr.step 12 (by decide) (by decide) 9 (by decide) (by decide)
  change A 13 9=(A 12 9+L 12 9)%10+(A 12 8+H 12 9)%10 at eq9
  have eq10 := tr.step 12 (by decide) (by decide) 10 (by decide) (by decide)
  change A 13 10=(A 12 10+L 12 10)%10+(A 12 9+H 12 10)%10 at eq10
  omega

private theorem step_five_fourteen_13
    (A L H : Nat → Nat → Nat) (tr : existingFiveFourteenTrace A L H)
    (_a0 : A 13 8=7)
    (_a1 : A 13 9=15)
    (_a2 : 12≤A 13 10)
    (_a3 : A 13 10≤13) :
    A 14 8=16 ∧ A 14 9=11 ∧ 5≤A 14 10 ∧ A 14 10≤8 := by
  have _l8 : L 13 8=1 := tr.left_low 13 (by decide) (by decide)
  have _l9_0 : L 13 9=0 := by
    have eqn := tr.low 13 8 (by decide) (by decide)
    omega
  have _l10_0 : L 13 10=1 := by
    have eqn := tr.low 13 9 (by decide) (by decide)
    omega
  have _tail_bit : H 13 11≤1 := tr.high_bits 13 11
  have _h10_0 : H 13 10=1 := by
    have eqn := tr.high 13 10 (by decide) (by decide)
    omega
  have _h9_0 : H 13 9=1 := by
    have eqn := tr.high 13 9 (by decide) (by decide)
    omega
  have _h8_0 : H 13 8=0 := by
    have eqn := tr.high 13 8 (by decide) (by decide)
    omega
  have eq8 := tr.step 13 (by decide) (by decide) 8 (by decide) (by decide)
  change A 14 8=(A 13 8+L 13 8)%10+(A 13 8+H 13 9)%10 at eq8
  have eq9 := tr.step 13 (by decide) (by decide) 9 (by decide) (by decide)
  change A 14 9=(A 13 9+L 13 9)%10+(A 13 9+H 13 10)%10 at eq9
  have eq10 := tr.step 13 (by decide) (by decide) 10 (by decide) (by decide)
  change A 14 10=(A 13 10+L 13 10)%10+(A 13 10+H 13 11)%10 at eq10
  omega

private theorem step_five_fourteen_14
    (A L H : Nat → Nat → Nat) (tr : existingFiveFourteenTrace A L H)
    (_a0 : A 14 8=16)
    (_a1 : A 14 9=11)
    (_a2 : 5≤A 14 10)
    (_a3 : A 14 10≤8) :
    A 15 8=7 ∧ A 15 9=9 := by
  have _l8 : L 14 8=0 := tr.left_low 14 (by decide) (by decide)
  have _l9_0 : L 14 9=1 := by
    have eqn := tr.low 14 8 (by decide) (by decide)
    omega
  have _tail_bit : H 14 11≤1 := tr.high_bits 14 11
  have _h10_0 : H 14 10=0 := by
    have eqn := tr.high 14 10 (by decide) (by decide)
    omega
  have _h9_0 : H 14 9=1 := by
    have eqn := tr.high 14 9 (by decide) (by decide)
    omega
  have _h8_0 : H 14 8=1 := by
    have eqn := tr.high 14 8 (by decide) (by decide)
    omega
  have _bulk : A 14 7=0 := tr.even_bulk 14 (by omega)
  have eq8 := tr.step 14 (by decide) (by decide) 8 (by decide) (by decide)
  change A 15 8=(A 14 8+L 14 8)%10+(A 14 7+H 14 8)%10 at eq8
  have eq9 := tr.step 14 (by decide) (by decide) 9 (by decide) (by decide)
  change A 15 9=(A 14 9+L 14 9)%10+(A 14 8+H 14 9)%10 at eq9
  omega

private theorem five_fourteen_to_fifteen
    (A L H : Nat → Nat → Nat) (tr : existingFiveFourteenTrace A L H)
    (a : A 8 8=5) (b : A 8 9=14)
    (c : A 8 10=18) (d : A 8 11=18) :
    A 15 8=7 ∧ A 15 9=9 := by
  have row9 := step_five_fourteen_8 A L H tr a b c d
  rcases row9 with ⟨r9_0,r9_1,r9_2,r9_3⟩
  have row10 := step_five_fourteen_9 A L H tr r9_0 r9_1 r9_2 r9_3
  rcases row10 with ⟨r10_0,r10_1,r10_2,r10_3,r10_4⟩
  have row11 := step_five_fourteen_10 A L H tr r10_0 r10_1 r10_2 r10_3 r10_4
  rcases row11 with ⟨r11_0,r11_1,r11_2,r11_3,r11_4⟩
  have row12 := step_five_fourteen_11 A L H tr r11_0 r11_1 r11_2 r11_3 r11_4
  rcases row12 with ⟨r12_0,r12_1,r12_2,r12_3⟩
  have row13 := step_five_fourteen_12 A L H tr r12_0 r12_1 r12_2 r12_3
  rcases row13 with ⟨r13_0,r13_1,r13_2,r13_3⟩
  have row14 := step_five_fourteen_13 A L H tr r13_0 r13_1 r13_2 r13_3
  rcases row14 with ⟨r14_0,r14_1,r14_2,r14_3⟩
  have row15 := step_five_fourteen_14 A L H tr r14_0 r14_1 r14_2 r14_3
  rcases row15 with ⟨r15_0,r15_1⟩
  exact ⟨r15_0,r15_1⟩

theorem returning_phase_eight_five_fourteen_eighteen_pair_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (ha : cell (fullRow k R 8) 8=5)
    (hb : cell (fullRow k R 8) 9=14)
    (hc : cell (fullRow k R 8) 10=18)
    (hd : cell (fullRow k R 8) 11=18) : False := by
  have trace := existingFiveFourteenActualTrace k R hk h hw
  have late := existingFiveFourteenLateTrace k R hk h (by omega)
  have pair := five_fourteen_to_fifteen _ _ _ trace ha hb hc hd
  have crop := returning_first_cap_before_crop_profile k R hk h (by omega)
  have port := crop.2.1
  have scan := late.high 15 9 (by decide) (by decide)
  have bit := late.high_bits 15 10
  have next : highAt (fullRow k R 15) (rightFrameAt 15).highIn 10=1 := by
    omega
  have cropped := existingFiveFourteenCrop15 _ _ _ late pair.1
  have first16 : cell (fullRow k R 16) 8=9 := by
    rw [pair.2,next] at cropped
    exact cropped
  have small := existingFiveFourteenNineSmall _ _ _ late 16 (by omega) first16
  have lower := existingFiveFourteenOddLower _ _ _ late 17 (by omega)
  omega

#print axioms returning_phase_eight_five_fourteen_eighteen_pair_impossible
end NeutralNineCap.EightBulkFiveFourteenClockExclusion
