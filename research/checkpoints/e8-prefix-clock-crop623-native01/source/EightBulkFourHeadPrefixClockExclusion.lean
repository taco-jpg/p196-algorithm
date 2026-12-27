import P196.NeutralNineCap.EightBulkLocalColumns
import P196.NeutralNineCap.EightBulkLeftBoundaryCropClock

/-!
SOURCE ONLY, UNCOMPILED.
Seven explicit phase-eight prefix classes conflict with the same actual
phase-nine, phase-eleven, or phase-fifteen reverse-carry port forced by
the accepted crop profile. Every recurrence uses the same full rows and
scans. Width at least four permits current-cell indices through eleven
and their successor scans through twelve. No interval occurrence or
realization is supplied, and no finite graph search is used.
-/
namespace NeutralNineCap.EightBulkFourHeadPrefixClockExclusion

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkLeftBoundaryCropClock

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingFourHeadClockPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))

macro "existingFourHeadClockWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))

macro "existingFourHeadClockFrameHigh" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.frame_high_bound))

macro "existingFourHeadClockHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))

macro "existingFourHeadClockLowSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_succ))

macro "existingFourHeadClockHighSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_succ))

private structure PrefixTrace (A L H : Nat → Nat → Nat) : Prop where
  high_bits : ∀ u j, H u j≤1
  low : ∀ u j, 8≤j → j≤11 → L u (j+1)=(A u j+L u j)/10
  high : ∀ u j, 8≤j → j≤11 → H u j=(A u j+H u (j+1))/10
  step : ∀ u, 8≤u → u≤14 → ∀ j, 8≤j → j≤11 →
    A (u+1) j=if u%2=0 then
      (A u j+L u j)%10+(A u (j-1)+H u j)%10
    else (A u j+L u j)%10+(A u j+H u (j+1))%10
  left_low : ∀ u, 8≤u → u≤14 → L u 8=u%2
  even_bulk : ∀ u, (u=8 ∨ u=10 ∨ u=12 ∨ u=14) → A u 7=0

private theorem actual_prefix_trace
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) :
    PrefixTrace
      (fun u j => cell (fullRow k R u) j)
      (fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j)
      (fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j) := by
  have length (u : Nat) : (fullRow k R u).length=8+(R 0).length := by
    have bulk := (existingFourHeadClockPorts u).1
    have cap := existingFourHeadClockWidth k R hk h u
    simp only [fullRow,List.length_append,bulk,cap]
  refine { high_bits := ?_, low := ?_, high := ?_, step := ?_, left_low := ?_, even_bulk := ?_ }
  · intro u j
    exact existingFourHeadClockHighBound (fullRow k R u)
      (existingLocalColumnEdge k R hk h u).1
      (rightFrameAt u).highIn j (existingFourHeadClockFrameHigh u)
  · intro u j _hj0 hj1
    exact existingFourHeadClockLowSucc (fullRow k R u)
      (rightFrameAt u).lowIn j (by rw [length]; omega)
  · intro u j _hj0 hj1
    exact existingFourHeadClockHighSucc (fullRow k R u)
      (rightFrameAt u).highIn j (by rw [length]; omega)
  · intro u hu0 hu1 j hj0 hj1
    have crop : (rightFrameAt u).targetLeft.length=0 := by
      have clocks : u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨ u=14 := by omega
      rcases clocks with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have edge := right_cap_interior_step u j
      (fullRow k R u) (fullRow k R (u+1))
      (existingLocalColumnEdge k R hk h u)
      (by omega) (by rw [length]; omega)
      (by rw [crop]; omega)
      (by rw [crop,Nat.sub_zero,length]; omega)
    simpa only [cell,crop,Nat.sub_zero] using edge
  · intro u hu0 hu1
    have clocks : u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨ u=14 := by omega
    rcases clocks with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro u hu
    rcases hu with rfl | rfl | rfl | rfl <;> rfl

private theorem step_3_4_8
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 8 8=3)
    (_a1 : A 8 9=4)
    (_a2 : A 8 10=18)
    (_a3 : A 8 11=18) :
    A 9 8=3 ∧ A 9 9=7 ∧ A 9 10=13 ∧ A 9 11=18 := by
  have _l8 : L 8 8=0 := tr.left_low 8 (by decide) (by decide)
  have _l9_0 : L 8 9=0 := by
    have eqn := tr.low 8 8 (by decide) (by decide)
    change L 8 9=(A 8 8+L 8 8)/10 at eqn
    omega
  have _l10_0 : L 8 10=0 := by
    have eqn := tr.low 8 9 (by decide) (by decide)
    change L 8 10=(A 8 9+L 8 9)/10 at eqn
    omega
  have _l11_0 : L 8 11=1 := by
    have eqn := tr.low 8 10 (by decide) (by decide)
    change L 8 11=(A 8 10+L 8 10)/10 at eqn
    omega
  have _tail_bit : H 8 12≤1 := tr.high_bits 8 12
  have _h11_0 : H 8 11=1 := by
    have eqn := tr.high 8 11 (by decide) (by decide)
    change H 8 11=(A 8 11+H 8 12)/10 at eqn
    omega
  have _h10_0 : H 8 10=1 := by
    have eqn := tr.high 8 10 (by decide) (by decide)
    change H 8 10=(A 8 10+H 8 11)/10 at eqn
    omega
  have _h9_0 : H 8 9=0 := by
    have eqn := tr.high 8 9 (by decide) (by decide)
    change H 8 9=(A 8 9+H 8 10)/10 at eqn
    omega
  have _h8_0 : H 8 8=0 := by
    have eqn := tr.high 8 8 (by decide) (by decide)
    change H 8 8=(A 8 8+H 8 9)/10 at eqn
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

private theorem step_3_4_9
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 9 8=3)
    (_a1 : A 9 9=7)
    (_a2 : A 9 10=13)
    (_a3 : A 9 11=18) :
    A 10 8=7 ∧ A 10 9=15 ∧ A 10 10=7 ∧ 17≤A 10 11 ∧ A 10 11≤18 := by
  have _l8 : L 9 8=1 := tr.left_low 9 (by decide) (by decide)
  have _l9_0 : L 9 9=0 := by
    have eqn := tr.low 9 8 (by decide) (by decide)
    change L 9 9=(A 9 8+L 9 8)/10 at eqn
    omega
  have _l10_0 : L 9 10=0 := by
    have eqn := tr.low 9 9 (by decide) (by decide)
    change L 9 10=(A 9 9+L 9 9)/10 at eqn
    omega
  have _l11_0 : L 9 11=1 := by
    have eqn := tr.low 9 10 (by decide) (by decide)
    change L 9 11=(A 9 10+L 9 10)/10 at eqn
    omega
  have _tail_bit : H 9 12≤1 := tr.high_bits 9 12
  have _h11_0 : H 9 11=1 := by
    have eqn := tr.high 9 11 (by decide) (by decide)
    change H 9 11=(A 9 11+H 9 12)/10 at eqn
    omega
  have _h10_0 : H 9 10=1 := by
    have eqn := tr.high 9 10 (by decide) (by decide)
    change H 9 10=(A 9 10+H 9 11)/10 at eqn
    omega
  have _h9_0 : H 9 9=0 := by
    have eqn := tr.high 9 9 (by decide) (by decide)
    change H 9 9=(A 9 9+H 9 10)/10 at eqn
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

private theorem step_3_4_10
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 10 8=7)
    (_a1 : A 10 9=15)
    (_a2 : A 10 10=7)
    (_a3 : 17≤A 10 11)
    (_a4 : A 10 11≤18) :
    A 11 8=7 ∧ A 11 9=13 ∧ A 11 10=13 ∧ 15≤A 11 11 ∧ A 11 11≤16 := by
  have _l8 : L 10 8=0 := tr.left_low 10 (by decide) (by decide)
  have _l9_0 : L 10 9=0 := by
    have eqn := tr.low 10 8 (by decide) (by decide)
    change L 10 9=(A 10 8+L 10 8)/10 at eqn
    omega
  have _l10_0 : L 10 10=1 := by
    have eqn := tr.low 10 9 (by decide) (by decide)
    change L 10 10=(A 10 9+L 10 9)/10 at eqn
    omega
  have _l11_0 : L 10 11=0 := by
    have eqn := tr.low 10 10 (by decide) (by decide)
    change L 10 11=(A 10 10+L 10 10)/10 at eqn
    omega
  have _tail_bit : H 10 12≤1 := tr.high_bits 10 12
  have _h11_0 : H 10 11=1 := by
    have eqn := tr.high 10 11 (by decide) (by decide)
    change H 10 11=(A 10 11+H 10 12)/10 at eqn
    omega
  have _h10_0 : H 10 10=0 := by
    have eqn := tr.high 10 10 (by decide) (by decide)
    change H 10 10=(A 10 10+H 10 11)/10 at eqn
    omega
  have _h9_0 : H 10 9=1 := by
    have eqn := tr.high 10 9 (by decide) (by decide)
    change H 10 9=(A 10 9+H 10 10)/10 at eqn
    omega
  have _h8_0 : H 10 8=0 := by
    have eqn := tr.high 10 8 (by decide) (by decide)
    change H 10 8=(A 10 8+H 10 9)/10 at eqn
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

private theorem step_3_4_11
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 11 8=7)
    (_a1 : A 11 9=13)
    (_a2 : A 11 10=13)
    (_a3 : 15≤A 11 11)
    (_a4 : A 11 11≤16) :
    A 12 8=16 ∧ A 12 9=7 ∧ A 12 10=8 := by
  have _l8 : L 11 8=1 := tr.left_low 11 (by decide) (by decide)
  have _l9_0 : L 11 9=0 := by
    have eqn := tr.low 11 8 (by decide) (by decide)
    change L 11 9=(A 11 8+L 11 8)/10 at eqn
    omega
  have _l10_0 : L 11 10=1 := by
    have eqn := tr.low 11 9 (by decide) (by decide)
    change L 11 10=(A 11 9+L 11 9)/10 at eqn
    omega
  have _tail_bit : H 11 12≤1 := tr.high_bits 11 12
  have _h11_0 : H 11 11=1 := by
    have eqn := tr.high 11 11 (by decide) (by decide)
    change H 11 11=(A 11 11+H 11 12)/10 at eqn
    omega
  have _h10_0 : H 11 10=1 := by
    have eqn := tr.high 11 10 (by decide) (by decide)
    change H 11 10=(A 11 10+H 11 11)/10 at eqn
    omega
  have _h9_0 : H 11 9=1 := by
    have eqn := tr.high 11 9 (by decide) (by decide)
    change H 11 9=(A 11 9+H 11 10)/10 at eqn
    omega
  have eq8 := tr.step 11 (by decide) (by decide) 8 (by decide) (by decide)
  change A 12 8=(A 11 8+L 11 8)%10+(A 11 8+H 11 9)%10 at eq8
  have eq9 := tr.step 11 (by decide) (by decide) 9 (by decide) (by decide)
  change A 12 9=(A 11 9+L 11 9)%10+(A 11 9+H 11 10)%10 at eq9
  have eq10 := tr.step 11 (by decide) (by decide) 10 (by decide) (by decide)
  change A 12 10=(A 11 10+L 11 10)%10+(A 11 10+H 11 11)%10 at eq10
  omega

private theorem step_3_4_12
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 12 8=16)
    (_a1 : A 12 9=7)
    (_a2 : A 12 10=8) :
    A 13 8=7 ∧ A 13 9=14 ∧ A 13 10=15 := by
  have _l8 : L 12 8=0 := tr.left_low 12 (by decide) (by decide)
  have _l9_0 : L 12 9=1 := by
    have eqn := tr.low 12 8 (by decide) (by decide)
    change L 12 9=(A 12 8+L 12 8)/10 at eqn
    omega
  have _l10_0 : L 12 10=0 := by
    have eqn := tr.low 12 9 (by decide) (by decide)
    change L 12 10=(A 12 9+L 12 9)/10 at eqn
    omega
  have _tail_bit : H 12 11≤1 := tr.high_bits 12 11
  have _h10_0 : H 12 10=0 := by
    have eqn := tr.high 12 10 (by decide) (by decide)
    change H 12 10=(A 12 10+H 12 11)/10 at eqn
    omega
  have _h9_0 : H 12 9=0 := by
    have eqn := tr.high 12 9 (by decide) (by decide)
    change H 12 9=(A 12 9+H 12 10)/10 at eqn
    omega
  have _h8_0 : H 12 8=1 := by
    have eqn := tr.high 12 8 (by decide) (by decide)
    change H 12 8=(A 12 8+H 12 9)/10 at eqn
    omega
  have _bulk : A 12 7=0 := tr.even_bulk 12 (by omega)
  have eq8 := tr.step 12 (by decide) (by decide) 8 (by decide) (by decide)
  change A 13 8=(A 12 8+L 12 8)%10+(A 12 7+H 12 8)%10 at eq8
  have eq9 := tr.step 12 (by decide) (by decide) 9 (by decide) (by decide)
  change A 13 9=(A 12 9+L 12 9)%10+(A 12 8+H 12 9)%10 at eq9
  have eq10 := tr.step 12 (by decide) (by decide) 10 (by decide) (by decide)
  change A 13 10=(A 12 10+L 12 10)%10+(A 12 9+H 12 10)%10 at eq10
  omega

private theorem step_3_4_13
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 13 8=7)
    (_a1 : A 13 9=14)
    (_a2 : A 13 10=15) :
    A 14 8=16 ∧ A 14 9=9 ∧ 11≤A 14 10 ∧ A 14 10≤12 := by
  have _l8 : L 13 8=1 := tr.left_low 13 (by decide) (by decide)
  have _l9_0 : L 13 9=0 := by
    have eqn := tr.low 13 8 (by decide) (by decide)
    change L 13 9=(A 13 8+L 13 8)/10 at eqn
    omega
  have _l10_0 : L 13 10=1 := by
    have eqn := tr.low 13 9 (by decide) (by decide)
    change L 13 10=(A 13 9+L 13 9)/10 at eqn
    omega
  have _tail_bit : H 13 11≤1 := tr.high_bits 13 11
  have _h10_0 : H 13 10=1 := by
    have eqn := tr.high 13 10 (by decide) (by decide)
    change H 13 10=(A 13 10+H 13 11)/10 at eqn
    omega
  have _h9_0 : H 13 9=1 := by
    have eqn := tr.high 13 9 (by decide) (by decide)
    change H 13 9=(A 13 9+H 13 10)/10 at eqn
    omega
  have eq8 := tr.step 13 (by decide) (by decide) 8 (by decide) (by decide)
  change A 14 8=(A 13 8+L 13 8)%10+(A 13 8+H 13 9)%10 at eq8
  have eq9 := tr.step 13 (by decide) (by decide) 9 (by decide) (by decide)
  change A 14 9=(A 13 9+L 13 9)%10+(A 13 9+H 13 10)%10 at eq9
  have eq10 := tr.step 13 (by decide) (by decide) 10 (by decide) (by decide)
  change A 14 10=(A 13 10+L 13 10)%10+(A 13 10+H 13 11)%10 at eq10
  omega

private theorem step_3_4_14
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 14 8=16)
    (_a1 : A 14 9=9)
    (_a2 : 11≤A 14 10)
    (_a3 : A 14 10≤12) :
    A 15 8=7 ∧ A 15 9=7 := by
  have _l8 : L 14 8=0 := tr.left_low 14 (by decide) (by decide)
  have _l9_0 : L 14 9=1 := by
    have eqn := tr.low 14 8 (by decide) (by decide)
    change L 14 9=(A 14 8+L 14 8)/10 at eqn
    omega
  have _tail_bit : H 14 11≤1 := tr.high_bits 14 11
  have _h10_0 : H 14 10=1 := by
    have eqn := tr.high 14 10 (by decide) (by decide)
    change H 14 10=(A 14 10+H 14 11)/10 at eqn
    omega
  have _h9_0 : H 14 9=1 := by
    have eqn := tr.high 14 9 (by decide) (by decide)
    change H 14 9=(A 14 9+H 14 10)/10 at eqn
    omega
  have _h8_0 : H 14 8=1 := by
    have eqn := tr.high 14 8 (by decide) (by decide)
    change H 14 8=(A 14 8+H 14 9)/10 at eqn
    omega
  have _bulk : A 14 7=0 := tr.even_bulk 14 (by omega)
  have eq8 := tr.step 14 (by decide) (by decide) 8 (by decide) (by decide)
  change A 15 8=(A 14 8+L 14 8)%10+(A 14 7+H 14 8)%10 at eq8
  have eq9 := tr.step 14 (by decide) (by decide) 9 (by decide) (by decide)
  change A 15 9=(A 14 9+L 14 9)%10+(A 14 8+H 14 9)%10 at eq9
  omega

private theorem step_3_10_8
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 8 8=3)
    (_a1 : A 8 9=10)
    (_a2 : A 8 10=18)
    (_a3 : A 8 11=18) :
    A 9 8=3 ∧ A 9 9=4 ∧ A 9 10=10 ∧ A 9 11=18 := by
  have _l8 : L 8 8=0 := tr.left_low 8 (by decide) (by decide)
  have _l9_0 : L 8 9=0 := by
    have eqn := tr.low 8 8 (by decide) (by decide)
    change L 8 9=(A 8 8+L 8 8)/10 at eqn
    omega
  have _l10_0 : L 8 10=1 := by
    have eqn := tr.low 8 9 (by decide) (by decide)
    change L 8 10=(A 8 9+L 8 9)/10 at eqn
    omega
  have _l11_0 : L 8 11=1 := by
    have eqn := tr.low 8 10 (by decide) (by decide)
    change L 8 11=(A 8 10+L 8 10)/10 at eqn
    omega
  have _tail_bit : H 8 12≤1 := tr.high_bits 8 12
  have _h11_0 : H 8 11=1 := by
    have eqn := tr.high 8 11 (by decide) (by decide)
    change H 8 11=(A 8 11+H 8 12)/10 at eqn
    omega
  have _h10_0 : H 8 10=1 := by
    have eqn := tr.high 8 10 (by decide) (by decide)
    change H 8 10=(A 8 10+H 8 11)/10 at eqn
    omega
  have _h9_0 : H 8 9=1 := by
    have eqn := tr.high 8 9 (by decide) (by decide)
    change H 8 9=(A 8 9+H 8 10)/10 at eqn
    omega
  have _h8_0 : H 8 8=0 := by
    have eqn := tr.high 8 8 (by decide) (by decide)
    change H 8 8=(A 8 8+H 8 9)/10 at eqn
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

private theorem step_3_10_9
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 9 8=3)
    (_a1 : A 9 9=4)
    (_a2 : A 9 10=10)
    (_a3 : A 9 11=18) :
    A 10 8=7 ∧ A 10 9=9 ∧ A 10 10=1 ∧ 17≤A 10 11 ∧ A 10 11≤18 := by
  have _l8 : L 9 8=1 := tr.left_low 9 (by decide) (by decide)
  have _l9_0 : L 9 9=0 := by
    have eqn := tr.low 9 8 (by decide) (by decide)
    change L 9 9=(A 9 8+L 9 8)/10 at eqn
    omega
  have _l10_0 : L 9 10=0 := by
    have eqn := tr.low 9 9 (by decide) (by decide)
    change L 9 10=(A 9 9+L 9 9)/10 at eqn
    omega
  have _l11_0 : L 9 11=1 := by
    have eqn := tr.low 9 10 (by decide) (by decide)
    change L 9 11=(A 9 10+L 9 10)/10 at eqn
    omega
  have _tail_bit : H 9 12≤1 := tr.high_bits 9 12
  have _h11_0 : H 9 11=1 := by
    have eqn := tr.high 9 11 (by decide) (by decide)
    change H 9 11=(A 9 11+H 9 12)/10 at eqn
    omega
  have _h10_0 : H 9 10=1 := by
    have eqn := tr.high 9 10 (by decide) (by decide)
    change H 9 10=(A 9 10+H 9 11)/10 at eqn
    omega
  have _h9_0 : H 9 9=0 := by
    have eqn := tr.high 9 9 (by decide) (by decide)
    change H 9 9=(A 9 9+H 9 10)/10 at eqn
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

private theorem step_3_10_10
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 10 8=7)
    (_a1 : A 10 9=9)
    (_a2 : A 10 10=1)
    (_a3 : 17≤A 10 11)
    (_a4 : A 10 11≤18) :
    A 11 8=7 ∧ A 11 9=16 ∧ A 11 10=10 ∧ 9≤A 11 11 ∧ A 11 11≤10 := by
  have _l8 : L 10 8=0 := tr.left_low 10 (by decide) (by decide)
  have _l9_0 : L 10 9=0 := by
    have eqn := tr.low 10 8 (by decide) (by decide)
    change L 10 9=(A 10 8+L 10 8)/10 at eqn
    omega
  have _l10_0 : L 10 10=0 := by
    have eqn := tr.low 10 9 (by decide) (by decide)
    change L 10 10=(A 10 9+L 10 9)/10 at eqn
    omega
  have _l11_0 : L 10 11=0 := by
    have eqn := tr.low 10 10 (by decide) (by decide)
    change L 10 11=(A 10 10+L 10 10)/10 at eqn
    omega
  have _tail_bit : H 10 12≤1 := tr.high_bits 10 12
  have _h11_0 : H 10 11=1 := by
    have eqn := tr.high 10 11 (by decide) (by decide)
    change H 10 11=(A 10 11+H 10 12)/10 at eqn
    omega
  have _h10_0 : H 10 10=0 := by
    have eqn := tr.high 10 10 (by decide) (by decide)
    change H 10 10=(A 10 10+H 10 11)/10 at eqn
    omega
  have _h9_0 : H 10 9=0 := by
    have eqn := tr.high 10 9 (by decide) (by decide)
    change H 10 9=(A 10 9+H 10 10)/10 at eqn
    omega
  have _h8_0 : H 10 8=0 := by
    have eqn := tr.high 10 8 (by decide) (by decide)
    change H 10 8=(A 10 8+H 10 9)/10 at eqn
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

private theorem step_3_10_11
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 11 8=7)
    (_a1 : A 11 9=16)
    (_a2 : A 11 10=10)
    (_a3 : 9≤A 11 11)
    (_a4 : A 11 11≤10) :
    A 12 8=16 ∧ A 12 9=13 ∧ 1≤A 12 10 ∧ A 12 10≤2 := by
  have _l8 : L 11 8=1 := tr.left_low 11 (by decide) (by decide)
  have _l9_0 : L 11 9=0 := by
    have eqn := tr.low 11 8 (by decide) (by decide)
    change L 11 9=(A 11 8+L 11 8)/10 at eqn
    omega
  have _l10_0 : L 11 10=1 := by
    have eqn := tr.low 11 9 (by decide) (by decide)
    change L 11 10=(A 11 9+L 11 9)/10 at eqn
    omega
  have _tail_bit : H 11 12≤1 := tr.high_bits 11 12
  have _h11_0 : 0≤H 11 11 := by
    have eqn := tr.high 11 11 (by decide) (by decide)
    change H 11 11=(A 11 11+H 11 12)/10 at eqn
    omega
  have _h11_1 : H 11 11≤1 := by
    have eqn := tr.high 11 11 (by decide) (by decide)
    change H 11 11=(A 11 11+H 11 12)/10 at eqn
    omega
  have _h10_0 : H 11 10=1 := by
    have eqn := tr.high 11 10 (by decide) (by decide)
    change H 11 10=(A 11 10+H 11 11)/10 at eqn
    omega
  have _h9_0 : H 11 9=1 := by
    have eqn := tr.high 11 9 (by decide) (by decide)
    change H 11 9=(A 11 9+H 11 10)/10 at eqn
    omega
  have eq8 := tr.step 11 (by decide) (by decide) 8 (by decide) (by decide)
  change A 12 8=(A 11 8+L 11 8)%10+(A 11 8+H 11 9)%10 at eq8
  have eq9 := tr.step 11 (by decide) (by decide) 9 (by decide) (by decide)
  change A 12 9=(A 11 9+L 11 9)%10+(A 11 9+H 11 10)%10 at eq9
  have eq10 := tr.step 11 (by decide) (by decide) 10 (by decide) (by decide)
  change A 12 10=(A 11 10+L 11 10)%10+(A 11 10+H 11 11)%10 at eq10
  omega

private theorem step_3_10_12
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 12 8=16)
    (_a1 : A 12 9=13)
    (_a2 : 1≤A 12 10)
    (_a3 : A 12 10≤2) :
    A 13 8=7 ∧ A 13 9=11 ∧ 5≤A 13 10 ∧ A 13 10≤6 := by
  have _l8 : L 12 8=0 := tr.left_low 12 (by decide) (by decide)
  have _l9_0 : L 12 9=1 := by
    have eqn := tr.low 12 8 (by decide) (by decide)
    change L 12 9=(A 12 8+L 12 8)/10 at eqn
    omega
  have _l10_0 : L 12 10=1 := by
    have eqn := tr.low 12 9 (by decide) (by decide)
    change L 12 10=(A 12 9+L 12 9)/10 at eqn
    omega
  have _tail_bit : H 12 11≤1 := tr.high_bits 12 11
  have _h10_0 : H 12 10=0 := by
    have eqn := tr.high 12 10 (by decide) (by decide)
    change H 12 10=(A 12 10+H 12 11)/10 at eqn
    omega
  have _h9_0 : H 12 9=1 := by
    have eqn := tr.high 12 9 (by decide) (by decide)
    change H 12 9=(A 12 9+H 12 10)/10 at eqn
    omega
  have _h8_0 : H 12 8=1 := by
    have eqn := tr.high 12 8 (by decide) (by decide)
    change H 12 8=(A 12 8+H 12 9)/10 at eqn
    omega
  have _bulk : A 12 7=0 := tr.even_bulk 12 (by omega)
  have eq8 := tr.step 12 (by decide) (by decide) 8 (by decide) (by decide)
  change A 13 8=(A 12 8+L 12 8)%10+(A 12 7+H 12 8)%10 at eq8
  have eq9 := tr.step 12 (by decide) (by decide) 9 (by decide) (by decide)
  change A 13 9=(A 12 9+L 12 9)%10+(A 12 8+H 12 9)%10 at eq9
  have eq10 := tr.step 12 (by decide) (by decide) 10 (by decide) (by decide)
  change A 13 10=(A 12 10+L 12 10)%10+(A 12 9+H 12 10)%10 at eq10
  omega

private theorem step_3_10_13
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 13 8=7)
    (_a1 : A 13 9=11)
    (_a2 : 5≤A 13 10)
    (_a3 : A 13 10≤6) :
    A 14 8=16 ∧ A 14 9=2 ∧ 11≤A 14 10 ∧ A 14 10≤14 := by
  have _l8 : L 13 8=1 := tr.left_low 13 (by decide) (by decide)
  have _l9_0 : L 13 9=0 := by
    have eqn := tr.low 13 8 (by decide) (by decide)
    change L 13 9=(A 13 8+L 13 8)/10 at eqn
    omega
  have _l10_0 : L 13 10=1 := by
    have eqn := tr.low 13 9 (by decide) (by decide)
    change L 13 10=(A 13 9+L 13 9)/10 at eqn
    omega
  have _tail_bit : H 13 11≤1 := tr.high_bits 13 11
  have _h10_0 : H 13 10=0 := by
    have eqn := tr.high 13 10 (by decide) (by decide)
    change H 13 10=(A 13 10+H 13 11)/10 at eqn
    omega
  have _h9_0 : H 13 9=1 := by
    have eqn := tr.high 13 9 (by decide) (by decide)
    change H 13 9=(A 13 9+H 13 10)/10 at eqn
    omega
  have eq8 := tr.step 13 (by decide) (by decide) 8 (by decide) (by decide)
  change A 14 8=(A 13 8+L 13 8)%10+(A 13 8+H 13 9)%10 at eq8
  have eq9 := tr.step 13 (by decide) (by decide) 9 (by decide) (by decide)
  change A 14 9=(A 13 9+L 13 9)%10+(A 13 9+H 13 10)%10 at eq9
  have eq10 := tr.step 13 (by decide) (by decide) 10 (by decide) (by decide)
  change A 14 10=(A 13 10+L 13 10)%10+(A 13 10+H 13 11)%10 at eq10
  omega

private theorem step_3_10_14
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 14 8=16)
    (_a1 : A 14 9=2)
    (_a2 : 11≤A 14 10)
    (_a3 : A 14 10≤14) :
    A 15 8=7 ∧ A 15 9=9 ∧ 4≤A 15 10 ∧ A 15 10≤7 := by
  have _l8 : L 14 8=0 := tr.left_low 14 (by decide) (by decide)
  have _l9_0 : L 14 9=1 := by
    have eqn := tr.low 14 8 (by decide) (by decide)
    change L 14 9=(A 14 8+L 14 8)/10 at eqn
    omega
  have _l10_0 : L 14 10=0 := by
    have eqn := tr.low 14 9 (by decide) (by decide)
    change L 14 10=(A 14 9+L 14 9)/10 at eqn
    omega
  have _tail_bit : H 14 11≤1 := tr.high_bits 14 11
  have _h10_0 : H 14 10=1 := by
    have eqn := tr.high 14 10 (by decide) (by decide)
    change H 14 10=(A 14 10+H 14 11)/10 at eqn
    omega
  have _h9_0 : H 14 9=0 := by
    have eqn := tr.high 14 9 (by decide) (by decide)
    change H 14 9=(A 14 9+H 14 10)/10 at eqn
    omega
  have _h8_0 : H 14 8=1 := by
    have eqn := tr.high 14 8 (by decide) (by decide)
    change H 14 8=(A 14 8+H 14 9)/10 at eqn
    omega
  have _bulk : A 14 7=0 := tr.even_bulk 14 (by omega)
  have eq8 := tr.step 14 (by decide) (by decide) 8 (by decide) (by decide)
  change A 15 8=(A 14 8+L 14 8)%10+(A 14 7+H 14 8)%10 at eq8
  have eq9 := tr.step 14 (by decide) (by decide) 9 (by decide) (by decide)
  change A 15 9=(A 14 9+L 14 9)%10+(A 14 8+H 14 9)%10 at eq9
  have eq10 := tr.step 14 (by decide) (by decide) 10 (by decide) (by decide)
  change A 15 10=(A 14 10+L 14 10)%10+(A 14 9+H 14 10)%10 at eq10
  omega

private theorem step_3_12_8
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 8 8=3)
    (_a1 : A 8 9=12)
    (_a2 : A 8 10=18)
    (_a3 : A 8 11=18) :
    A 9 8=3 ∧ A 9 9=6 ∧ A 9 10=12 ∧ A 9 11=18 := by
  have _l8 : L 8 8=0 := tr.left_low 8 (by decide) (by decide)
  have _l9_0 : L 8 9=0 := by
    have eqn := tr.low 8 8 (by decide) (by decide)
    change L 8 9=(A 8 8+L 8 8)/10 at eqn
    omega
  have _l10_0 : L 8 10=1 := by
    have eqn := tr.low 8 9 (by decide) (by decide)
    change L 8 10=(A 8 9+L 8 9)/10 at eqn
    omega
  have _l11_0 : L 8 11=1 := by
    have eqn := tr.low 8 10 (by decide) (by decide)
    change L 8 11=(A 8 10+L 8 10)/10 at eqn
    omega
  have _tail_bit : H 8 12≤1 := tr.high_bits 8 12
  have _h11_0 : H 8 11=1 := by
    have eqn := tr.high 8 11 (by decide) (by decide)
    change H 8 11=(A 8 11+H 8 12)/10 at eqn
    omega
  have _h10_0 : H 8 10=1 := by
    have eqn := tr.high 8 10 (by decide) (by decide)
    change H 8 10=(A 8 10+H 8 11)/10 at eqn
    omega
  have _h9_0 : H 8 9=1 := by
    have eqn := tr.high 8 9 (by decide) (by decide)
    change H 8 9=(A 8 9+H 8 10)/10 at eqn
    omega
  have _h8_0 : H 8 8=0 := by
    have eqn := tr.high 8 8 (by decide) (by decide)
    change H 8 8=(A 8 8+H 8 9)/10 at eqn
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

private theorem step_3_12_9
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 9 8=3)
    (_a1 : A 9 9=6)
    (_a2 : A 9 10=12)
    (_a3 : A 9 11=18) :
    A 10 8=7 ∧ A 10 9=13 ∧ A 10 10=5 ∧ 17≤A 10 11 ∧ A 10 11≤18 := by
  have _l8 : L 9 8=1 := tr.left_low 9 (by decide) (by decide)
  have _l9_0 : L 9 9=0 := by
    have eqn := tr.low 9 8 (by decide) (by decide)
    change L 9 9=(A 9 8+L 9 8)/10 at eqn
    omega
  have _l10_0 : L 9 10=0 := by
    have eqn := tr.low 9 9 (by decide) (by decide)
    change L 9 10=(A 9 9+L 9 9)/10 at eqn
    omega
  have _l11_0 : L 9 11=1 := by
    have eqn := tr.low 9 10 (by decide) (by decide)
    change L 9 11=(A 9 10+L 9 10)/10 at eqn
    omega
  have _tail_bit : H 9 12≤1 := tr.high_bits 9 12
  have _h11_0 : H 9 11=1 := by
    have eqn := tr.high 9 11 (by decide) (by decide)
    change H 9 11=(A 9 11+H 9 12)/10 at eqn
    omega
  have _h10_0 : H 9 10=1 := by
    have eqn := tr.high 9 10 (by decide) (by decide)
    change H 9 10=(A 9 10+H 9 11)/10 at eqn
    omega
  have _h9_0 : H 9 9=0 := by
    have eqn := tr.high 9 9 (by decide) (by decide)
    change H 9 9=(A 9 9+H 9 10)/10 at eqn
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

private theorem step_3_12_10
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 10 8=7)
    (_a1 : A 10 9=13)
    (_a2 : A 10 10=5)
    (_a3 : 17≤A 10 11)
    (_a4 : A 10 11≤18) :
    A 11 8=7 ∧ A 11 9=11 ∧ A 11 10=9 ∧ 13≤A 11 11 ∧ A 11 11≤14 := by
  have _l8 : L 10 8=0 := tr.left_low 10 (by decide) (by decide)
  have _l9_0 : L 10 9=0 := by
    have eqn := tr.low 10 8 (by decide) (by decide)
    change L 10 9=(A 10 8+L 10 8)/10 at eqn
    omega
  have _l10_0 : L 10 10=1 := by
    have eqn := tr.low 10 9 (by decide) (by decide)
    change L 10 10=(A 10 9+L 10 9)/10 at eqn
    omega
  have _l11_0 : L 10 11=0 := by
    have eqn := tr.low 10 10 (by decide) (by decide)
    change L 10 11=(A 10 10+L 10 10)/10 at eqn
    omega
  have _tail_bit : H 10 12≤1 := tr.high_bits 10 12
  have _h11_0 : H 10 11=1 := by
    have eqn := tr.high 10 11 (by decide) (by decide)
    change H 10 11=(A 10 11+H 10 12)/10 at eqn
    omega
  have _h10_0 : H 10 10=0 := by
    have eqn := tr.high 10 10 (by decide) (by decide)
    change H 10 10=(A 10 10+H 10 11)/10 at eqn
    omega
  have _h9_0 : H 10 9=1 := by
    have eqn := tr.high 10 9 (by decide) (by decide)
    change H 10 9=(A 10 9+H 10 10)/10 at eqn
    omega
  have _h8_0 : H 10 8=0 := by
    have eqn := tr.high 10 8 (by decide) (by decide)
    change H 10 8=(A 10 8+H 10 9)/10 at eqn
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

private theorem step_3_12_11
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 11 8=7)
    (_a1 : A 11 9=11)
    (_a2 : A 11 10=9)
    (_a3 : 13≤A 11 11)
    (_a4 : A 11 11≤14) :
    A 12 8=16 ∧ A 12 9=3 ∧ A 12 10=0 := by
  have _l8 : L 11 8=1 := tr.left_low 11 (by decide) (by decide)
  have _l9_0 : L 11 9=0 := by
    have eqn := tr.low 11 8 (by decide) (by decide)
    change L 11 9=(A 11 8+L 11 8)/10 at eqn
    omega
  have _l10_0 : L 11 10=1 := by
    have eqn := tr.low 11 9 (by decide) (by decide)
    change L 11 10=(A 11 9+L 11 9)/10 at eqn
    omega
  have _tail_bit : H 11 12≤1 := tr.high_bits 11 12
  have _h11_0 : H 11 11=1 := by
    have eqn := tr.high 11 11 (by decide) (by decide)
    change H 11 11=(A 11 11+H 11 12)/10 at eqn
    omega
  have _h10_0 : H 11 10=1 := by
    have eqn := tr.high 11 10 (by decide) (by decide)
    change H 11 10=(A 11 10+H 11 11)/10 at eqn
    omega
  have _h9_0 : H 11 9=1 := by
    have eqn := tr.high 11 9 (by decide) (by decide)
    change H 11 9=(A 11 9+H 11 10)/10 at eqn
    omega
  have eq8 := tr.step 11 (by decide) (by decide) 8 (by decide) (by decide)
  change A 12 8=(A 11 8+L 11 8)%10+(A 11 8+H 11 9)%10 at eq8
  have eq9 := tr.step 11 (by decide) (by decide) 9 (by decide) (by decide)
  change A 12 9=(A 11 9+L 11 9)%10+(A 11 9+H 11 10)%10 at eq9
  have eq10 := tr.step 11 (by decide) (by decide) 10 (by decide) (by decide)
  change A 12 10=(A 11 10+L 11 10)%10+(A 11 10+H 11 11)%10 at eq10
  omega

private theorem step_3_12_12
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 12 8=16)
    (_a1 : A 12 9=3)
    (_a2 : A 12 10=0) :
    A 13 8=7 ∧ A 13 9=10 ∧ A 13 10=3 := by
  have _l8 : L 12 8=0 := tr.left_low 12 (by decide) (by decide)
  have _l9_0 : L 12 9=1 := by
    have eqn := tr.low 12 8 (by decide) (by decide)
    change L 12 9=(A 12 8+L 12 8)/10 at eqn
    omega
  have _l10_0 : L 12 10=0 := by
    have eqn := tr.low 12 9 (by decide) (by decide)
    change L 12 10=(A 12 9+L 12 9)/10 at eqn
    omega
  have _tail_bit : H 12 11≤1 := tr.high_bits 12 11
  have _h10_0 : H 12 10=0 := by
    have eqn := tr.high 12 10 (by decide) (by decide)
    change H 12 10=(A 12 10+H 12 11)/10 at eqn
    omega
  have _h9_0 : H 12 9=0 := by
    have eqn := tr.high 12 9 (by decide) (by decide)
    change H 12 9=(A 12 9+H 12 10)/10 at eqn
    omega
  have _h8_0 : H 12 8=1 := by
    have eqn := tr.high 12 8 (by decide) (by decide)
    change H 12 8=(A 12 8+H 12 9)/10 at eqn
    omega
  have _bulk : A 12 7=0 := tr.even_bulk 12 (by omega)
  have eq8 := tr.step 12 (by decide) (by decide) 8 (by decide) (by decide)
  change A 13 8=(A 12 8+L 12 8)%10+(A 12 7+H 12 8)%10 at eq8
  have eq9 := tr.step 12 (by decide) (by decide) 9 (by decide) (by decide)
  change A 13 9=(A 12 9+L 12 9)%10+(A 12 8+H 12 9)%10 at eq9
  have eq10 := tr.step 12 (by decide) (by decide) 10 (by decide) (by decide)
  change A 13 10=(A 12 10+L 12 10)%10+(A 12 9+H 12 10)%10 at eq10
  omega

private theorem step_3_12_13
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 13 8=7)
    (_a1 : A 13 9=10)
    (_a2 : A 13 10=3) :
    A 14 8=16 ∧ A 14 9=0 ∧ 7≤A 14 10 ∧ A 14 10≤8 := by
  have _l8 : L 13 8=1 := tr.left_low 13 (by decide) (by decide)
  have _l9_0 : L 13 9=0 := by
    have eqn := tr.low 13 8 (by decide) (by decide)
    change L 13 9=(A 13 8+L 13 8)/10 at eqn
    omega
  have _l10_0 : L 13 10=1 := by
    have eqn := tr.low 13 9 (by decide) (by decide)
    change L 13 10=(A 13 9+L 13 9)/10 at eqn
    omega
  have _tail_bit : H 13 11≤1 := tr.high_bits 13 11
  have _h10_0 : H 13 10=0 := by
    have eqn := tr.high 13 10 (by decide) (by decide)
    change H 13 10=(A 13 10+H 13 11)/10 at eqn
    omega
  have _h9_0 : H 13 9=1 := by
    have eqn := tr.high 13 9 (by decide) (by decide)
    change H 13 9=(A 13 9+H 13 10)/10 at eqn
    omega
  have eq8 := tr.step 13 (by decide) (by decide) 8 (by decide) (by decide)
  change A 14 8=(A 13 8+L 13 8)%10+(A 13 8+H 13 9)%10 at eq8
  have eq9 := tr.step 13 (by decide) (by decide) 9 (by decide) (by decide)
  change A 14 9=(A 13 9+L 13 9)%10+(A 13 9+H 13 10)%10 at eq9
  have eq10 := tr.step 13 (by decide) (by decide) 10 (by decide) (by decide)
  change A 14 10=(A 13 10+L 13 10)%10+(A 13 10+H 13 11)%10 at eq10
  omega

private theorem step_3_12_14
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 14 8=16)
    (_a1 : A 14 9=0)
    (_a2 : 7≤A 14 10)
    (_a3 : A 14 10≤8) :
    A 15 8=7 ∧ A 15 9=7 := by
  have _l8 : L 14 8=0 := tr.left_low 14 (by decide) (by decide)
  have _l9_0 : L 14 9=1 := by
    have eqn := tr.low 14 8 (by decide) (by decide)
    change L 14 9=(A 14 8+L 14 8)/10 at eqn
    omega
  have _tail_bit : H 14 11≤1 := tr.high_bits 14 11
  have _h10_0 : H 14 10=0 := by
    have eqn := tr.high 14 10 (by decide) (by decide)
    change H 14 10=(A 14 10+H 14 11)/10 at eqn
    omega
  have _h9_0 : H 14 9=0 := by
    have eqn := tr.high 14 9 (by decide) (by decide)
    change H 14 9=(A 14 9+H 14 10)/10 at eqn
    omega
  have _h8_0 : H 14 8=1 := by
    have eqn := tr.high 14 8 (by decide) (by decide)
    change H 14 8=(A 14 8+H 14 9)/10 at eqn
    omega
  have _bulk : A 14 7=0 := tr.even_bulk 14 (by omega)
  have eq8 := tr.step 14 (by decide) (by decide) 8 (by decide) (by decide)
  change A 15 8=(A 14 8+L 14 8)%10+(A 14 7+H 14 8)%10 at eq8
  have eq9 := tr.step 14 (by decide) (by decide) 9 (by decide) (by decide)
  change A 15 9=(A 14 9+L 14 9)%10+(A 14 8+H 14 9)%10 at eq9
  omega

private theorem step_5_6_8
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 8 8=5)
    (_a1 : A 8 9=6)
    (_a2 : A 8 10=18)
    (_a3 : A 8 11=18) :
    A 9 8=5 ∧ A 9 9=11 ∧ A 9 10=15 ∧ A 9 11=18 := by
  have _l8 : L 8 8=0 := tr.left_low 8 (by decide) (by decide)
  have _l9_0 : L 8 9=0 := by
    have eqn := tr.low 8 8 (by decide) (by decide)
    change L 8 9=(A 8 8+L 8 8)/10 at eqn
    omega
  have _l10_0 : L 8 10=0 := by
    have eqn := tr.low 8 9 (by decide) (by decide)
    change L 8 10=(A 8 9+L 8 9)/10 at eqn
    omega
  have _l11_0 : L 8 11=1 := by
    have eqn := tr.low 8 10 (by decide) (by decide)
    change L 8 11=(A 8 10+L 8 10)/10 at eqn
    omega
  have _tail_bit : H 8 12≤1 := tr.high_bits 8 12
  have _h11_0 : H 8 11=1 := by
    have eqn := tr.high 8 11 (by decide) (by decide)
    change H 8 11=(A 8 11+H 8 12)/10 at eqn
    omega
  have _h10_0 : H 8 10=1 := by
    have eqn := tr.high 8 10 (by decide) (by decide)
    change H 8 10=(A 8 10+H 8 11)/10 at eqn
    omega
  have _h9_0 : H 8 9=0 := by
    have eqn := tr.high 8 9 (by decide) (by decide)
    change H 8 9=(A 8 9+H 8 10)/10 at eqn
    omega
  have _h8_0 : H 8 8=0 := by
    have eqn := tr.high 8 8 (by decide) (by decide)
    change H 8 8=(A 8 8+H 8 9)/10 at eqn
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

private theorem step_5_6_9
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 9 8=5)
    (_a1 : A 9 9=11)
    (_a2 : A 9 10=15)
    (_a3 : A 9 11=18) :
    A 10 8=12 ∧ A 10 9=3 ∧ A 10 10=12 ∧ 17≤A 10 11 ∧ A 10 11≤18 := by
  have _l8 : L 9 8=1 := tr.left_low 9 (by decide) (by decide)
  have _l9_0 : L 9 9=0 := by
    have eqn := tr.low 9 8 (by decide) (by decide)
    change L 9 9=(A 9 8+L 9 8)/10 at eqn
    omega
  have _l10_0 : L 9 10=1 := by
    have eqn := tr.low 9 9 (by decide) (by decide)
    change L 9 10=(A 9 9+L 9 9)/10 at eqn
    omega
  have _l11_0 : L 9 11=1 := by
    have eqn := tr.low 9 10 (by decide) (by decide)
    change L 9 11=(A 9 10+L 9 10)/10 at eqn
    omega
  have _tail_bit : H 9 12≤1 := tr.high_bits 9 12
  have _h11_0 : H 9 11=1 := by
    have eqn := tr.high 9 11 (by decide) (by decide)
    change H 9 11=(A 9 11+H 9 12)/10 at eqn
    omega
  have _h10_0 : H 9 10=1 := by
    have eqn := tr.high 9 10 (by decide) (by decide)
    change H 9 10=(A 9 10+H 9 11)/10 at eqn
    omega
  have _h9_0 : H 9 9=1 := by
    have eqn := tr.high 9 9 (by decide) (by decide)
    change H 9 9=(A 9 9+H 9 10)/10 at eqn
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

private theorem step_5_6_10
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 10 8=12)
    (_a1 : A 10 9=3)
    (_a2 : A 10 10=12)
    (_a3 : 17≤A 10 11)
    (_a4 : A 10 11≤18) :
    A 11 8=3 ∧ A 11 9=6 ∧ A 11 10=6 ∧ 11≤A 11 11 ∧ A 11 11≤12 := by
  have _l8 : L 10 8=0 := tr.left_low 10 (by decide) (by decide)
  have _l9_0 : L 10 9=1 := by
    have eqn := tr.low 10 8 (by decide) (by decide)
    change L 10 9=(A 10 8+L 10 8)/10 at eqn
    omega
  have _l10_0 : L 10 10=0 := by
    have eqn := tr.low 10 9 (by decide) (by decide)
    change L 10 10=(A 10 9+L 10 9)/10 at eqn
    omega
  have _l11_0 : L 10 11=1 := by
    have eqn := tr.low 10 10 (by decide) (by decide)
    change L 10 11=(A 10 10+L 10 10)/10 at eqn
    omega
  have _tail_bit : H 10 12≤1 := tr.high_bits 10 12
  have _h11_0 : H 10 11=1 := by
    have eqn := tr.high 10 11 (by decide) (by decide)
    change H 10 11=(A 10 11+H 10 12)/10 at eqn
    omega
  have _h10_0 : H 10 10=1 := by
    have eqn := tr.high 10 10 (by decide) (by decide)
    change H 10 10=(A 10 10+H 10 11)/10 at eqn
    omega
  have _h9_0 : H 10 9=0 := by
    have eqn := tr.high 10 9 (by decide) (by decide)
    change H 10 9=(A 10 9+H 10 10)/10 at eqn
    omega
  have _h8_0 : H 10 8=1 := by
    have eqn := tr.high 10 8 (by decide) (by decide)
    change H 10 8=(A 10 8+H 10 9)/10 at eqn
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

private theorem step_5_6_11
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 11 8=3)
    (_a1 : A 11 9=6)
    (_a2 : A 11 10=6)
    (_a3 : 11≤A 11 11)
    (_a4 : A 11 11≤12) :
    A 12 8=7 ∧ A 12 9=12 ∧ A 12 10=13 := by
  have _l8 : L 11 8=1 := tr.left_low 11 (by decide) (by decide)
  have _l9_0 : L 11 9=0 := by
    have eqn := tr.low 11 8 (by decide) (by decide)
    change L 11 9=(A 11 8+L 11 8)/10 at eqn
    omega
  have _l10_0 : L 11 10=0 := by
    have eqn := tr.low 11 9 (by decide) (by decide)
    change L 11 10=(A 11 9+L 11 9)/10 at eqn
    omega
  have _tail_bit : H 11 12≤1 := tr.high_bits 11 12
  have _h11_0 : H 11 11=1 := by
    have eqn := tr.high 11 11 (by decide) (by decide)
    change H 11 11=(A 11 11+H 11 12)/10 at eqn
    omega
  have _h10_0 : H 11 10=0 := by
    have eqn := tr.high 11 10 (by decide) (by decide)
    change H 11 10=(A 11 10+H 11 11)/10 at eqn
    omega
  have _h9_0 : H 11 9=0 := by
    have eqn := tr.high 11 9 (by decide) (by decide)
    change H 11 9=(A 11 9+H 11 10)/10 at eqn
    omega
  have eq8 := tr.step 11 (by decide) (by decide) 8 (by decide) (by decide)
  change A 12 8=(A 11 8+L 11 8)%10+(A 11 8+H 11 9)%10 at eq8
  have eq9 := tr.step 11 (by decide) (by decide) 9 (by decide) (by decide)
  change A 12 9=(A 11 9+L 11 9)%10+(A 11 9+H 11 10)%10 at eq9
  have eq10 := tr.step 11 (by decide) (by decide) 10 (by decide) (by decide)
  change A 12 10=(A 11 10+L 11 10)%10+(A 11 10+H 11 11)%10 at eq10
  omega

private theorem step_5_6_12
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 12 8=7)
    (_a1 : A 12 9=12)
    (_a2 : A 12 10=13) :
    A 13 8=7 ∧ A 13 9=10 ∧ A 13 10=7 := by
  have _l8 : L 12 8=0 := tr.left_low 12 (by decide) (by decide)
  have _l9_0 : L 12 9=0 := by
    have eqn := tr.low 12 8 (by decide) (by decide)
    change L 12 9=(A 12 8+L 12 8)/10 at eqn
    omega
  have _l10_0 : L 12 10=1 := by
    have eqn := tr.low 12 9 (by decide) (by decide)
    change L 12 10=(A 12 9+L 12 9)/10 at eqn
    omega
  have _tail_bit : H 12 11≤1 := tr.high_bits 12 11
  have _h10_0 : H 12 10=1 := by
    have eqn := tr.high 12 10 (by decide) (by decide)
    change H 12 10=(A 12 10+H 12 11)/10 at eqn
    omega
  have _h9_0 : H 12 9=1 := by
    have eqn := tr.high 12 9 (by decide) (by decide)
    change H 12 9=(A 12 9+H 12 10)/10 at eqn
    omega
  have _h8_0 : H 12 8=0 := by
    have eqn := tr.high 12 8 (by decide) (by decide)
    change H 12 8=(A 12 8+H 12 9)/10 at eqn
    omega
  have _bulk : A 12 7=0 := tr.even_bulk 12 (by omega)
  have eq8 := tr.step 12 (by decide) (by decide) 8 (by decide) (by decide)
  change A 13 8=(A 12 8+L 12 8)%10+(A 12 7+H 12 8)%10 at eq8
  have eq9 := tr.step 12 (by decide) (by decide) 9 (by decide) (by decide)
  change A 13 9=(A 12 9+L 12 9)%10+(A 12 8+H 12 9)%10 at eq9
  have eq10 := tr.step 12 (by decide) (by decide) 10 (by decide) (by decide)
  change A 13 10=(A 12 10+L 12 10)%10+(A 12 9+H 12 10)%10 at eq10
  omega

private theorem step_5_6_13
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 13 8=7)
    (_a1 : A 13 9=10)
    (_a2 : A 13 10=7) :
    A 14 8=16 ∧ A 14 9=0 ∧ 15≤A 14 10 ∧ A 14 10≤16 := by
  have _l8 : L 13 8=1 := tr.left_low 13 (by decide) (by decide)
  have _l9_0 : L 13 9=0 := by
    have eqn := tr.low 13 8 (by decide) (by decide)
    change L 13 9=(A 13 8+L 13 8)/10 at eqn
    omega
  have _l10_0 : L 13 10=1 := by
    have eqn := tr.low 13 9 (by decide) (by decide)
    change L 13 10=(A 13 9+L 13 9)/10 at eqn
    omega
  have _tail_bit : H 13 11≤1 := tr.high_bits 13 11
  have _h10_0 : H 13 10=0 := by
    have eqn := tr.high 13 10 (by decide) (by decide)
    change H 13 10=(A 13 10+H 13 11)/10 at eqn
    omega
  have _h9_0 : H 13 9=1 := by
    have eqn := tr.high 13 9 (by decide) (by decide)
    change H 13 9=(A 13 9+H 13 10)/10 at eqn
    omega
  have eq8 := tr.step 13 (by decide) (by decide) 8 (by decide) (by decide)
  change A 14 8=(A 13 8+L 13 8)%10+(A 13 8+H 13 9)%10 at eq8
  have eq9 := tr.step 13 (by decide) (by decide) 9 (by decide) (by decide)
  change A 14 9=(A 13 9+L 13 9)%10+(A 13 9+H 13 10)%10 at eq9
  have eq10 := tr.step 13 (by decide) (by decide) 10 (by decide) (by decide)
  change A 14 10=(A 13 10+L 13 10)%10+(A 13 10+H 13 11)%10 at eq10
  omega

private theorem step_5_6_14
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 14 8=16)
    (_a1 : A 14 9=0)
    (_a2 : 15≤A 14 10)
    (_a3 : A 14 10≤16) :
    A 15 8=7 ∧ A 15 9=7 := by
  have _l8 : L 14 8=0 := tr.left_low 14 (by decide) (by decide)
  have _l9_0 : L 14 9=1 := by
    have eqn := tr.low 14 8 (by decide) (by decide)
    change L 14 9=(A 14 8+L 14 8)/10 at eqn
    omega
  have _tail_bit : H 14 11≤1 := tr.high_bits 14 11
  have _h10_0 : H 14 10=1 := by
    have eqn := tr.high 14 10 (by decide) (by decide)
    change H 14 10=(A 14 10+H 14 11)/10 at eqn
    omega
  have _h9_0 : H 14 9=0 := by
    have eqn := tr.high 14 9 (by decide) (by decide)
    change H 14 9=(A 14 9+H 14 10)/10 at eqn
    omega
  have _h8_0 : H 14 8=1 := by
    have eqn := tr.high 14 8 (by decide) (by decide)
    change H 14 8=(A 14 8+H 14 9)/10 at eqn
    omega
  have _bulk : A 14 7=0 := tr.even_bulk 14 (by omega)
  have eq8 := tr.step 14 (by decide) (by decide) 8 (by decide) (by decide)
  change A 15 8=(A 14 8+L 14 8)%10+(A 14 7+H 14 8)%10 at eq8
  have eq9 := tr.step 14 (by decide) (by decide) 9 (by decide) (by decide)
  change A 15 9=(A 14 9+L 14 9)%10+(A 14 8+H 14 9)%10 at eq9
  omega

private theorem step_5_12_8
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 8 8=5)
    (_a1 : A 8 9=12)
    (_a2 : A 8 10=18)
    (_a3 : A 8 11=18) :
    A 9 8=5 ∧ A 9 9=8 := by
  have _l8 : L 8 8=0 := tr.left_low 8 (by decide) (by decide)
  have _l9_0 : L 8 9=0 := by
    have eqn := tr.low 8 8 (by decide) (by decide)
    change L 8 9=(A 8 8+L 8 8)/10 at eqn
    omega
  have _tail_bit : H 8 12≤1 := tr.high_bits 8 12
  have _h11_0 : H 8 11=1 := by
    have eqn := tr.high 8 11 (by decide) (by decide)
    change H 8 11=(A 8 11+H 8 12)/10 at eqn
    omega
  have _h10_0 : H 8 10=1 := by
    have eqn := tr.high 8 10 (by decide) (by decide)
    change H 8 10=(A 8 10+H 8 11)/10 at eqn
    omega
  have _h9_0 : H 8 9=1 := by
    have eqn := tr.high 8 9 (by decide) (by decide)
    change H 8 9=(A 8 9+H 8 10)/10 at eqn
    omega
  have _h8_0 : H 8 8=0 := by
    have eqn := tr.high 8 8 (by decide) (by decide)
    change H 8 8=(A 8 8+H 8 9)/10 at eqn
    omega
  have _bulk : A 8 7=0 := tr.even_bulk 8 (by omega)
  have eq8 := tr.step 8 (by decide) (by decide) 8 (by decide) (by decide)
  change A 9 8=(A 8 8+L 8 8)%10+(A 8 7+H 8 8)%10 at eq8
  have eq9 := tr.step 8 (by decide) (by decide) 9 (by decide) (by decide)
  change A 9 9=(A 8 9+L 8 9)%10+(A 8 8+H 8 9)%10 at eq9
  omega

private theorem step_11_12_8
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 8 8=11)
    (_a1 : A 8 9=12)
    (_a2 : A 8 10=18)
    (_a3 : A 8 11=18) :
    A 9 8=2 ∧ A 9 9=5 ∧ A 9 10=12 ∧ A 9 11=18 := by
  have _l8 : L 8 8=0 := tr.left_low 8 (by decide) (by decide)
  have _l9_0 : L 8 9=1 := by
    have eqn := tr.low 8 8 (by decide) (by decide)
    change L 8 9=(A 8 8+L 8 8)/10 at eqn
    omega
  have _l10_0 : L 8 10=1 := by
    have eqn := tr.low 8 9 (by decide) (by decide)
    change L 8 10=(A 8 9+L 8 9)/10 at eqn
    omega
  have _l11_0 : L 8 11=1 := by
    have eqn := tr.low 8 10 (by decide) (by decide)
    change L 8 11=(A 8 10+L 8 10)/10 at eqn
    omega
  have _tail_bit : H 8 12≤1 := tr.high_bits 8 12
  have _h11_0 : H 8 11=1 := by
    have eqn := tr.high 8 11 (by decide) (by decide)
    change H 8 11=(A 8 11+H 8 12)/10 at eqn
    omega
  have _h10_0 : H 8 10=1 := by
    have eqn := tr.high 8 10 (by decide) (by decide)
    change H 8 10=(A 8 10+H 8 11)/10 at eqn
    omega
  have _h9_0 : H 8 9=1 := by
    have eqn := tr.high 8 9 (by decide) (by decide)
    change H 8 9=(A 8 9+H 8 10)/10 at eqn
    omega
  have _h8_0 : H 8 8=1 := by
    have eqn := tr.high 8 8 (by decide) (by decide)
    change H 8 8=(A 8 8+H 8 9)/10 at eqn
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

private theorem step_11_12_9
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 9 8=2)
    (_a1 : A 9 9=5)
    (_a2 : A 9 10=12)
    (_a3 : A 9 11=18) :
    A 10 8=5 ∧ A 10 9=11 ∧ A 10 10=5 ∧ 17≤A 10 11 ∧ A 10 11≤18 := by
  have _l8 : L 9 8=1 := tr.left_low 9 (by decide) (by decide)
  have _l9_0 : L 9 9=0 := by
    have eqn := tr.low 9 8 (by decide) (by decide)
    change L 9 9=(A 9 8+L 9 8)/10 at eqn
    omega
  have _l10_0 : L 9 10=0 := by
    have eqn := tr.low 9 9 (by decide) (by decide)
    change L 9 10=(A 9 9+L 9 9)/10 at eqn
    omega
  have _l11_0 : L 9 11=1 := by
    have eqn := tr.low 9 10 (by decide) (by decide)
    change L 9 11=(A 9 10+L 9 10)/10 at eqn
    omega
  have _tail_bit : H 9 12≤1 := tr.high_bits 9 12
  have _h11_0 : H 9 11=1 := by
    have eqn := tr.high 9 11 (by decide) (by decide)
    change H 9 11=(A 9 11+H 9 12)/10 at eqn
    omega
  have _h10_0 : H 9 10=1 := by
    have eqn := tr.high 9 10 (by decide) (by decide)
    change H 9 10=(A 9 10+H 9 11)/10 at eqn
    omega
  have _h9_0 : H 9 9=0 := by
    have eqn := tr.high 9 9 (by decide) (by decide)
    change H 9 9=(A 9 9+H 9 10)/10 at eqn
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

private theorem step_11_12_10
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 10 8=5)
    (_a1 : A 10 9=11)
    (_a2 : A 10 10=5)
    (_a3 : 17≤A 10 11)
    (_a4 : A 10 11≤18) :
    A 11 8=5 ∧ A 11 9=7 := by
  have _l8 : L 10 8=0 := tr.left_low 10 (by decide) (by decide)
  have _l9_0 : L 10 9=0 := by
    have eqn := tr.low 10 8 (by decide) (by decide)
    change L 10 9=(A 10 8+L 10 8)/10 at eqn
    omega
  have _tail_bit : H 10 12≤1 := tr.high_bits 10 12
  have _h11_0 : H 10 11=1 := by
    have eqn := tr.high 10 11 (by decide) (by decide)
    change H 10 11=(A 10 11+H 10 12)/10 at eqn
    omega
  have _h10_0 : H 10 10=0 := by
    have eqn := tr.high 10 10 (by decide) (by decide)
    change H 10 10=(A 10 10+H 10 11)/10 at eqn
    omega
  have _h9_0 : H 10 9=1 := by
    have eqn := tr.high 10 9 (by decide) (by decide)
    change H 10 9=(A 10 9+H 10 10)/10 at eqn
    omega
  have _h8_0 : H 10 8=0 := by
    have eqn := tr.high 10 8 (by decide) (by decide)
    change H 10 8=(A 10 8+H 10 9)/10 at eqn
    omega
  have _bulk : A 10 7=0 := tr.even_bulk 10 (by omega)
  have eq8 := tr.step 10 (by decide) (by decide) 8 (by decide) (by decide)
  change A 11 8=(A 10 8+L 10 8)%10+(A 10 7+H 10 8)%10 at eq8
  have eq9 := tr.step 10 (by decide) (by decide) 9 (by decide) (by decide)
  change A 11 9=(A 10 9+L 10 9)%10+(A 10 8+H 10 9)%10 at eq9
  omega

private theorem step_13_14_8
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 8 8=13)
    (_a1 : A 8 9=14)
    (_a2 : A 8 10=18)
    (_a3 : A 8 11=18) :
    A 9 8=4 ∧ A 9 9=9 ∧ A 9 10=14 ∧ A 9 11=18 := by
  have _l8 : L 8 8=0 := tr.left_low 8 (by decide) (by decide)
  have _l9_0 : L 8 9=1 := by
    have eqn := tr.low 8 8 (by decide) (by decide)
    change L 8 9=(A 8 8+L 8 8)/10 at eqn
    omega
  have _l10_0 : L 8 10=1 := by
    have eqn := tr.low 8 9 (by decide) (by decide)
    change L 8 10=(A 8 9+L 8 9)/10 at eqn
    omega
  have _l11_0 : L 8 11=1 := by
    have eqn := tr.low 8 10 (by decide) (by decide)
    change L 8 11=(A 8 10+L 8 10)/10 at eqn
    omega
  have _tail_bit : H 8 12≤1 := tr.high_bits 8 12
  have _h11_0 : H 8 11=1 := by
    have eqn := tr.high 8 11 (by decide) (by decide)
    change H 8 11=(A 8 11+H 8 12)/10 at eqn
    omega
  have _h10_0 : H 8 10=1 := by
    have eqn := tr.high 8 10 (by decide) (by decide)
    change H 8 10=(A 8 10+H 8 11)/10 at eqn
    omega
  have _h9_0 : H 8 9=1 := by
    have eqn := tr.high 8 9 (by decide) (by decide)
    change H 8 9=(A 8 9+H 8 10)/10 at eqn
    omega
  have _h8_0 : H 8 8=1 := by
    have eqn := tr.high 8 8 (by decide) (by decide)
    change H 8 8=(A 8 8+H 8 9)/10 at eqn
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

private theorem step_13_14_9
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 9 8=4)
    (_a1 : A 9 9=9)
    (_a2 : A 9 10=14)
    (_a3 : A 9 11=18) :
    A 10 8=10 ∧ A 10 9=9 ∧ A 10 10=9 ∧ 17≤A 10 11 ∧ A 10 11≤18 := by
  have _l8 : L 9 8=1 := tr.left_low 9 (by decide) (by decide)
  have _l9_0 : L 9 9=0 := by
    have eqn := tr.low 9 8 (by decide) (by decide)
    change L 9 9=(A 9 8+L 9 8)/10 at eqn
    omega
  have _l10_0 : L 9 10=0 := by
    have eqn := tr.low 9 9 (by decide) (by decide)
    change L 9 10=(A 9 9+L 9 9)/10 at eqn
    omega
  have _l11_0 : L 9 11=1 := by
    have eqn := tr.low 9 10 (by decide) (by decide)
    change L 9 11=(A 9 10+L 9 10)/10 at eqn
    omega
  have _tail_bit : H 9 12≤1 := tr.high_bits 9 12
  have _h11_0 : H 9 11=1 := by
    have eqn := tr.high 9 11 (by decide) (by decide)
    change H 9 11=(A 9 11+H 9 12)/10 at eqn
    omega
  have _h10_0 : H 9 10=1 := by
    have eqn := tr.high 9 10 (by decide) (by decide)
    change H 9 10=(A 9 10+H 9 11)/10 at eqn
    omega
  have _h9_0 : H 9 9=1 := by
    have eqn := tr.high 9 9 (by decide) (by decide)
    change H 9 9=(A 9 9+H 9 10)/10 at eqn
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

private theorem step_13_14_10
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 10 8=10)
    (_a1 : A 10 9=9)
    (_a2 : A 10 10=9)
    (_a3 : 17≤A 10 11)
    (_a4 : A 10 11≤18) :
    A 11 8=1 ∧ A 11 9=1 ∧ A 11 10=0 ∧ 8≤A 11 11 ∧ A 11 11≤9 := by
  have _l8 : L 10 8=0 := tr.left_low 10 (by decide) (by decide)
  have _l9_0 : L 10 9=1 := by
    have eqn := tr.low 10 8 (by decide) (by decide)
    change L 10 9=(A 10 8+L 10 8)/10 at eqn
    omega
  have _l10_0 : L 10 10=1 := by
    have eqn := tr.low 10 9 (by decide) (by decide)
    change L 10 10=(A 10 9+L 10 9)/10 at eqn
    omega
  have _l11_0 : L 10 11=1 := by
    have eqn := tr.low 10 10 (by decide) (by decide)
    change L 10 11=(A 10 10+L 10 10)/10 at eqn
    omega
  have _tail_bit : H 10 12≤1 := tr.high_bits 10 12
  have _h11_0 : H 10 11=1 := by
    have eqn := tr.high 10 11 (by decide) (by decide)
    change H 10 11=(A 10 11+H 10 12)/10 at eqn
    omega
  have _h10_0 : H 10 10=1 := by
    have eqn := tr.high 10 10 (by decide) (by decide)
    change H 10 10=(A 10 10+H 10 11)/10 at eqn
    omega
  have _h9_0 : H 10 9=1 := by
    have eqn := tr.high 10 9 (by decide) (by decide)
    change H 10 9=(A 10 9+H 10 10)/10 at eqn
    omega
  have _h8_0 : H 10 8=1 := by
    have eqn := tr.high 10 8 (by decide) (by decide)
    change H 10 8=(A 10 8+H 10 9)/10 at eqn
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

private theorem step_13_14_11
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 11 8=1)
    (_a1 : A 11 9=1)
    (_a2 : A 11 10=0)
    (_a3 : 8≤A 11 11)
    (_a4 : A 11 11≤9) :
    A 12 8=3 ∧ A 12 9=2 ∧ 0≤A 12 10 ∧ A 12 10≤1 := by
  have _l8 : L 11 8=1 := tr.left_low 11 (by decide) (by decide)
  have _l9_0 : L 11 9=0 := by
    have eqn := tr.low 11 8 (by decide) (by decide)
    change L 11 9=(A 11 8+L 11 8)/10 at eqn
    omega
  have _l10_0 : L 11 10=0 := by
    have eqn := tr.low 11 9 (by decide) (by decide)
    change L 11 10=(A 11 9+L 11 9)/10 at eqn
    omega
  have _tail_bit : H 11 12≤1 := tr.high_bits 11 12
  have _h11_0 : 0≤H 11 11 := by
    have eqn := tr.high 11 11 (by decide) (by decide)
    change H 11 11=(A 11 11+H 11 12)/10 at eqn
    omega
  have _h11_1 : H 11 11≤1 := by
    have eqn := tr.high 11 11 (by decide) (by decide)
    change H 11 11=(A 11 11+H 11 12)/10 at eqn
    omega
  have _h10_0 : H 11 10=0 := by
    have eqn := tr.high 11 10 (by decide) (by decide)
    change H 11 10=(A 11 10+H 11 11)/10 at eqn
    omega
  have _h9_0 : H 11 9=0 := by
    have eqn := tr.high 11 9 (by decide) (by decide)
    change H 11 9=(A 11 9+H 11 10)/10 at eqn
    omega
  have eq8 := tr.step 11 (by decide) (by decide) 8 (by decide) (by decide)
  change A 12 8=(A 11 8+L 11 8)%10+(A 11 8+H 11 9)%10 at eq8
  have eq9 := tr.step 11 (by decide) (by decide) 9 (by decide) (by decide)
  change A 12 9=(A 11 9+L 11 9)%10+(A 11 9+H 11 10)%10 at eq9
  have eq10 := tr.step 11 (by decide) (by decide) 10 (by decide) (by decide)
  change A 12 10=(A 11 10+L 11 10)%10+(A 11 10+H 11 11)%10 at eq10
  omega

private theorem step_13_14_12
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 12 8=3)
    (_a1 : A 12 9=2)
    (_a2 : 0≤A 12 10)
    (_a3 : A 12 10≤1) :
    A 13 8=3 ∧ A 13 9=5 ∧ 2≤A 13 10 ∧ A 13 10≤3 := by
  have _l8 : L 12 8=0 := tr.left_low 12 (by decide) (by decide)
  have _l9_0 : L 12 9=0 := by
    have eqn := tr.low 12 8 (by decide) (by decide)
    change L 12 9=(A 12 8+L 12 8)/10 at eqn
    omega
  have _l10_0 : L 12 10=0 := by
    have eqn := tr.low 12 9 (by decide) (by decide)
    change L 12 10=(A 12 9+L 12 9)/10 at eqn
    omega
  have _tail_bit : H 12 11≤1 := tr.high_bits 12 11
  have _h10_0 : H 12 10=0 := by
    have eqn := tr.high 12 10 (by decide) (by decide)
    change H 12 10=(A 12 10+H 12 11)/10 at eqn
    omega
  have _h9_0 : H 12 9=0 := by
    have eqn := tr.high 12 9 (by decide) (by decide)
    change H 12 9=(A 12 9+H 12 10)/10 at eqn
    omega
  have _h8_0 : H 12 8=0 := by
    have eqn := tr.high 12 8 (by decide) (by decide)
    change H 12 8=(A 12 8+H 12 9)/10 at eqn
    omega
  have _bulk : A 12 7=0 := tr.even_bulk 12 (by omega)
  have eq8 := tr.step 12 (by decide) (by decide) 8 (by decide) (by decide)
  change A 13 8=(A 12 8+L 12 8)%10+(A 12 7+H 12 8)%10 at eq8
  have eq9 := tr.step 12 (by decide) (by decide) 9 (by decide) (by decide)
  change A 13 9=(A 12 9+L 12 9)%10+(A 12 8+H 12 9)%10 at eq9
  have eq10 := tr.step 12 (by decide) (by decide) 10 (by decide) (by decide)
  change A 13 10=(A 12 10+L 12 10)%10+(A 12 9+H 12 10)%10 at eq10
  omega

private theorem step_13_14_13
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 13 8=3)
    (_a1 : A 13 9=5)
    (_a2 : 2≤A 13 10)
    (_a3 : A 13 10≤3) :
    A 14 8=7 ∧ A 14 9=10 ∧ 4≤A 14 10 ∧ A 14 10≤7 := by
  have _l8 : L 13 8=1 := tr.left_low 13 (by decide) (by decide)
  have _l9_0 : L 13 9=0 := by
    have eqn := tr.low 13 8 (by decide) (by decide)
    change L 13 9=(A 13 8+L 13 8)/10 at eqn
    omega
  have _l10_0 : L 13 10=0 := by
    have eqn := tr.low 13 9 (by decide) (by decide)
    change L 13 10=(A 13 9+L 13 9)/10 at eqn
    omega
  have _tail_bit : H 13 11≤1 := tr.high_bits 13 11
  have _h10_0 : H 13 10=0 := by
    have eqn := tr.high 13 10 (by decide) (by decide)
    change H 13 10=(A 13 10+H 13 11)/10 at eqn
    omega
  have _h9_0 : H 13 9=0 := by
    have eqn := tr.high 13 9 (by decide) (by decide)
    change H 13 9=(A 13 9+H 13 10)/10 at eqn
    omega
  have eq8 := tr.step 13 (by decide) (by decide) 8 (by decide) (by decide)
  change A 14 8=(A 13 8+L 13 8)%10+(A 13 8+H 13 9)%10 at eq8
  have eq9 := tr.step 13 (by decide) (by decide) 9 (by decide) (by decide)
  change A 14 9=(A 13 9+L 13 9)%10+(A 13 9+H 13 10)%10 at eq9
  have eq10 := tr.step 13 (by decide) (by decide) 10 (by decide) (by decide)
  change A 14 10=(A 13 10+L 13 10)%10+(A 13 10+H 13 11)%10 at eq10
  omega

private theorem step_13_14_14
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (_a0 : A 14 8=7)
    (_a1 : A 14 9=10)
    (_a2 : 4≤A 14 10)
    (_a3 : A 14 10≤7) :
    A 15 8=7 ∧ A 15 9=8 := by
  have _l8 : L 14 8=0 := tr.left_low 14 (by decide) (by decide)
  have _l9_0 : L 14 9=0 := by
    have eqn := tr.low 14 8 (by decide) (by decide)
    change L 14 9=(A 14 8+L 14 8)/10 at eqn
    omega
  have _tail_bit : H 14 11≤1 := tr.high_bits 14 11
  have _h10_0 : H 14 10=0 := by
    have eqn := tr.high 14 10 (by decide) (by decide)
    change H 14 10=(A 14 10+H 14 11)/10 at eqn
    omega
  have _h9_0 : H 14 9=1 := by
    have eqn := tr.high 14 9 (by decide) (by decide)
    change H 14 9=(A 14 9+H 14 10)/10 at eqn
    omega
  have _h8_0 : H 14 8=0 := by
    have eqn := tr.high 14 8 (by decide) (by decide)
    change H 14 8=(A 14 8+H 14 9)/10 at eqn
    omega
  have _bulk : A 14 7=0 := tr.even_bulk 14 (by omega)
  have eq8 := tr.step 14 (by decide) (by decide) 8 (by decide) (by decide)
  change A 15 8=(A 14 8+L 14 8)%10+(A 14 7+H 14 8)%10 at eq8
  have eq9 := tr.step 14 (by decide) (by decide) 9 (by decide) (by decide)
  change A 15 9=(A 14 9+L 14 9)%10+(A 14 8+H 14 9)%10 at eq9
  omega

private theorem prefix_3_4_port_zero
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (a : A 8 8=3) (b : A 8 9=4)
    (c : A 8 10=18) (d : A 8 11=18) :
    H 15 9=0 := by
  have row9 := step_3_4_8 A L H tr a b c d
  rcases row9 with ⟨r9_0,r9_1,r9_2,r9_3⟩
  have row10 := step_3_4_9 A L H tr r9_0 r9_1 r9_2 r9_3
  rcases row10 with ⟨r10_0,r10_1,r10_2,r10_3,r10_4⟩
  have row11 := step_3_4_10 A L H tr r10_0 r10_1 r10_2 r10_3 r10_4
  rcases row11 with ⟨r11_0,r11_1,r11_2,r11_3,r11_4⟩
  have row12 := step_3_4_11 A L H tr r11_0 r11_1 r11_2 r11_3 r11_4
  rcases row12 with ⟨r12_0,r12_1,r12_2⟩
  have row13 := step_3_4_12 A L H tr r12_0 r12_1 r12_2
  rcases row13 with ⟨r13_0,r13_1,r13_2⟩
  have row14 := step_3_4_13 A L H tr r13_0 r13_1 r13_2
  rcases row14 with ⟨r14_0,r14_1,r14_2,r14_3⟩
  have row15 := step_3_4_14 A L H tr r14_0 r14_1 r14_2 r14_3
  rcases row15 with ⟨r15_0,r15_1⟩
  have zero : H 15 9=0 := by
    have eqn := tr.high 15 9 (by decide) (by decide)
    change H 15 9=(A 15 9+H 15 10)/10 at eqn
    have bit := tr.high_bits 15 10
    omega
  exact zero

private theorem prefix_3_10_port_zero
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (a : A 8 8=3) (b : A 8 9=10)
    (c : A 8 10=18) (d : A 8 11=18) :
    H 15 9=0 := by
  have row9 := step_3_10_8 A L H tr a b c d
  rcases row9 with ⟨r9_0,r9_1,r9_2,r9_3⟩
  have row10 := step_3_10_9 A L H tr r9_0 r9_1 r9_2 r9_3
  rcases row10 with ⟨r10_0,r10_1,r10_2,r10_3,r10_4⟩
  have row11 := step_3_10_10 A L H tr r10_0 r10_1 r10_2 r10_3 r10_4
  rcases row11 with ⟨r11_0,r11_1,r11_2,r11_3,r11_4⟩
  have row12 := step_3_10_11 A L H tr r11_0 r11_1 r11_2 r11_3 r11_4
  rcases row12 with ⟨r12_0,r12_1,r12_2,r12_3⟩
  have row13 := step_3_10_12 A L H tr r12_0 r12_1 r12_2 r12_3
  rcases row13 with ⟨r13_0,r13_1,r13_2,r13_3⟩
  have row14 := step_3_10_13 A L H tr r13_0 r13_1 r13_2 r13_3
  rcases row14 with ⟨r14_0,r14_1,r14_2,r14_3⟩
  have row15 := step_3_10_14 A L H tr r14_0 r14_1 r14_2 r14_3
  rcases row15 with ⟨r15_0,r15_1,r15_2,r15_3⟩
  have h10 : H 15 10=0 := by
    have eqn := tr.high 15 10 (by decide) (by decide)
    change H 15 10=(A 15 10+H 15 11)/10 at eqn
    have bit := tr.high_bits 15 11
    omega
  have eqn := tr.high 15 9 (by decide) (by decide)
  change H 15 9=(A 15 9+H 15 10)/10 at eqn
  omega

private theorem prefix_3_12_port_zero
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (a : A 8 8=3) (b : A 8 9=12)
    (c : A 8 10=18) (d : A 8 11=18) :
    H 15 9=0 := by
  have row9 := step_3_12_8 A L H tr a b c d
  rcases row9 with ⟨r9_0,r9_1,r9_2,r9_3⟩
  have row10 := step_3_12_9 A L H tr r9_0 r9_1 r9_2 r9_3
  rcases row10 with ⟨r10_0,r10_1,r10_2,r10_3,r10_4⟩
  have row11 := step_3_12_10 A L H tr r10_0 r10_1 r10_2 r10_3 r10_4
  rcases row11 with ⟨r11_0,r11_1,r11_2,r11_3,r11_4⟩
  have row12 := step_3_12_11 A L H tr r11_0 r11_1 r11_2 r11_3 r11_4
  rcases row12 with ⟨r12_0,r12_1,r12_2⟩
  have row13 := step_3_12_12 A L H tr r12_0 r12_1 r12_2
  rcases row13 with ⟨r13_0,r13_1,r13_2⟩
  have row14 := step_3_12_13 A L H tr r13_0 r13_1 r13_2
  rcases row14 with ⟨r14_0,r14_1,r14_2,r14_3⟩
  have row15 := step_3_12_14 A L H tr r14_0 r14_1 r14_2 r14_3
  rcases row15 with ⟨r15_0,r15_1⟩
  have zero : H 15 9=0 := by
    have eqn := tr.high 15 9 (by decide) (by decide)
    change H 15 9=(A 15 9+H 15 10)/10 at eqn
    have bit := tr.high_bits 15 10
    omega
  exact zero

private theorem prefix_5_6_port_zero
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (a : A 8 8=5) (b : A 8 9=6)
    (c : A 8 10=18) (d : A 8 11=18) :
    H 15 9=0 := by
  have row9 := step_5_6_8 A L H tr a b c d
  rcases row9 with ⟨r9_0,r9_1,r9_2,r9_3⟩
  have row10 := step_5_6_9 A L H tr r9_0 r9_1 r9_2 r9_3
  rcases row10 with ⟨r10_0,r10_1,r10_2,r10_3,r10_4⟩
  have row11 := step_5_6_10 A L H tr r10_0 r10_1 r10_2 r10_3 r10_4
  rcases row11 with ⟨r11_0,r11_1,r11_2,r11_3,r11_4⟩
  have row12 := step_5_6_11 A L H tr r11_0 r11_1 r11_2 r11_3 r11_4
  rcases row12 with ⟨r12_0,r12_1,r12_2⟩
  have row13 := step_5_6_12 A L H tr r12_0 r12_1 r12_2
  rcases row13 with ⟨r13_0,r13_1,r13_2⟩
  have row14 := step_5_6_13 A L H tr r13_0 r13_1 r13_2
  rcases row14 with ⟨r14_0,r14_1,r14_2,r14_3⟩
  have row15 := step_5_6_14 A L H tr r14_0 r14_1 r14_2 r14_3
  rcases row15 with ⟨r15_0,r15_1⟩
  have zero : H 15 9=0 := by
    have eqn := tr.high 15 9 (by decide) (by decide)
    change H 15 9=(A 15 9+H 15 10)/10 at eqn
    have bit := tr.high_bits 15 10
    omega
  exact zero

private theorem prefix_5_12_port_zero
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (a : A 8 8=5) (b : A 8 9=12)
    (c : A 8 10=18) (d : A 8 11=18) :
    A 9 8=5 ∧ H 9 9=0 := by
  have row9 := step_5_12_8 A L H tr a b c d
  rcases row9 with ⟨r9_0,r9_1⟩
  have zero : H 9 9=0 := by
    have eqn := tr.high 9 9 (by decide) (by decide)
    change H 9 9=(A 9 9+H 9 10)/10 at eqn
    have bit := tr.high_bits 9 10
    omega
  exact ⟨r9_0,zero⟩

private theorem prefix_11_12_port_zero
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (a : A 8 8=11) (b : A 8 9=12)
    (c : A 8 10=18) (d : A 8 11=18) :
    A 11 8=5 ∧ H 11 9=0 := by
  have row9 := step_11_12_8 A L H tr a b c d
  rcases row9 with ⟨r9_0,r9_1,r9_2,r9_3⟩
  have row10 := step_11_12_9 A L H tr r9_0 r9_1 r9_2 r9_3
  rcases row10 with ⟨r10_0,r10_1,r10_2,r10_3,r10_4⟩
  have row11 := step_11_12_10 A L H tr r10_0 r10_1 r10_2 r10_3 r10_4
  rcases row11 with ⟨r11_0,r11_1⟩
  have zero : H 11 9=0 := by
    have eqn := tr.high 11 9 (by decide) (by decide)
    change H 11 9=(A 11 9+H 11 10)/10 at eqn
    have bit := tr.high_bits 11 10
    omega
  exact ⟨r11_0,zero⟩

private theorem prefix_13_14_port_zero
    (A L H : Nat → Nat → Nat) (tr : PrefixTrace A L H)
    (a : A 8 8=13) (b : A 8 9=14)
    (c : A 8 10=18) (d : A 8 11=18) :
    H 15 9=0 := by
  have row9 := step_13_14_8 A L H tr a b c d
  rcases row9 with ⟨r9_0,r9_1,r9_2,r9_3⟩
  have row10 := step_13_14_9 A L H tr r9_0 r9_1 r9_2 r9_3
  rcases row10 with ⟨r10_0,r10_1,r10_2,r10_3,r10_4⟩
  have row11 := step_13_14_10 A L H tr r10_0 r10_1 r10_2 r10_3 r10_4
  rcases row11 with ⟨r11_0,r11_1,r11_2,r11_3,r11_4⟩
  have row12 := step_13_14_11 A L H tr r11_0 r11_1 r11_2 r11_3 r11_4
  rcases row12 with ⟨r12_0,r12_1,r12_2,r12_3⟩
  have row13 := step_13_14_12 A L H tr r12_0 r12_1 r12_2 r12_3
  rcases row13 with ⟨r13_0,r13_1,r13_2,r13_3⟩
  have row14 := step_13_14_13 A L H tr r13_0 r13_1 r13_2 r13_3
  rcases row14 with ⟨r14_0,r14_1,r14_2,r14_3⟩
  have row15 := step_13_14_14 A L H tr r14_0 r14_1 r14_2 r14_3
  rcases row15 with ⟨r15_0,r15_1⟩
  have zero : H 15 9=0 := by
    have eqn := tr.high 15 9 (by decide) (by decide)
    change H 15 9=(A 15 9+H 15 10)/10 at eqn
    have bit := tr.high_bits 15 10
    omega
  exact zero

theorem returning_phase_eight_seven_prefix_classes_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (hprefix :
      (cell (fullRow k R 8) 8=3 ∧
        (cell (fullRow k R 8) 9=4 ∨ cell (fullRow k R 8) 9=10 ∨
         cell (fullRow k R 8) 9=12)) ∨
      (cell (fullRow k R 8) 8=5 ∧
        (cell (fullRow k R 8) 9=6 ∨ cell (fullRow k R 8) 9=12)) ∨
      (cell (fullRow k R 8) 8=11 ∧ cell (fullRow k R 8) 9=12) ∨
      (cell (fullRow k R 8) 8=13 ∧ cell (fullRow k R 8) 9=14))
    (hfirst : cell (fullRow k R 8) 10=18)
    (hsecond : cell (fullRow k R 8) 11=18) : False := by
  have tr := actual_prefix_trace k R hk h hw
  have crop := returning_first_cap_before_crop_profile k R hk h (by omega)
  have final_high := crop.2.1
  rcases hprefix with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · rcases b with b | b | b
    · have zero := prefix_3_4_port_zero _ _ _ tr a b hfirst hsecond
      omega
    · have zero := prefix_3_10_port_zero _ _ _ tr a b hfirst hsecond
      omega
    · have zero := prefix_3_12_port_zero _ _ _ tr a b hfirst hsecond
      omega
  · rcases b with b | b
    · have zero := prefix_5_6_port_zero _ _ _ tr a b hfirst hsecond
      omega
    · have port := prefix_5_12_port_zero _ _ _ tr a b hfirst hsecond
      have range := returning_phase_eight_first_cap_range k R hk h (by omega)
      rcases range.2 with small | large
      · omega
      · omega
  · have port := prefix_11_12_port_zero _ _ _ tr a b hfirst hsecond
    rcases crop.2.2.2.2.2 with one | three | five | seven
    all_goals omega
  · have zero := prefix_13_14_port_zero _ _ _ tr a b hfirst hsecond
    omega

#print axioms returning_phase_eight_seven_prefix_classes_impossible
end NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
