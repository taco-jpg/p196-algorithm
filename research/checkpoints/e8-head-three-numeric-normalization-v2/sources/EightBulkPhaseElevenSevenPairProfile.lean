import P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
import P196.NeutralNineCap.EightBulkLateFirstCycleProfile

/-!
SOURCE ONLY, UNCOMPILED.
A phase-eleven first coefficient seven fixes the same actual odd ports
at clocks eleven and thirteen. The existing late-cycle scalar fibers
then pull the crop-fifteen second-cell profile backward.
No interval, margin, chosen carry, or returning row is introduced.
-/
namespace NeutralNineCap.EightBulkPhaseElevenSevenPairProfile

open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkLeftBoundaryCropClock
open NeutralNineCap.EightBulkLateFirstCycleProfile

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingElevenSevenTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.PrefixTrace))
macro "existingElevenSevenActualTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.actual_prefix_trace))
macro "existingElevenSevenEvenBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLateFirstCycleProfile
    `NeutralNineCap.EightBulkLateFirstCycleProfile.even_late_bound))
macro "existingElevenSevenEvenTwelve" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLateFirstCycleProfile
    `NeutralNineCap.EightBulkLateFirstCycleProfile.even_twelve_fiber))
macro "existingElevenSevenBackward" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLateFirstCycleProfile
    `NeutralNineCap.EightBulkLateFirstCycleProfile.backward_late_pair))
macro "existingElevenSevenOddFiber" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLateFirstCycleProfile
    `NeutralNineCap.EightBulkLateFirstCycleProfile.odd_five_fourteen_fiber))

private theorem even_second_expression
    (A L H : Nat → Nat → Nat) (tr : existingElevenSevenTrace A L H)
    (u : Nat) (hu : u=12 ∨ u=14) (ha : A u 8=16) :
    A (u+1) 9=(A u 9+1)%10+(16+(A u 9+H u 10)/10)%10 := by
  have even : u%2=0 := by rcases hu with rfl | rfl <;> decide
  have low8 := tr.left_low u (by omega) (by omega)
  rw [even] at low8
  have low9 : L u 9=1 := by
    have step := tr.low u 8 (by decide) (by decide)
    rw [ha,low8] at step
    exact step
  have edge := tr.step u (by omega) (by omega) 9 (by decide) (by decide)
  simp only [even,ite_true] at edge
  change A (u+1) 9=(A u 9+L u 9)%10+(A u 8+H u 9)%10 at edge
  rw [ha,low9,tr.high u 9 (by decide) (by decide)] at edge
  exact edge

private theorem odd_second_expression
    (A L H : Nat → Nat → Nat) (tr : existingElevenSevenTrace A L H)
    (u : Nat) (hu : u=11 ∨ u=13) (ha : A u 8=7) :
    A (u+1) 9=A u 9%10+(A u 9+H u 10)%10 := by
  have odd : u%2=1 := by rcases hu with rfl | rfl <;> decide
  have not_even : ¬u%2=0 := by omega
  have low8 := tr.left_low u (by omega) (by omega)
  rw [odd] at low8
  have low9 : L u 9=0 := by
    have step := tr.low u 8 (by decide) (by decide)
    rw [ha,low8] at step
    exact step
  have edge := tr.step u (by omega) (by omega) 9 (by decide) (by decide)
  simp only [not_even,ite_false] at edge
  change A (u+1) 9=(A u 9+L u 9)%10+(A u 9+H u 10)%10 at edge
  rw [low9,Nat.add_zero] at edge
  exact edge

theorem returning_phase_eleven_seven_second_correlated_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (ha : cell (fullRow k R 11) 8=7) :
    ((cell (fullRow k R 11) 9=12 ∧
        highAt (fullRow k R 11) (rightFrameAt 11).highIn 10=1) ∨
     (cell (fullRow k R 11) 9=17 ∧
        highAt (fullRow k R 11) (rightFrameAt 11).highIn 10=0)) ∧
      cell (fullRow k R 13) 9=12 ∧
      highAt (fullRow k R 13) (rightFrameAt 13).highIn 10=1 ∧
      cell (fullRow k R 14) 9=5 ∧
      cell (fullRow k R 15) 9=12 ∧
      highAt (fullRow k R 15) (rightFrameAt 15).highIn 10=1 := by
  let A := fun u j => cell (fullRow k R u) j
  let L := fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j
  let H := fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j
  have tr : existingElevenSevenTrace A L H :=
    existingElevenSevenActualTrace k R hk h hw
  have bound (u j : Nat) : A u j≤18 :=
    existingLateCycleCellBound (fullRow k R u)
      (existingLocalColumnEdge k R hk h u).1 j
  have crop := returning_first_cap_before_crop_profile k R hk h (by omega)
  change A 11 8=7 at ha
  have port11 : H 11 9=1 := by
    rcases crop.2.2.2.2.2 with one | three | five | seven <;> omega
  have first12 : A 12 8=16 := by
    have low8 := tr.left_low 11 (by decide) (by decide)
    have edge := tr.step 11 (by decide) (by decide) 8 (by decide) (by decide)
    change A 12 8=(A 11 8+L 11 8)%10+(A 11 8+H 11 9)%10 at edge
    rw [ha,low8,port11] at edge
    exact edge
  have first13 : A 13 8=7 := by
    have bit := tr.high_bits 12 9
    have high8 : H 12 8=1 := by
      have step := tr.high 12 8 (by decide) (by decide)
      change H 12 8=(A 12 8+H 12 9)/10 at step
      omega
    have low8 := tr.left_low 12 (by decide) (by decide)
    have bulk := tr.even_bulk 12 (by omega)
    have edge := tr.step 12 (by decide) (by decide) 8 (by decide) (by decide)
    change A 13 8=(A 12 8+L 12 8)%10+(A 12 7+H 12 8)%10 at edge
    rw [first12,low8,bulk,high8] at edge
    exact edge
  have port13 : H 13 9=1 := by
    rcases crop.2.2.2.1 with three | seven <;> omega
  have first14 : A 14 8=16 := by
    have low8 := tr.left_low 13 (by decide) (by decide)
    have edge := tr.step 13 (by decide) (by decide) 8 (by decide) (by decide)
    change A 14 8=(A 13 8+L 13 8)%10+(A 13 8+H 13 9)%10 at edge
    rw [first13,low8,port13] at edge
    exact edge
  have even14 := even_second_expression A L H tr 14 (by omega) first14
  have late := returning_phase_fifteen_second_cap_correlated_profile
    k R hk h (by omega)
  change (A 15 9=12 ∧ H 15 10=1) ∨
    (A 15 9=17 ∧ H 15 10=0) at late
  have bound15 := existingElevenSevenEvenBound
    (A 14 9) (H 14 10) (bound 14 9) (tr.high_bits 14 10)
  have pair15 : A 15 9=12 ∧ H 15 10=1 := by
    rcases late with twelve | seventeen
    · exact twelve
    · omega
  have fiber14 : A 14 9=5 ∨ A 14 9=14 :=
    existingElevenSevenEvenTwelve (A 14 9) (H 14 10)
      (bound 14 9) (tr.high_bits 14 10) (by rw [← even14]; exact pair15.1)
  have even12 := even_second_expression A L H tr 12 (by omega) first12
  have odd13 := odd_second_expression A L H tr 13 (by omega) first13
  have quotient13 : (A 13 9+H 13 10)/10=1 := by
    rw [← tr.high 13 9 (by decide) (by decide)]
    exact port13
  have backward := existingElevenSevenBackward
    (A 12 9) (A 13 9) (A 14 9) (H 12 10) (H 13 10)
    (bound 12 9) (tr.high_bits 12 10) (tr.high_bits 13 10)
    even12 quotient13 odd13 fiber14
  have odd11 := odd_second_expression A L H tr 11 (by omega) ha
  have quotient11 : (A 11 9+H 11 10)/10=1 := by
    rw [← tr.high 11 9 (by decide) (by decide)]
    exact port11
  have pair11 := existingElevenSevenOddFiber
    (A 11 9) (H 11 10) (A 12 9)
    (bound 11 9) (tr.high_bits 11 10) quotient11 odd11 backward.1
  exact ⟨pair11,backward.2.1,backward.2.2.1,backward.2.2.2,pair15⟩

#print axioms returning_phase_eleven_seven_second_correlated_profile
end NeutralNineCap.EightBulkPhaseElevenSevenPairProfile
