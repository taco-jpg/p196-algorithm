import P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
import P196.NeutralNineCap.EightBulkLateFirstCycleProfile

/-!
SOURCE ONLY, UNCOMPILED.
Two actual phase-eight prefixes are followed through the same uncropped
clocks8 through14. Their phase-fifteen second cells are ten or eleven,
incompatible with the general crop22-to-crop15 correlated profile.
Every omitted reverse bit belongs to the same row. Width four permits
current index eleven and terminal successor scan twelve.
No interval occurrence or returning row is constructed.
-/
namespace NeutralNineCap.EightBulkThreeFourLatePrefixExclusion

open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkLateFirstCycleProfile

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingThreeFourLateTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.PrefixTrace))
macro "existingThreeFourLateActualTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.actual_prefix_trace))

private theorem three_four_ten_8
    (A L H : Nat → Nat → Nat) (tr : existingThreeFourLateTrace A L H)
    (_a0 : A 8 8=3) (_a1 : A 8 9=4)
    (_a2 : A 8 10=10)
    (_a3lo : 18≤A 8 11) (_a3hi : A 8 11≤18) :
    A 9 8=3 ∧ A 9 9=7 ∧ A 9 10=5 ∧
      10≤A 9 11 ∧ A 9 11≤10 := by
  have _l8 : L 8 8=0 := tr.left_low 8 (by decide) (by decide)
  have _l9 : L 8 9=0 := by
    have eqn := tr.low 8 8 (by decide) (by decide)
    omega
  have _l10 : L 8 10=0 := by
    have eqn := tr.low 8 9 (by decide) (by decide)
    omega
  have _l11 : L 8 11=1 := by
    have eqn := tr.low 8 10 (by decide) (by decide)
    omega
  have _tail : H 8 12≤1 := tr.high_bits 8 12
  have _h11 : H 8 11=1 := by
    have eqn := tr.high 8 11 (by decide) (by decide)
    omega
  have _h10 : H 8 10=1 := by
    have eqn := tr.high 8 10 (by decide) (by decide)
    omega
  have _h9 : H 8 9=0 := by
    have eqn := tr.high 8 9 (by decide) (by decide)
    omega
  have _h8 : H 8 8=0 := by
    have eqn := tr.high 8 8 (by decide) (by decide)
    omega
  have _bulk : A 8 7=0 := tr.even_bulk 8 (by omega)
  have eq8 := tr.step 8 (by decide) (by decide) 8 (by decide) (by decide)
  change A 9 8=(A 8 8+L 8 8)%10+
    (A 8 7+H 8 8)%10 at eq8
  have eq9 := tr.step 8 (by decide) (by decide) 9 (by decide) (by decide)
  change A 9 9=(A 8 9+L 8 9)%10+
    (A 8 8+H 8 9)%10 at eq9
  have eq10 := tr.step 8 (by decide) (by decide) 10 (by decide) (by decide)
  change A 9 10=(A 8 10+L 8 10)%10+
    (A 8 9+H 8 10)%10 at eq10
  have eq11 := tr.step 8 (by decide) (by decide) 11 (by decide) (by decide)
  change A 9 11=(A 8 11+L 8 11)%10+
    (A 8 10+H 8 11)%10 at eq11
  omega

private theorem three_four_ten_9
    (A L H : Nat → Nat → Nat) (tr : existingThreeFourLateTrace A L H)
    (_a0 : A 9 8=3) (_a1 : A 9 9=7)
    (_a2 : A 9 10=5)
    (_a3lo : 10≤A 9 11) (_a3hi : A 9 11≤10) :
    A 10 8=7 ∧ A 10 9=14 ∧ A 10 10=11 ∧
      0≤A 10 11 ∧ A 10 11≤1 := by
  have _l8 : L 9 8=1 := tr.left_low 9 (by decide) (by decide)
  have _l9 : L 9 9=0 := by
    have eqn := tr.low 9 8 (by decide) (by decide)
    omega
  have _l10 : L 9 10=0 := by
    have eqn := tr.low 9 9 (by decide) (by decide)
    omega
  have _l11 : L 9 11=0 := by
    have eqn := tr.low 9 10 (by decide) (by decide)
    omega
  have _tail : H 9 12≤1 := tr.high_bits 9 12
  have _h11 : H 9 11=1 := by
    have eqn := tr.high 9 11 (by decide) (by decide)
    omega
  have _h10 : H 9 10=0 := by
    have eqn := tr.high 9 10 (by decide) (by decide)
    omega
  have _h9 : H 9 9=0 := by
    have eqn := tr.high 9 9 (by decide) (by decide)
    omega
  have eq8 := tr.step 9 (by decide) (by decide) 8 (by decide) (by decide)
  change A 10 8=(A 9 8+L 9 8)%10+
    (A 9 8+H 9 9)%10 at eq8
  have eq9 := tr.step 9 (by decide) (by decide) 9 (by decide) (by decide)
  change A 10 9=(A 9 9+L 9 9)%10+
    (A 9 9+H 9 10)%10 at eq9
  have eq10 := tr.step 9 (by decide) (by decide) 10 (by decide) (by decide)
  change A 10 10=(A 9 10+L 9 10)%10+
    (A 9 10+H 9 11)%10 at eq10
  have eq11 := tr.step 9 (by decide) (by decide) 11 (by decide) (by decide)
  change A 10 11=(A 9 11+L 9 11)%10+
    (A 9 11+H 9 12)%10 at eq11
  omega

private theorem three_four_ten_10
    (A L H : Nat → Nat → Nat) (tr : existingThreeFourLateTrace A L H)
    (_a0 : A 10 8=7) (_a1 : A 10 9=14)
    (_a2 : A 10 10=11)
    (_a3lo : 0≤A 10 11) (_a3hi : A 10 11≤1) :
    A 11 8=7 ∧ A 11 9=12 ∧ A 11 10=7 ∧
      2≤A 11 11 ∧ A 11 11≤3 := by
  have _l8 : L 10 8=0 := tr.left_low 10 (by decide) (by decide)
  have _l9 : L 10 9=0 := by
    have eqn := tr.low 10 8 (by decide) (by decide)
    omega
  have _l10 : L 10 10=1 := by
    have eqn := tr.low 10 9 (by decide) (by decide)
    omega
  have _l11 : L 10 11=1 := by
    have eqn := tr.low 10 10 (by decide) (by decide)
    omega
  have _tail : H 10 12≤1 := tr.high_bits 10 12
  have _h11 : H 10 11=0 := by
    have eqn := tr.high 10 11 (by decide) (by decide)
    omega
  have _h10 : H 10 10=1 := by
    have eqn := tr.high 10 10 (by decide) (by decide)
    omega
  have _h9 : H 10 9=1 := by
    have eqn := tr.high 10 9 (by decide) (by decide)
    omega
  have _h8 : H 10 8=0 := by
    have eqn := tr.high 10 8 (by decide) (by decide)
    omega
  have _bulk : A 10 7=0 := tr.even_bulk 10 (by omega)
  have eq8 := tr.step 10 (by decide) (by decide) 8 (by decide) (by decide)
  change A 11 8=(A 10 8+L 10 8)%10+
    (A 10 7+H 10 8)%10 at eq8
  have eq9 := tr.step 10 (by decide) (by decide) 9 (by decide) (by decide)
  change A 11 9=(A 10 9+L 10 9)%10+
    (A 10 8+H 10 9)%10 at eq9
  have eq10 := tr.step 10 (by decide) (by decide) 10 (by decide) (by decide)
  change A 11 10=(A 10 10+L 10 10)%10+
    (A 10 9+H 10 10)%10 at eq10
  have eq11 := tr.step 10 (by decide) (by decide) 11 (by decide) (by decide)
  change A 11 11=(A 10 11+L 10 11)%10+
    (A 10 10+H 10 11)%10 at eq11
  omega

private theorem three_four_ten_11
    (A L H : Nat → Nat → Nat) (tr : existingThreeFourLateTrace A L H)
    (_a0 : A 11 8=7) (_a1 : A 11 9=12)
    (_a2 : A 11 10=7)
    (_a3lo : 2≤A 11 11) (_a3hi : A 11 11≤3) :
    A 12 8=16 ∧ A 12 9=4 ∧ A 12 10=15 ∧
      4≤A 12 11 ∧ A 12 11≤7 := by
  have _l8 : L 11 8=1 := tr.left_low 11 (by decide) (by decide)
  have _l9 : L 11 9=0 := by
    have eqn := tr.low 11 8 (by decide) (by decide)
    omega
  have _l10 : L 11 10=1 := by
    have eqn := tr.low 11 9 (by decide) (by decide)
    omega
  have _l11 : L 11 11=0 := by
    have eqn := tr.low 11 10 (by decide) (by decide)
    omega
  have _tail : H 11 12≤1 := tr.high_bits 11 12
  have _h11 : H 11 11=0 := by
    have eqn := tr.high 11 11 (by decide) (by decide)
    omega
  have _h10 : H 11 10=0 := by
    have eqn := tr.high 11 10 (by decide) (by decide)
    omega
  have _h9 : H 11 9=1 := by
    have eqn := tr.high 11 9 (by decide) (by decide)
    omega
  have eq8 := tr.step 11 (by decide) (by decide) 8 (by decide) (by decide)
  change A 12 8=(A 11 8+L 11 8)%10+
    (A 11 8+H 11 9)%10 at eq8
  have eq9 := tr.step 11 (by decide) (by decide) 9 (by decide) (by decide)
  change A 12 9=(A 11 9+L 11 9)%10+
    (A 11 9+H 11 10)%10 at eq9
  have eq10 := tr.step 11 (by decide) (by decide) 10 (by decide) (by decide)
  change A 12 10=(A 11 10+L 11 10)%10+
    (A 11 10+H 11 11)%10 at eq10
  have eq11 := tr.step 11 (by decide) (by decide) 11 (by decide) (by decide)
  change A 12 11=(A 11 11+L 11 11)%10+
    (A 11 11+H 11 12)%10 at eq11
  omega

private theorem three_four_ten_12
    (A L H : Nat → Nat → Nat) (tr : existingThreeFourLateTrace A L H)
    (_a0 : A 12 8=16) (_a1 : A 12 9=4)
    (_a2 : A 12 10=15)
    (_a3lo : 4≤A 12 11) (_a3hi : A 12 11≤7) :
    A 13 8=7 ∧ A 13 9=11 ∧ A 13 10=10 ∧
      10≤A 13 11 ∧ A 13 11≤13 := by
  have _l8 : L 12 8=0 := tr.left_low 12 (by decide) (by decide)
  have _l9 : L 12 9=1 := by
    have eqn := tr.low 12 8 (by decide) (by decide)
    omega
  have _l10 : L 12 10=0 := by
    have eqn := tr.low 12 9 (by decide) (by decide)
    omega
  have _l11 : L 12 11=1 := by
    have eqn := tr.low 12 10 (by decide) (by decide)
    omega
  have _tail : H 12 12≤1 := tr.high_bits 12 12
  have _h11 : H 12 11=0 := by
    have eqn := tr.high 12 11 (by decide) (by decide)
    omega
  have _h10 : H 12 10=1 := by
    have eqn := tr.high 12 10 (by decide) (by decide)
    omega
  have _h9 : H 12 9=0 := by
    have eqn := tr.high 12 9 (by decide) (by decide)
    omega
  have _h8 : H 12 8=1 := by
    have eqn := tr.high 12 8 (by decide) (by decide)
    omega
  have _bulk : A 12 7=0 := tr.even_bulk 12 (by omega)
  have eq8 := tr.step 12 (by decide) (by decide) 8 (by decide) (by decide)
  change A 13 8=(A 12 8+L 12 8)%10+
    (A 12 7+H 12 8)%10 at eq8
  have eq9 := tr.step 12 (by decide) (by decide) 9 (by decide) (by decide)
  change A 13 9=(A 12 9+L 12 9)%10+
    (A 12 8+H 12 9)%10 at eq9
  have eq10 := tr.step 12 (by decide) (by decide) 10 (by decide) (by decide)
  change A 13 10=(A 12 10+L 12 10)%10+
    (A 12 9+H 12 10)%10 at eq10
  have eq11 := tr.step 12 (by decide) (by decide) 11 (by decide) (by decide)
  change A 13 11=(A 12 11+L 12 11)%10+
    (A 12 10+H 12 11)%10 at eq11
  omega

private theorem three_four_ten_13
    (A L H : Nat → Nat → Nat) (tr : existingThreeFourLateTrace A L H)
    (_a0 : A 13 8=7) (_a1 : A 13 9=11)
    (_a2 : A 13 10=10)
    (_a3lo : 10≤A 13 11) (_a3hi : A 13 11≤13) :
    A 14 8=16 ∧ A 14 9=3 ∧ A 14 10=2 ∧
      1≤A 14 11 ∧ A 14 11≤8 := by
  have _l8 : L 13 8=1 := tr.left_low 13 (by decide) (by decide)
  have _l9 : L 13 9=0 := by
    have eqn := tr.low 13 8 (by decide) (by decide)
    omega
  have _l10 : L 13 10=1 := by
    have eqn := tr.low 13 9 (by decide) (by decide)
    omega
  have _l11 : L 13 11=1 := by
    have eqn := tr.low 13 10 (by decide) (by decide)
    omega
  have _tail : H 13 12≤1 := tr.high_bits 13 12
  have _h11 : H 13 11=1 := by
    have eqn := tr.high 13 11 (by decide) (by decide)
    omega
  have _h10 : H 13 10=1 := by
    have eqn := tr.high 13 10 (by decide) (by decide)
    omega
  have _h9 : H 13 9=1 := by
    have eqn := tr.high 13 9 (by decide) (by decide)
    omega
  have eq8 := tr.step 13 (by decide) (by decide) 8 (by decide) (by decide)
  change A 14 8=(A 13 8+L 13 8)%10+
    (A 13 8+H 13 9)%10 at eq8
  have eq9 := tr.step 13 (by decide) (by decide) 9 (by decide) (by decide)
  change A 14 9=(A 13 9+L 13 9)%10+
    (A 13 9+H 13 10)%10 at eq9
  have eq10 := tr.step 13 (by decide) (by decide) 10 (by decide) (by decide)
  change A 14 10=(A 13 10+L 13 10)%10+
    (A 13 10+H 13 11)%10 at eq10
  have eq11 := tr.step 13 (by decide) (by decide) 11 (by decide) (by decide)
  change A 14 11=(A 13 11+L 13 11)%10+
    (A 13 11+H 13 12)%10 at eq11
  omega

private theorem three_four_twelve_8
    (A L H : Nat → Nat → Nat) (tr : existingThreeFourLateTrace A L H)
    (_a0 : A 8 8=3) (_a1 : A 8 9=4)
    (_a2 : A 8 10=12)
    (_a3lo : 18≤A 8 11) (_a3hi : A 8 11≤18) :
    A 9 8=3 ∧ A 9 9=7 ∧ A 9 10=7 ∧
      12≤A 9 11 ∧ A 9 11≤12 := by
  have _l8 : L 8 8=0 := tr.left_low 8 (by decide) (by decide)
  have _l9 : L 8 9=0 := by
    have eqn := tr.low 8 8 (by decide) (by decide)
    omega
  have _l10 : L 8 10=0 := by
    have eqn := tr.low 8 9 (by decide) (by decide)
    omega
  have _l11 : L 8 11=1 := by
    have eqn := tr.low 8 10 (by decide) (by decide)
    omega
  have _tail : H 8 12≤1 := tr.high_bits 8 12
  have _h11 : H 8 11=1 := by
    have eqn := tr.high 8 11 (by decide) (by decide)
    omega
  have _h10 : H 8 10=1 := by
    have eqn := tr.high 8 10 (by decide) (by decide)
    omega
  have _h9 : H 8 9=0 := by
    have eqn := tr.high 8 9 (by decide) (by decide)
    omega
  have _h8 : H 8 8=0 := by
    have eqn := tr.high 8 8 (by decide) (by decide)
    omega
  have _bulk : A 8 7=0 := tr.even_bulk 8 (by omega)
  have eq8 := tr.step 8 (by decide) (by decide) 8 (by decide) (by decide)
  change A 9 8=(A 8 8+L 8 8)%10+
    (A 8 7+H 8 8)%10 at eq8
  have eq9 := tr.step 8 (by decide) (by decide) 9 (by decide) (by decide)
  change A 9 9=(A 8 9+L 8 9)%10+
    (A 8 8+H 8 9)%10 at eq9
  have eq10 := tr.step 8 (by decide) (by decide) 10 (by decide) (by decide)
  change A 9 10=(A 8 10+L 8 10)%10+
    (A 8 9+H 8 10)%10 at eq10
  have eq11 := tr.step 8 (by decide) (by decide) 11 (by decide) (by decide)
  change A 9 11=(A 8 11+L 8 11)%10+
    (A 8 10+H 8 11)%10 at eq11
  omega

private theorem three_four_twelve_9
    (A L H : Nat → Nat → Nat) (tr : existingThreeFourLateTrace A L H)
    (_a0 : A 9 8=3) (_a1 : A 9 9=7)
    (_a2 : A 9 10=7)
    (_a3lo : 12≤A 9 11) (_a3hi : A 9 11≤12) :
    A 10 8=7 ∧ A 10 9=14 ∧ A 10 10=15 ∧
      4≤A 10 11 ∧ A 10 11≤5 := by
  have _l8 : L 9 8=1 := tr.left_low 9 (by decide) (by decide)
  have _l9 : L 9 9=0 := by
    have eqn := tr.low 9 8 (by decide) (by decide)
    omega
  have _l10 : L 9 10=0 := by
    have eqn := tr.low 9 9 (by decide) (by decide)
    omega
  have _l11 : L 9 11=0 := by
    have eqn := tr.low 9 10 (by decide) (by decide)
    omega
  have _tail : H 9 12≤1 := tr.high_bits 9 12
  have _h11 : H 9 11=1 := by
    have eqn := tr.high 9 11 (by decide) (by decide)
    omega
  have _h10 : H 9 10=0 := by
    have eqn := tr.high 9 10 (by decide) (by decide)
    omega
  have _h9 : H 9 9=0 := by
    have eqn := tr.high 9 9 (by decide) (by decide)
    omega
  have eq8 := tr.step 9 (by decide) (by decide) 8 (by decide) (by decide)
  change A 10 8=(A 9 8+L 9 8)%10+
    (A 9 8+H 9 9)%10 at eq8
  have eq9 := tr.step 9 (by decide) (by decide) 9 (by decide) (by decide)
  change A 10 9=(A 9 9+L 9 9)%10+
    (A 9 9+H 9 10)%10 at eq9
  have eq10 := tr.step 9 (by decide) (by decide) 10 (by decide) (by decide)
  change A 10 10=(A 9 10+L 9 10)%10+
    (A 9 10+H 9 11)%10 at eq10
  have eq11 := tr.step 9 (by decide) (by decide) 11 (by decide) (by decide)
  change A 10 11=(A 9 11+L 9 11)%10+
    (A 9 11+H 9 12)%10 at eq11
  omega

private theorem three_four_twelve_10
    (A L H : Nat → Nat → Nat) (tr : existingThreeFourLateTrace A L H)
    (_a0 : A 10 8=7) (_a1 : A 10 9=14)
    (_a2 : A 10 10=15)
    (_a3lo : 4≤A 10 11) (_a3hi : A 10 11≤5) :
    A 11 8=7 ∧ A 11 9=12 ∧ A 11 10=11 ∧
      10≤A 11 11 ∧ A 11 11≤11 := by
  have _l8 : L 10 8=0 := tr.left_low 10 (by decide) (by decide)
  have _l9 : L 10 9=0 := by
    have eqn := tr.low 10 8 (by decide) (by decide)
    omega
  have _l10 : L 10 10=1 := by
    have eqn := tr.low 10 9 (by decide) (by decide)
    omega
  have _l11 : L 10 11=1 := by
    have eqn := tr.low 10 10 (by decide) (by decide)
    omega
  have _tail : H 10 12≤1 := tr.high_bits 10 12
  have _h11 : H 10 11=0 := by
    have eqn := tr.high 10 11 (by decide) (by decide)
    omega
  have _h10 : H 10 10=1 := by
    have eqn := tr.high 10 10 (by decide) (by decide)
    omega
  have _h9 : H 10 9=1 := by
    have eqn := tr.high 10 9 (by decide) (by decide)
    omega
  have _h8 : H 10 8=0 := by
    have eqn := tr.high 10 8 (by decide) (by decide)
    omega
  have _bulk : A 10 7=0 := tr.even_bulk 10 (by omega)
  have eq8 := tr.step 10 (by decide) (by decide) 8 (by decide) (by decide)
  change A 11 8=(A 10 8+L 10 8)%10+
    (A 10 7+H 10 8)%10 at eq8
  have eq9 := tr.step 10 (by decide) (by decide) 9 (by decide) (by decide)
  change A 11 9=(A 10 9+L 10 9)%10+
    (A 10 8+H 10 9)%10 at eq9
  have eq10 := tr.step 10 (by decide) (by decide) 10 (by decide) (by decide)
  change A 11 10=(A 10 10+L 10 10)%10+
    (A 10 9+H 10 10)%10 at eq10
  have eq11 := tr.step 10 (by decide) (by decide) 11 (by decide) (by decide)
  change A 11 11=(A 10 11+L 10 11)%10+
    (A 10 10+H 10 11)%10 at eq11
  omega

private theorem three_four_twelve_11
    (A L H : Nat → Nat → Nat) (tr : existingThreeFourLateTrace A L H)
    (_a0 : A 11 8=7) (_a1 : A 11 9=12)
    (_a2 : A 11 10=11)
    (_a3lo : 10≤A 11 11) (_a3hi : A 11 11≤11) :
    A 12 8=16 ∧ A 12 9=5 ∧ A 12 10=4 ∧
      1≤A 12 11 ∧ A 12 11≤4 := by
  have _l8 : L 11 8=1 := tr.left_low 11 (by decide) (by decide)
  have _l9 : L 11 9=0 := by
    have eqn := tr.low 11 8 (by decide) (by decide)
    omega
  have _l10 : L 11 10=1 := by
    have eqn := tr.low 11 9 (by decide) (by decide)
    omega
  have _l11 : L 11 11=1 := by
    have eqn := tr.low 11 10 (by decide) (by decide)
    omega
  have _tail : H 11 12≤1 := tr.high_bits 11 12
  have _h11 : H 11 11=1 := by
    have eqn := tr.high 11 11 (by decide) (by decide)
    omega
  have _h10 : H 11 10=1 := by
    have eqn := tr.high 11 10 (by decide) (by decide)
    omega
  have _h9 : H 11 9=1 := by
    have eqn := tr.high 11 9 (by decide) (by decide)
    omega
  have eq8 := tr.step 11 (by decide) (by decide) 8 (by decide) (by decide)
  change A 12 8=(A 11 8+L 11 8)%10+
    (A 11 8+H 11 9)%10 at eq8
  have eq9 := tr.step 11 (by decide) (by decide) 9 (by decide) (by decide)
  change A 12 9=(A 11 9+L 11 9)%10+
    (A 11 9+H 11 10)%10 at eq9
  have eq10 := tr.step 11 (by decide) (by decide) 10 (by decide) (by decide)
  change A 12 10=(A 11 10+L 11 10)%10+
    (A 11 10+H 11 11)%10 at eq10
  have eq11 := tr.step 11 (by decide) (by decide) 11 (by decide) (by decide)
  change A 12 11=(A 11 11+L 11 11)%10+
    (A 11 11+H 11 12)%10 at eq11
  omega

private theorem three_four_twelve_12
    (A L H : Nat → Nat → Nat) (tr : existingThreeFourLateTrace A L H)
    (_a0 : A 12 8=16) (_a1 : A 12 9=5)
    (_a2 : A 12 10=4)
    (_a3lo : 1≤A 12 11) (_a3hi : A 12 11≤4) :
    A 13 8=7 ∧ A 13 9=12 ∧ A 13 10=9 ∧
      5≤A 13 11 ∧ A 13 11≤8 := by
  have _l8 : L 12 8=0 := tr.left_low 12 (by decide) (by decide)
  have _l9 : L 12 9=1 := by
    have eqn := tr.low 12 8 (by decide) (by decide)
    omega
  have _l10 : L 12 10=0 := by
    have eqn := tr.low 12 9 (by decide) (by decide)
    omega
  have _l11 : L 12 11=0 := by
    have eqn := tr.low 12 10 (by decide) (by decide)
    omega
  have _tail : H 12 12≤1 := tr.high_bits 12 12
  have _h11 : H 12 11=0 := by
    have eqn := tr.high 12 11 (by decide) (by decide)
    omega
  have _h10 : H 12 10=0 := by
    have eqn := tr.high 12 10 (by decide) (by decide)
    omega
  have _h9 : H 12 9=0 := by
    have eqn := tr.high 12 9 (by decide) (by decide)
    omega
  have _h8 : H 12 8=1 := by
    have eqn := tr.high 12 8 (by decide) (by decide)
    omega
  have _bulk : A 12 7=0 := tr.even_bulk 12 (by omega)
  have eq8 := tr.step 12 (by decide) (by decide) 8 (by decide) (by decide)
  change A 13 8=(A 12 8+L 12 8)%10+
    (A 12 7+H 12 8)%10 at eq8
  have eq9 := tr.step 12 (by decide) (by decide) 9 (by decide) (by decide)
  change A 13 9=(A 12 9+L 12 9)%10+
    (A 12 8+H 12 9)%10 at eq9
  have eq10 := tr.step 12 (by decide) (by decide) 10 (by decide) (by decide)
  change A 13 10=(A 12 10+L 12 10)%10+
    (A 12 9+H 12 10)%10 at eq10
  have eq11 := tr.step 12 (by decide) (by decide) 11 (by decide) (by decide)
  change A 13 11=(A 12 11+L 12 11)%10+
    (A 12 10+H 12 11)%10 at eq11
  omega

private theorem three_four_twelve_13
    (A L H : Nat → Nat → Nat) (tr : existingThreeFourLateTrace A L H)
    (_a0 : A 13 8=7) (_a1 : A 13 9=12)
    (_a2 : A 13 10=9)
    (_a3lo : 5≤A 13 11) (_a3hi : A 13 11≤8) :
    A 14 8=16 ∧ A 14 9=4 ∧ A 14 10=9 ∧
      11≤A 14 11 ∧ A 14 11≤18 := by
  have _l8 : L 13 8=1 := tr.left_low 13 (by decide) (by decide)
  have _l9 : L 13 9=0 := by
    have eqn := tr.low 13 8 (by decide) (by decide)
    omega
  have _l10 : L 13 10=1 := by
    have eqn := tr.low 13 9 (by decide) (by decide)
    omega
  have _l11 : L 13 11=1 := by
    have eqn := tr.low 13 10 (by decide) (by decide)
    omega
  have _tail : H 13 12≤1 := tr.high_bits 13 12
  have _h11 : H 13 11=0 := by
    have eqn := tr.high 13 11 (by decide) (by decide)
    omega
  have _h10 : H 13 10=0 := by
    have eqn := tr.high 13 10 (by decide) (by decide)
    omega
  have _h9 : H 13 9=1 := by
    have eqn := tr.high 13 9 (by decide) (by decide)
    omega
  have eq8 := tr.step 13 (by decide) (by decide) 8 (by decide) (by decide)
  change A 14 8=(A 13 8+L 13 8)%10+
    (A 13 8+H 13 9)%10 at eq8
  have eq9 := tr.step 13 (by decide) (by decide) 9 (by decide) (by decide)
  change A 14 9=(A 13 9+L 13 9)%10+
    (A 13 9+H 13 10)%10 at eq9
  have eq10 := tr.step 13 (by decide) (by decide) 10 (by decide) (by decide)
  change A 14 10=(A 13 10+L 13 10)%10+
    (A 13 10+H 13 11)%10 at eq10
  have eq11 := tr.step 13 (by decide) (by decide) 11 (by decide) (by decide)
  change A 14 11=(A 13 11+L 13 11)%10+
    (A 13 11+H 13 12)%10 at eq11
  omega

private theorem even_fourteen_second
    (A L H : Nat → Nat → Nat) (tr : existingThreeFourLateTrace A L H)
    (ha : A 14 8=16) (hb : A 14 9≤8) :
    A 15 9=A 14 9+7 := by
  have low8 : L 14 8=0 := tr.left_low 14 (by decide) (by decide)
  have low9 : L 14 9=1 := by
    have eqn := tr.low 14 8 (by decide) (by decide)
    rw [ha,low8] at eqn
    exact eqn
  have next_bit : H 14 10≤1 := tr.high_bits 14 10
  have high9 : H 14 9=0 := by
    have eqn := tr.high 14 9 (by decide) (by decide)
    omega
  have edge := tr.step 14 (by decide) (by decide) 9 (by decide) (by decide)
  change A 15 9=(A 14 9+L 14 9)%10+(A 14 8+H 14 9)%10 at edge
  rw [ha,low9,high9] at edge
  omega

theorem returning_phase_eight_three_four_ten_twelve_prefix_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (ha : cell (fullRow k R 8) 8=3)
    (hb : cell (fullRow k R 8) 9=4)
    (hc : cell (fullRow k R 8) 10=10 ∨ cell (fullRow k R 8) 10=12)
    (hd : cell (fullRow k R 8) 11=18) : False := by
  let A := fun u j => cell (fullRow k R u) j
  let L := fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j
  let H := fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j
  have tr : existingThreeFourLateTrace A L H :=
    existingThreeFourLateActualTrace k R hk h hw
  have late := returning_phase_fifteen_second_cap_correlated_profile
    k R hk h (by omega)
  change (A 15 9=12 ∧ H 15 10=1) ∨
    (A 15 9=17 ∧ H 15 10=0) at late
  change A 8 8=3 at ha
  change A 8 9=4 at hb
  change A 8 10=10 ∨ A 8 10=12 at hc
  change A 8 11=18 at hd
  rcases hc with ten | twelve
  · rcases three_four_ten_8 A L H tr ha hb ten (by omega) (by omega) with
      ⟨a90,a91,a92,a93lo,a93hi⟩
    rcases three_four_ten_9 A L H tr a90 a91 a92 a93lo a93hi with
      ⟨a100,a101,a102,a103lo,a103hi⟩
    rcases three_four_ten_10 A L H tr a100 a101 a102 a103lo a103hi with
      ⟨a110,a111,a112,a113lo,a113hi⟩
    rcases three_four_ten_11 A L H tr a110 a111 a112 a113lo a113hi with
      ⟨a120,a121,a122,a123lo,a123hi⟩
    rcases three_four_ten_12 A L H tr a120 a121 a122 a123lo a123hi with
      ⟨a130,a131,a132,a133lo,a133hi⟩
    rcases three_four_ten_13 A L H tr a130 a131 a132 a133lo a133hi with
      ⟨a140,a141,_a142,_a143lo,_a143hi⟩
    have second := even_fourteen_second A L H tr a140 (by omega)
    rcases late with twelve_pair | seventeen_pair <;> omega
  · rcases three_four_twelve_8 A L H tr ha hb twelve (by omega) (by omega) with
      ⟨a90,a91,a92,a93lo,a93hi⟩
    rcases three_four_twelve_9 A L H tr a90 a91 a92 a93lo a93hi with
      ⟨a100,a101,a102,a103lo,a103hi⟩
    rcases three_four_twelve_10 A L H tr a100 a101 a102 a103lo a103hi with
      ⟨a110,a111,a112,a113lo,a113hi⟩
    rcases three_four_twelve_11 A L H tr a110 a111 a112 a113lo a113hi with
      ⟨a120,a121,a122,a123lo,a123hi⟩
    rcases three_four_twelve_12 A L H tr a120 a121 a122 a123lo a123hi with
      ⟨a130,a131,a132,a133lo,a133hi⟩
    rcases three_four_twelve_13 A L H tr a130 a131 a132 a133lo a133hi with
      ⟨a140,a141,_a142,_a143lo,_a143hi⟩
    have second := even_fourteen_second A L H tr a140 (by omega)
    rcases late with twelve_pair | seventeen_pair <;> omega

#print axioms returning_phase_eight_three_four_ten_twelve_prefix_impossible
end NeutralNineCap.EightBulkThreeFourLatePrefixExclusion
