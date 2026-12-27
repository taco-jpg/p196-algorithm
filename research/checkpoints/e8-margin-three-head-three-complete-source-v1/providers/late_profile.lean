import P196.NeutralNineCap.EightBulkFifteenPrefixExclusion

/-!
SOURCE ONLY, UNCOMPILED.
The existing actual late-clock trace is followed backward from crop22.
Its odd entering ports are the same bulk-derived reverse scans, not
independent frame inlets. The first cap values at clocks17 through22
are forced, and the crop15 predecessor has two correlated alternatives.
The inherited actual trace retains width at least three. No interval,
prefix occurrence, or returning cap is constructed.
-/
namespace NeutralNineCap.EightBulkLateFirstCycleProfile

open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkLeftBoundaryCropClock

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingLateCycleTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFifteenPrefixExclusion
    `NeutralNineCap.EightBulkFifteenPrefixExclusion.LateTrace))
macro "existingLateCycleActualTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFifteenPrefixExclusion
    `NeutralNineCap.EightBulkFifteenPrefixExclusion.actual_late_trace))
macro "existingLateCycleEvenFirst" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFifteenPrefixExclusion
    `NeutralNineCap.EightBulkFifteenPrefixExclusion.late_even_first))
macro "existingLateCycleOddFirst" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFifteenPrefixExclusion
    `NeutralNineCap.EightBulkFifteenPrefixExclusion.late_odd_first))
macro "existingLateCycleCrop15" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFifteenPrefixExclusion
    `NeutralNineCap.EightBulkFifteenPrefixExclusion.first_after_crop15))
macro "existingLateCycleCellBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.cell_bound))

private theorem even_late_bound (a b : Nat) (ha : a≤18) (hb : b≤1) :
    (a+1)%10+(16+(a+b)/10)%10≤16 := by
  by_cases small : a≤8
  · have quotient : (a+b)/10=0 := by omega
    rw [quotient]
    omega
  · by_cases nine : a=9
    · subst a
      omega
    · have quotient : (a+b)/10=1 := by omega
      rw [quotient]
      omega

private theorem even_twelve_fiber (a b : Nat) (ha : a≤18) (hb : b≤1)
    (heq : (a+1)%10+(16+(a+b)/10)%10=12) : a=5 ∨ a=14 := by
  by_cases small : a≤8
  · have quotient : (a+b)/10=0 := by omega
    rw [quotient] at heq
    left
    omega
  · by_cases nine : a=9
    · subst a
      omega
    · have quotient : (a+b)/10=1 := by omega
      rw [quotient] at heq
      right
      omega

private theorem odd_five_fourteen_fiber
    (a b c : Nat) (ha : a≤18) (hb : b≤1)
    (hquot : (a+b)/10=1) (heq : c=a%10+(a+b)%10)
    (hc : c=5 ∨ c=14) :
    (a=12 ∧ b=1) ∨ (a=17 ∧ b=0) := by
  have lower : 9≤a := by omega
  by_cases nine : a=9
  · subst a
    have one : b=1 := by omega
    rw [one] at heq
    rcases hc with five | fourteen <;> omega
  · have decade : 10≤a := by omega
    have amod : a%10=a-10 := by omega
    have sum_mod : (a+b)%10=a+b-10 := by omega
    rw [amod,sum_mod] at heq
    rcases hc with five | fourteen
    · left; omega
    · right; omega

private theorem backward_late_pair
    (a b c he ho : Nat)
    (ha : a≤18) (hhe : he≤1) (hho : ho≤1)
    (even : b=(a+1)%10+(16+(a+he)/10)%10)
    (port : (b+ho)/10=1)
    (odd : c=b%10+(b+ho)%10) (hc : c=5 ∨ c=14) :
    (a=5 ∨ a=14) ∧ b=12 ∧ ho=1 ∧ c=5 := by
  have bbound : b≤16 := by
    rw [even]
    exact even_late_bound a he ha hhe
  have branches := odd_five_fourteen_fiber b ho c (by omega) hho port odd hc
  have selected : b=12 ∧ ho=1 := by
    rcases branches with good | too_large
    · exact good
    · omega
  have previous : a=5 ∨ a=14 :=
    even_twelve_fiber a he ha hhe (by omega)
  exact ⟨previous,selected.1,selected.2,by omega⟩

/-- The same crop22 determines every displayed later first-cell value. -/
theorem returning_phase_sixteen_through_twenty_two_first_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 3≤(R 0).length) :
    (cell (fullRow k R 16) 8=5 ∨ cell (fullRow k R 16) 8=14) ∧
      cell (fullRow k R 17) 8=12 ∧
      highAt (fullRow k R 17) (rightFrameAt 17).highIn 9=1 ∧
      cell (fullRow k R 18) 8=5 ∧
      cell (fullRow k R 19) 8=12 ∧
      highAt (fullRow k R 19) (rightFrameAt 19).highIn 9=1 ∧
      cell (fullRow k R 20) 8=5 ∧
      cell (fullRow k R 21) 8=12 ∧
      highAt (fullRow k R 21) (rightFrameAt 21).highIn 9=1 ∧
      cell (fullRow k R 22) 8=5 := by
  let A := fun u j => cell (fullRow k R u) j
  let L := fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j
  let H := fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j
  have tr : existingLateCycleTrace A L H := existingLateCycleActualTrace k R hk h hw
  have bounded (u : Nat) : A u 8≤18 :=
    existingLateCycleCellBound (fullRow k R u)
      (existingLocalColumnEdge k R hk h u).1 8
  have crop := tr.crop22
  rw [tr.high 22 8 (by decide) (by decide)] at crop
  have last : A 22 8=5 ∨ A 22 8=14 :=
    even_twelve_fiber (A 22 8) (H 22 9) (bounded 22) (tr.high_bits 22 9) crop.symm
  have actual_port (u : Nat) (hu : u=17 ∨ u=19 ∨ u=21) :
      (A u 8+H u 9)/10=1 := by
    rw [← tr.high u 8 (by decide) (by decide)]
    exact tr.odd_ports u hu
  have at20 := backward_late_pair (A 20 8) (A 21 8) (A 22 8) (H 20 9) (H 21 9)
    (bounded 20) (tr.high_bits 20 9) (tr.high_bits 21 9)
    (existingLateCycleEvenFirst A L H tr 20 (by omega))
    (actual_port 21 (by omega))
    (existingLateCycleOddFirst A L H tr 21 (by omega)) last
  have at18 := backward_late_pair (A 18 8) (A 19 8) (A 20 8) (H 18 9) (H 19 9)
    (bounded 18) (tr.high_bits 18 9) (tr.high_bits 19 9)
    (existingLateCycleEvenFirst A L H tr 18 (by omega))
    (actual_port 19 (by omega))
    (existingLateCycleOddFirst A L H tr 19 (by omega)) at20.1
  have at16 := backward_late_pair (A 16 8) (A 17 8) (A 18 8) (H 16 9) (H 17 9)
    (bounded 16) (tr.high_bits 16 9) (tr.high_bits 17 9)
    (existingLateCycleEvenFirst A L H tr 16 (by omega))
    (actual_port 17 (by omega))
    (existingLateCycleOddFirst A L H tr 17 (by omega)) at18.1
  exact ⟨at16.1,at16.2.1,at16.2.2.1,at16.2.2.2,
    at18.2.1,at18.2.2.1,at18.2.2.2,
    at20.2.1,at20.2.2.1,at20.2.2.2⟩

/-- Both alternatives retain the actual reverse-next bit at raw index ten. -/
theorem returning_phase_fifteen_second_cap_correlated_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 3≤(R 0).length) :
    (cell (fullRow k R 15) 9=12 ∧
      highAt (fullRow k R 15) (rightFrameAt 15).highIn 10=1) ∨
    (cell (fullRow k R 15) 9=17 ∧
      highAt (fullRow k R 15) (rightFrameAt 15).highIn 10=0) := by
  let A := fun u j => cell (fullRow k R u) j
  let L := fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j
  let H := fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j
  have tr : existingLateCycleTrace A L H := existingLateCycleActualTrace k R hk h hw
  have target := (returning_phase_sixteen_through_twenty_two_first_profile k R hk h hw).1
  have crop := returning_first_cap_before_crop_profile k R hk h (by omega)
  have first15 : A 15 8=7 := crop.1
  have port15 : H 15 9=1 := crop.2.1
  have scan := tr.high 15 9 (by decide) (by decide)
  have quotient : (A 15 9+H 15 10)/10=1 := by omega
  have edge := existingLateCycleCrop15 A L H tr first15
  have bound : A 15 9≤18 :=
    existingLateCycleCellBound (fullRow k R 15)
      (existingLocalColumnEdge k R hk h 15).1 9
  exact odd_five_fourteen_fiber (A 15 9) (H 15 10) (A 16 8)
    bound (tr.high_bits 15 10) quotient edge target

#print axioms returning_phase_sixteen_through_twenty_two_first_profile
#print axioms returning_phase_fifteen_second_cap_correlated_profile
end NeutralNineCap.EightBulkLateFirstCycleProfile
