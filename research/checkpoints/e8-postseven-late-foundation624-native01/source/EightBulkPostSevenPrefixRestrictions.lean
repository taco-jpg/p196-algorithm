import P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion

/-!
SOURCE ONLY, UNCOMPILED.
These exact SAME-row prefix consequences preserve the supplied width and
all actual low/high scans. The seven/seventeen case merges at phase nine
with the closed seven/eight clock chain. The fifteen cases retain their
distinct later profiles; no contradiction or realization is claimed for them.
-/
namespace NeutralNineCap.EightBulkPostSevenPrefixRestrictions

open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkLeftBoundaryCropClock
open NeutralNineCap.EightBulkSevenEightPrefixExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingRemainingPrefixTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion
    `NeutralNineCap.EightBulkSevenEightPrefixExclusion.PrefixTrace))

macro "existingRemainingActualPrefixTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion
    `NeutralNineCap.EightBulkSevenEightPrefixExclusion.actual_prefix_trace))

macro "existingRemainingNinePrefix" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion
    `NeutralNineCap.EightBulkSevenEightPrefixExclusion.phase_nine_prefix))

macro "existingRemainingTenPrefix" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion
    `NeutralNineCap.EightBulkSevenEightPrefixExclusion.phase_ten_prefix))

macro "existingRemainingElevenPrefix" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion
    `NeutralNineCap.EightBulkSevenEightPrefixExclusion.phase_eleven_prefix))

macro "existingRemainingTwelvePrefix" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion
    `NeutralNineCap.EightBulkSevenEightPrefixExclusion.phase_twelve_prefix))

macro "existingRemainingTraceHighBits" : term =>
  pure (Lean.mkIdent ((Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion
    `NeutralNineCap.EightBulkSevenEightPrefixExclusion.PrefixTrace).str "high_bits"))

macro "existingRemainingTraceLow" : term =>
  pure (Lean.mkIdent ((Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion
    `NeutralNineCap.EightBulkSevenEightPrefixExclusion.PrefixTrace).str "low"))

macro "existingRemainingTraceHigh" : term =>
  pure (Lean.mkIdent ((Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion
    `NeutralNineCap.EightBulkSevenEightPrefixExclusion.PrefixTrace).str "high"))

macro "existingRemainingTraceStep" : term =>
  pure (Lean.mkIdent ((Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion
    `NeutralNineCap.EightBulkSevenEightPrefixExclusion.PrefixTrace).str "step"))

macro "existingRemainingTraceLeftLow" : term =>
  pure (Lean.mkIdent ((Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion
    `NeutralNineCap.EightBulkSevenEightPrefixExclusion.PrefixTrace).str "left_low"))

macro "existingRemainingTraceEvenBulk" : term =>
  pure (Lean.mkIdent ((Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion
    `NeutralNineCap.EightBulkSevenEightPrefixExclusion.PrefixTrace).str "even_bulk"))

private theorem seventeen_phase_eight
    (A L H : Nat → Nat → Nat) (tr : existingRemainingPrefixTrace A L H)
    (a : A 8 8=7) (b : A 8 9=17) (c : A 8 10=18) (d : A 8 11=18) :
    A 9 8=7 ∧ A 9 9=15 ∧ A 9 10=17 ∧ A 9 11=18 := by
  have l8 : L 8 8=0 := (existingRemainingTraceLeftLow tr).1
  have l9 : L 8 9=0 := by
    have eqn := (existingRemainingTraceLow tr) 8 8 (by decide) (by decide)
    rw [a,l8] at eqn
    exact eqn
  have l10 : L 8 10=1 := by
    have eqn := (existingRemainingTraceLow tr) 8 9 (by decide) (by decide)
    rw [b,l9] at eqn
    exact eqn
  have l11 : L 8 11=1 := by
    have eqn := (existingRemainingTraceLow tr) 8 10 (by decide) (by decide)
    rw [c,l10] at eqn
    exact eqn
  have h11 : H 8 11=1 := by
    have eqn := (existingRemainingTraceHigh tr) 8 11 (by decide) (by decide)
    change H 8 11=(A 8 11+H 8 12)/10 at eqn
    have bit := (existingRemainingTraceHighBits tr) 8 12
    rw [d] at eqn
    omega
  have h10 : H 8 10=1 := by
    have eqn := (existingRemainingTraceHigh tr) 8 10 (by decide) (by decide)
    rw [c,h11] at eqn
    exact eqn
  have h9 : H 8 9=1 := by
    have eqn := (existingRemainingTraceHigh tr) 8 9 (by decide) (by decide)
    rw [b,h10] at eqn
    exact eqn
  have h8 : H 8 8=0 := by
    have eqn := (existingRemainingTraceHigh tr) 8 8 (by decide) (by decide)
    rw [a,h9] at eqn
    exact eqn
  refine ⟨?_,?_,?_,?_⟩
  · have eqn := (existingRemainingTraceStep tr) 8 (by decide) (by decide) 8 (by decide) (by decide)
    change A 9 8=(A 8 8+L 8 8)%10+(A 8 7+H 8 8)%10 at eqn
    rw [a,l8,(existingRemainingTraceEvenBulk tr).1,h8] at eqn
    exact eqn
  · have eqn := (existingRemainingTraceStep tr) 8 (by decide) (by decide) 9 (by decide) (by decide)
    change A 9 9=(A 8 9+L 8 9)%10+(A 8 8+H 8 9)%10 at eqn
    rw [b,l9,a,h9] at eqn
    exact eqn
  · have eqn := (existingRemainingTraceStep tr) 8 (by decide) (by decide) 10 (by decide) (by decide)
    change A 9 10=(A 8 10+L 8 10)%10+(A 8 9+H 8 10)%10 at eqn
    rw [c,l10,b,h10] at eqn
    exact eqn
  · have eqn := (existingRemainingTraceStep tr) 8 (by decide) (by decide) 11 (by decide) (by decide)
    change A 9 11=(A 8 11+L 8 11)%10+(A 8 10+H 8 11)%10 at eqn
    rw [d,l11,c,h11] at eqn
    exact eqn

private theorem six_clock_8
    (A L H : Nat → Nat → Nat) (tr : existingRemainingPrefixTrace A L H)
    (a : A 8 8=15) (b : A 8 9=6) (c : A 8 10=18)
    (d0 : 18≤A 8 11) (d1 : A 8 11≤18) :
    A 9 8=6 ∧ A 9 9=12 ∧ A 9 10=15 ∧
      18≤A 9 11 ∧ A 9 11≤18 := by
  have l8 : L 8 8=0 := (existingRemainingTraceLeftLow tr).1
  have l9 : L 8 9=1 := by
    have eqn := (existingRemainingTraceLow tr) 8 8 (by decide) (by decide)
    rw [a,l8] at eqn
    exact eqn
  have l10 : L 8 10=0 := by
    have eqn := (existingRemainingTraceLow tr) 8 9 (by decide) (by decide)
    rw [b,l9] at eqn
    exact eqn
  have l11 : L 8 11=1 := by
    have eqn := (existingRemainingTraceLow tr) 8 10 (by decide) (by decide)
    rw [c,l10] at eqn
    exact eqn
  have h11 : H 8 11=1 := by
    have eqn := (existingRemainingTraceHigh tr) 8 11 (by decide) (by decide)
    change H 8 11=(A 8 11+H 8 12)/10 at eqn
    have bit := (existingRemainingTraceHighBits tr) 8 12
    omega
  have h10 : H 8 10=1 := by
    have eqn := (existingRemainingTraceHigh tr) 8 10 (by decide) (by decide)
    rw [c,h11] at eqn
    exact eqn
  have h9 : H 8 9=0 := by
    have eqn := (existingRemainingTraceHigh tr) 8 9 (by decide) (by decide)
    rw [b,h10] at eqn
    exact eqn
  have h8 : H 8 8=1 := by
    have eqn := (existingRemainingTraceHigh tr) 8 8 (by decide) (by decide)
    rw [a,h9] at eqn
    exact eqn
  refine ⟨?_,?_,?_,?_,?_⟩
  · have eqn := (existingRemainingTraceStep tr) 8 (by decide) (by decide) 8 (by decide) (by decide)
    change A 9 8=(A 8 8+L 8 8)%10+(A 8 7+H 8 8)%10 at eqn
    rw [a,l8,(existingRemainingTraceEvenBulk tr).1,h8] at eqn
    exact eqn
  · have eqn := (existingRemainingTraceStep tr) 8 (by decide) (by decide) 9 (by decide) (by decide)
    change A 9 9=(A 8 9+L 8 9)%10+(A 8 8+H 8 9)%10 at eqn
    rw [b,l9,a,h9] at eqn
    exact eqn
  · have eqn := (existingRemainingTraceStep tr) 8 (by decide) (by decide) 10 (by decide) (by decide)
    change A 9 10=(A 8 10+L 8 10)%10+(A 8 9+H 8 10)%10 at eqn
    rw [c,l10,b,h10] at eqn
    exact eqn
  · have eqn := (existingRemainingTraceStep tr) 8 (by decide) (by decide) 11 (by decide) (by decide)
    change A 9 11=(A 8 11+L 8 11)%10+(A 8 10+H 8 11)%10 at eqn
    rw [l11,c,h11] at eqn
    omega
  · have eqn := (existingRemainingTraceStep tr) 8 (by decide) (by decide) 11 (by decide) (by decide)
    change A 9 11=(A 8 11+L 8 11)%10+(A 8 10+H 8 11)%10 at eqn
    rw [l11,c,h11] at eqn
    omega

private theorem six_clock_9
    (A L H : Nat → Nat → Nat) (tr : existingRemainingPrefixTrace A L H)
    (a : A 9 8=6) (b : A 9 9=12) (c : A 9 10=15)
    (d0 : 18≤A 9 11) (d1 : A 9 11≤18) :
    A 10 8=14 ∧ A 10 9=5 ∧ A 10 10=12 ∧
      17≤A 10 11 ∧ A 10 11≤18 := by
  have l8 : L 9 8=1 := (existingRemainingTraceLeftLow tr).2.1
  have l9 : L 9 9=0 := by
    have eqn := (existingRemainingTraceLow tr) 9 8 (by decide) (by decide)
    rw [a,l8] at eqn
    exact eqn
  have l10 : L 9 10=1 := by
    have eqn := (existingRemainingTraceLow tr) 9 9 (by decide) (by decide)
    rw [b,l9] at eqn
    exact eqn
  have l11 : L 9 11=1 := by
    have eqn := (existingRemainingTraceLow tr) 9 10 (by decide) (by decide)
    rw [c,l10] at eqn
    exact eqn
  have h11 : H 9 11=1 := by
    have eqn := (existingRemainingTraceHigh tr) 9 11 (by decide) (by decide)
    change H 9 11=(A 9 11+H 9 12)/10 at eqn
    have bit := (existingRemainingTraceHighBits tr) 9 12
    omega
  have h10 : H 9 10=1 := by
    have eqn := (existingRemainingTraceHigh tr) 9 10 (by decide) (by decide)
    rw [c,h11] at eqn
    exact eqn
  have h9 : H 9 9=1 := by
    have eqn := (existingRemainingTraceHigh tr) 9 9 (by decide) (by decide)
    rw [b,h10] at eqn
    exact eqn
  refine ⟨?_,?_,?_,?_,?_⟩
  · have eqn := (existingRemainingTraceStep tr) 9 (by decide) (by decide) 8 (by decide) (by decide)
    change A 10 8=(A 9 8+L 9 8)%10+(A 9 8+H 9 9)%10 at eqn
    rw [a,l8,h9] at eqn
    exact eqn
  · have eqn := (existingRemainingTraceStep tr) 9 (by decide) (by decide) 9 (by decide) (by decide)
    change A 10 9=(A 9 9+L 9 9)%10+(A 9 9+H 9 10)%10 at eqn
    rw [b,l9,h10] at eqn
    exact eqn
  · have eqn := (existingRemainingTraceStep tr) 9 (by decide) (by decide) 10 (by decide) (by decide)
    change A 10 10=(A 9 10+L 9 10)%10+(A 9 10+H 9 11)%10 at eqn
    rw [c,l10,h11] at eqn
    exact eqn
  · have eqn := (existingRemainingTraceStep tr) 9 (by decide) (by decide) 11 (by decide) (by decide)
    change A 10 11=(A 9 11+L 9 11)%10+(A 9 11+H 9 12)%10 at eqn
    rw [l11] at eqn
    have bit := (existingRemainingTraceHighBits tr) 9 12
    omega
  · have eqn := (existingRemainingTraceStep tr) 9 (by decide) (by decide) 11 (by decide) (by decide)
    change A 10 11=(A 9 11+L 9 11)%10+(A 9 11+H 9 12)%10 at eqn
    rw [l11] at eqn
    have bit := (existingRemainingTraceHighBits tr) 9 12
    omega

private theorem six_clock_10
    (A L H : Nat → Nat → Nat) (tr : existingRemainingPrefixTrace A L H)
    (a : A 10 8=14) (b : A 10 9=5) (c : A 10 10=12)
    (d0 : 17≤A 10 11) (d1 : A 10 11≤18) :
    A 11 8=5 ∧ A 11 9=10 ∧ A 11 10=8 ∧
      11≤A 11 11 ∧ A 11 11≤12 := by
  have l8 : L 10 8=0 := (existingRemainingTraceLeftLow tr).2.2.1
  have l9 : L 10 9=1 := by
    have eqn := (existingRemainingTraceLow tr) 10 8 (by decide) (by decide)
    rw [a,l8] at eqn
    exact eqn
  have l10 : L 10 10=0 := by
    have eqn := (existingRemainingTraceLow tr) 10 9 (by decide) (by decide)
    rw [b,l9] at eqn
    exact eqn
  have l11 : L 10 11=1 := by
    have eqn := (existingRemainingTraceLow tr) 10 10 (by decide) (by decide)
    rw [c,l10] at eqn
    exact eqn
  have h11 : H 10 11=1 := by
    have eqn := (existingRemainingTraceHigh tr) 10 11 (by decide) (by decide)
    change H 10 11=(A 10 11+H 10 12)/10 at eqn
    have bit := (existingRemainingTraceHighBits tr) 10 12
    omega
  have h10 : H 10 10=1 := by
    have eqn := (existingRemainingTraceHigh tr) 10 10 (by decide) (by decide)
    rw [c,h11] at eqn
    exact eqn
  have h9 : H 10 9=0 := by
    have eqn := (existingRemainingTraceHigh tr) 10 9 (by decide) (by decide)
    rw [b,h10] at eqn
    exact eqn
  have h8 : H 10 8=1 := by
    have eqn := (existingRemainingTraceHigh tr) 10 8 (by decide) (by decide)
    rw [a,h9] at eqn
    exact eqn
  refine ⟨?_,?_,?_,?_,?_⟩
  · have eqn := (existingRemainingTraceStep tr) 10 (by decide) (by decide) 8 (by decide) (by decide)
    change A 11 8=(A 10 8+L 10 8)%10+(A 10 7+H 10 8)%10 at eqn
    rw [a,l8,(existingRemainingTraceEvenBulk tr).2.1,h8] at eqn
    exact eqn
  · have eqn := (existingRemainingTraceStep tr) 10 (by decide) (by decide) 9 (by decide) (by decide)
    change A 11 9=(A 10 9+L 10 9)%10+(A 10 8+H 10 9)%10 at eqn
    rw [b,l9,a,h9] at eqn
    exact eqn
  · have eqn := (existingRemainingTraceStep tr) 10 (by decide) (by decide) 10 (by decide) (by decide)
    change A 11 10=(A 10 10+L 10 10)%10+(A 10 9+H 10 10)%10 at eqn
    rw [c,l10,b,h10] at eqn
    exact eqn
  · have eqn := (existingRemainingTraceStep tr) 10 (by decide) (by decide) 11 (by decide) (by decide)
    change A 11 11=(A 10 11+L 10 11)%10+(A 10 10+H 10 11)%10 at eqn
    rw [l11,c,h11] at eqn
    omega
  · have eqn := (existingRemainingTraceStep tr) 10 (by decide) (by decide) 11 (by decide) (by decide)
    change A 11 11=(A 10 11+L 10 11)%10+(A 10 10+H 10 11)%10 at eqn
    rw [l11,c,h11] at eqn
    omega

private theorem six_clock_11
    (A L H : Nat → Nat → Nat) (tr : existingRemainingPrefixTrace A L H)
    (a : A 11 8=5) (b : A 11 9=10) (c : A 11 10=8)
    (d0 : 11≤A 11 11) (d1 : A 11 11≤12) :
    A 12 8=12 ∧ A 12 9=0 ∧ A 12 10=18 ∧
      2≤A 12 11 ∧ A 12 11≤5 := by
  have l8 : L 11 8=1 := (existingRemainingTraceLeftLow tr).2.2.2.1
  have l9 : L 11 9=0 := by
    have eqn := (existingRemainingTraceLow tr) 11 8 (by decide) (by decide)
    rw [a,l8] at eqn
    exact eqn
  have l10 : L 11 10=1 := by
    have eqn := (existingRemainingTraceLow tr) 11 9 (by decide) (by decide)
    rw [b,l9] at eqn
    exact eqn
  have l11 : L 11 11=0 := by
    have eqn := (existingRemainingTraceLow tr) 11 10 (by decide) (by decide)
    rw [c,l10] at eqn
    exact eqn
  have h11 : H 11 11=1 := by
    have eqn := (existingRemainingTraceHigh tr) 11 11 (by decide) (by decide)
    change H 11 11=(A 11 11+H 11 12)/10 at eqn
    have bit := (existingRemainingTraceHighBits tr) 11 12
    omega
  have h10 : H 11 10=0 := by
    have eqn := (existingRemainingTraceHigh tr) 11 10 (by decide) (by decide)
    rw [c,h11] at eqn
    exact eqn
  have h9 : H 11 9=1 := by
    have eqn := (existingRemainingTraceHigh tr) 11 9 (by decide) (by decide)
    rw [b,h10] at eqn
    exact eqn
  refine ⟨?_,?_,?_,?_,?_⟩
  · have eqn := (existingRemainingTraceStep tr) 11 (by decide) (by decide) 8 (by decide) (by decide)
    change A 12 8=(A 11 8+L 11 8)%10+(A 11 8+H 11 9)%10 at eqn
    rw [a,l8,h9] at eqn
    exact eqn
  · have eqn := (existingRemainingTraceStep tr) 11 (by decide) (by decide) 9 (by decide) (by decide)
    change A 12 9=(A 11 9+L 11 9)%10+(A 11 9+H 11 10)%10 at eqn
    rw [b,l9,h10] at eqn
    exact eqn
  · have eqn := (existingRemainingTraceStep tr) 11 (by decide) (by decide) 10 (by decide) (by decide)
    change A 12 10=(A 11 10+L 11 10)%10+(A 11 10+H 11 11)%10 at eqn
    rw [c,l10,h11] at eqn
    exact eqn
  · have eqn := (existingRemainingTraceStep tr) 11 (by decide) (by decide) 11 (by decide) (by decide)
    change A 12 11=(A 11 11+L 11 11)%10+(A 11 11+H 11 12)%10 at eqn
    rw [l11] at eqn
    have bit := (existingRemainingTraceHighBits tr) 11 12
    omega
  · have eqn := (existingRemainingTraceStep tr) 11 (by decide) (by decide) 11 (by decide) (by decide)
    change A 12 11=(A 11 11+L 11 11)%10+(A 11 11+H 11 12)%10 at eqn
    rw [l11] at eqn
    have bit := (existingRemainingTraceHighBits tr) 11 12
    omega

private theorem six_clock_12
    (A L H : Nat → Nat → Nat) (tr : existingRemainingPrefixTrace A L H)
    (a : A 12 8=12) (b : A 12 9=0) (c : A 12 10=18) :
    A 13 8=3 ∧ A 13 9=3 ∧ A 13 10=9 ∧ H 13 9=0 := by
  have l8 : L 12 8=0 := (existingRemainingTraceLeftLow tr).2.2.2.2
  have l9 : L 12 9=1 := by
    have eqn := (existingRemainingTraceLow tr) 12 8 (by decide) (by decide)
    rw [a,l8] at eqn
    exact eqn
  have l10 : L 12 10=0 := by
    have eqn := (existingRemainingTraceLow tr) 12 9 (by decide) (by decide)
    rw [b,l9] at eqn
    exact eqn
  have h10 : H 12 10=1 := by
    have eqn := (existingRemainingTraceHigh tr) 12 10 (by decide) (by decide)
    change H 12 10=(A 12 10+H 12 11)/10 at eqn
    have bit := (existingRemainingTraceHighBits tr) 12 11
    rw [c] at eqn
    omega
  have h9 : H 12 9=0 := by
    have eqn := (existingRemainingTraceHigh tr) 12 9 (by decide) (by decide)
    rw [b,h10] at eqn
    exact eqn
  have h8 : H 12 8=1 := by
    have eqn := (existingRemainingTraceHigh tr) 12 8 (by decide) (by decide)
    rw [a,h9] at eqn
    exact eqn
  have out8 : A 13 8=3 := by
    have eqn := (existingRemainingTraceStep tr) 12 (by decide) (by decide) 8 (by decide) (by decide)
    change A 13 8=(A 12 8+L 12 8)%10+(A 12 7+H 12 8)%10 at eqn
    rw [a,l8,(existingRemainingTraceEvenBulk tr).2.2,h8] at eqn
    exact eqn
  have out9 : A 13 9=3 := by
    have eqn := (existingRemainingTraceStep tr) 12 (by decide) (by decide) 9 (by decide) (by decide)
    change A 13 9=(A 12 9+L 12 9)%10+(A 12 8+H 12 9)%10 at eqn
    rw [b,l9,a,h9] at eqn
    exact eqn
  have out10 : A 13 10=9 := by
    have eqn := (existingRemainingTraceStep tr) 12 (by decide) (by decide) 10 (by decide) (by decide)
    change A 13 10=(A 12 10+L 12 10)%10+(A 12 9+H 12 10)%10 at eqn
    rw [c,l10,b,h10] at eqn
    exact eqn
  refine ⟨out8,out9,out10,?_⟩
  have eqn := (existingRemainingTraceHigh tr) 13 9 (by decide) (by decide)
  change H 13 9=(A 13 9+H 13 10)/10 at eqn
  have bit := (existingRemainingTraceHighBits tr) 13 10
  rw [out9] at eqn
  omega

private theorem sixteen_clock_8
    (A L H : Nat → Nat → Nat) (tr : existingRemainingPrefixTrace A L H)
    (a : A 8 8=15) (b : A 8 9=16) (c : A 8 10=18)
    (d0 : 18≤A 8 11) (d1 : A 8 11≤18) :
    A 9 8=6 ∧ A 9 9=13 ∧ A 9 10=16 ∧
      18≤A 9 11 ∧ A 9 11≤18 := by
  have l8 : L 8 8=0 := (existingRemainingTraceLeftLow tr).1
  have l9 : L 8 9=1 := by
    have eqn := (existingRemainingTraceLow tr) 8 8 (by decide) (by decide)
    rw [a,l8] at eqn
    exact eqn
  have l10 : L 8 10=1 := by
    have eqn := (existingRemainingTraceLow tr) 8 9 (by decide) (by decide)
    rw [b,l9] at eqn
    exact eqn
  have l11 : L 8 11=1 := by
    have eqn := (existingRemainingTraceLow tr) 8 10 (by decide) (by decide)
    rw [c,l10] at eqn
    exact eqn
  have h11 : H 8 11=1 := by
    have eqn := (existingRemainingTraceHigh tr) 8 11 (by decide) (by decide)
    change H 8 11=(A 8 11+H 8 12)/10 at eqn
    have bit := (existingRemainingTraceHighBits tr) 8 12
    omega
  have h10 : H 8 10=1 := by
    have eqn := (existingRemainingTraceHigh tr) 8 10 (by decide) (by decide)
    rw [c,h11] at eqn
    exact eqn
  have h9 : H 8 9=1 := by
    have eqn := (existingRemainingTraceHigh tr) 8 9 (by decide) (by decide)
    rw [b,h10] at eqn
    exact eqn
  have h8 : H 8 8=1 := by
    have eqn := (existingRemainingTraceHigh tr) 8 8 (by decide) (by decide)
    rw [a,h9] at eqn
    exact eqn
  refine ⟨?_,?_,?_,?_,?_⟩
  · have eqn := (existingRemainingTraceStep tr) 8 (by decide) (by decide) 8 (by decide) (by decide)
    change A 9 8=(A 8 8+L 8 8)%10+(A 8 7+H 8 8)%10 at eqn
    rw [a,l8,(existingRemainingTraceEvenBulk tr).1,h8] at eqn
    exact eqn
  · have eqn := (existingRemainingTraceStep tr) 8 (by decide) (by decide) 9 (by decide) (by decide)
    change A 9 9=(A 8 9+L 8 9)%10+(A 8 8+H 8 9)%10 at eqn
    rw [b,l9,a,h9] at eqn
    exact eqn
  · have eqn := (existingRemainingTraceStep tr) 8 (by decide) (by decide) 10 (by decide) (by decide)
    change A 9 10=(A 8 10+L 8 10)%10+(A 8 9+H 8 10)%10 at eqn
    rw [c,l10,b,h10] at eqn
    exact eqn
  · have eqn := (existingRemainingTraceStep tr) 8 (by decide) (by decide) 11 (by decide) (by decide)
    change A 9 11=(A 8 11+L 8 11)%10+(A 8 10+H 8 11)%10 at eqn
    rw [l11,c,h11] at eqn
    omega
  · have eqn := (existingRemainingTraceStep tr) 8 (by decide) (by decide) 11 (by decide) (by decide)
    change A 9 11=(A 8 11+L 8 11)%10+(A 8 10+H 8 11)%10 at eqn
    rw [l11,c,h11] at eqn
    omega

private theorem sixteen_clock_9
    (A L H : Nat → Nat → Nat) (tr : existingRemainingPrefixTrace A L H)
    (a : A 9 8=6) (b : A 9 9=13) (c : A 9 10=16)
    (d0 : 18≤A 9 11) (d1 : A 9 11≤18) :
    A 10 8=14 ∧ A 10 9=7 ∧ A 10 10=14 ∧
      17≤A 10 11 ∧ A 10 11≤18 := by
  have l8 : L 9 8=1 := (existingRemainingTraceLeftLow tr).2.1
  have l9 : L 9 9=0 := by
    have eqn := (existingRemainingTraceLow tr) 9 8 (by decide) (by decide)
    rw [a,l8] at eqn
    exact eqn
  have l10 : L 9 10=1 := by
    have eqn := (existingRemainingTraceLow tr) 9 9 (by decide) (by decide)
    rw [b,l9] at eqn
    exact eqn
  have l11 : L 9 11=1 := by
    have eqn := (existingRemainingTraceLow tr) 9 10 (by decide) (by decide)
    rw [c,l10] at eqn
    exact eqn
  have h11 : H 9 11=1 := by
    have eqn := (existingRemainingTraceHigh tr) 9 11 (by decide) (by decide)
    change H 9 11=(A 9 11+H 9 12)/10 at eqn
    have bit := (existingRemainingTraceHighBits tr) 9 12
    omega
  have h10 : H 9 10=1 := by
    have eqn := (existingRemainingTraceHigh tr) 9 10 (by decide) (by decide)
    rw [c,h11] at eqn
    exact eqn
  have h9 : H 9 9=1 := by
    have eqn := (existingRemainingTraceHigh tr) 9 9 (by decide) (by decide)
    rw [b,h10] at eqn
    exact eqn
  refine ⟨?_,?_,?_,?_,?_⟩
  · have eqn := (existingRemainingTraceStep tr) 9 (by decide) (by decide) 8 (by decide) (by decide)
    change A 10 8=(A 9 8+L 9 8)%10+(A 9 8+H 9 9)%10 at eqn
    rw [a,l8,h9] at eqn
    exact eqn
  · have eqn := (existingRemainingTraceStep tr) 9 (by decide) (by decide) 9 (by decide) (by decide)
    change A 10 9=(A 9 9+L 9 9)%10+(A 9 9+H 9 10)%10 at eqn
    rw [b,l9,h10] at eqn
    exact eqn
  · have eqn := (existingRemainingTraceStep tr) 9 (by decide) (by decide) 10 (by decide) (by decide)
    change A 10 10=(A 9 10+L 9 10)%10+(A 9 10+H 9 11)%10 at eqn
    rw [c,l10,h11] at eqn
    exact eqn
  · have eqn := (existingRemainingTraceStep tr) 9 (by decide) (by decide) 11 (by decide) (by decide)
    change A 10 11=(A 9 11+L 9 11)%10+(A 9 11+H 9 12)%10 at eqn
    rw [l11] at eqn
    have bit := (existingRemainingTraceHighBits tr) 9 12
    omega
  · have eqn := (existingRemainingTraceStep tr) 9 (by decide) (by decide) 11 (by decide) (by decide)
    change A 10 11=(A 9 11+L 9 11)%10+(A 9 11+H 9 12)%10 at eqn
    rw [l11] at eqn
    have bit := (existingRemainingTraceHighBits tr) 9 12
    omega

private theorem sixteen_clock_10
    (A L H : Nat → Nat → Nat) (tr : existingRemainingPrefixTrace A L H)
    (a : A 10 8=14) (b : A 10 9=7) (c : A 10 10=14)
    (d0 : 17≤A 10 11) (d1 : A 10 11≤18) :
    A 11 8=5 ∧ A 11 9=12 ∧ A 11 10=12 ∧
      13≤A 11 11 ∧ A 11 11≤14 := by
  have l8 : L 10 8=0 := (existingRemainingTraceLeftLow tr).2.2.1
  have l9 : L 10 9=1 := by
    have eqn := (existingRemainingTraceLow tr) 10 8 (by decide) (by decide)
    rw [a,l8] at eqn
    exact eqn
  have l10 : L 10 10=0 := by
    have eqn := (existingRemainingTraceLow tr) 10 9 (by decide) (by decide)
    rw [b,l9] at eqn
    exact eqn
  have l11 : L 10 11=1 := by
    have eqn := (existingRemainingTraceLow tr) 10 10 (by decide) (by decide)
    rw [c,l10] at eqn
    exact eqn
  have h11 : H 10 11=1 := by
    have eqn := (existingRemainingTraceHigh tr) 10 11 (by decide) (by decide)
    change H 10 11=(A 10 11+H 10 12)/10 at eqn
    have bit := (existingRemainingTraceHighBits tr) 10 12
    omega
  have h10 : H 10 10=1 := by
    have eqn := (existingRemainingTraceHigh tr) 10 10 (by decide) (by decide)
    rw [c,h11] at eqn
    exact eqn
  have h9 : H 10 9=0 := by
    have eqn := (existingRemainingTraceHigh tr) 10 9 (by decide) (by decide)
    rw [b,h10] at eqn
    exact eqn
  have h8 : H 10 8=1 := by
    have eqn := (existingRemainingTraceHigh tr) 10 8 (by decide) (by decide)
    rw [a,h9] at eqn
    exact eqn
  refine ⟨?_,?_,?_,?_,?_⟩
  · have eqn := (existingRemainingTraceStep tr) 10 (by decide) (by decide) 8 (by decide) (by decide)
    change A 11 8=(A 10 8+L 10 8)%10+(A 10 7+H 10 8)%10 at eqn
    rw [a,l8,(existingRemainingTraceEvenBulk tr).2.1,h8] at eqn
    exact eqn
  · have eqn := (existingRemainingTraceStep tr) 10 (by decide) (by decide) 9 (by decide) (by decide)
    change A 11 9=(A 10 9+L 10 9)%10+(A 10 8+H 10 9)%10 at eqn
    rw [b,l9,a,h9] at eqn
    exact eqn
  · have eqn := (existingRemainingTraceStep tr) 10 (by decide) (by decide) 10 (by decide) (by decide)
    change A 11 10=(A 10 10+L 10 10)%10+(A 10 9+H 10 10)%10 at eqn
    rw [c,l10,b,h10] at eqn
    exact eqn
  · have eqn := (existingRemainingTraceStep tr) 10 (by decide) (by decide) 11 (by decide) (by decide)
    change A 11 11=(A 10 11+L 10 11)%10+(A 10 10+H 10 11)%10 at eqn
    rw [l11,c,h11] at eqn
    omega
  · have eqn := (existingRemainingTraceStep tr) 10 (by decide) (by decide) 11 (by decide) (by decide)
    change A 11 11=(A 10 11+L 10 11)%10+(A 10 10+H 10 11)%10 at eqn
    rw [l11,c,h11] at eqn
    omega

private theorem sixteen_clock_11
    (A L H : Nat → Nat → Nat) (tr : existingRemainingPrefixTrace A L H)
    (a : A 11 8=5) (b : A 11 9=12) (c : A 11 10=12)
    (d0 : 13≤A 11 11) (d1 : A 11 11≤14) :
    A 12 8=12 ∧ A 12 9=5 ∧ A 12 10=6 ∧
      7≤A 12 11 ∧ A 12 11≤10 := by
  have l8 : L 11 8=1 := (existingRemainingTraceLeftLow tr).2.2.2.1
  have l9 : L 11 9=0 := by
    have eqn := (existingRemainingTraceLow tr) 11 8 (by decide) (by decide)
    rw [a,l8] at eqn
    exact eqn
  have l10 : L 11 10=1 := by
    have eqn := (existingRemainingTraceLow tr) 11 9 (by decide) (by decide)
    rw [b,l9] at eqn
    exact eqn
  have l11 : L 11 11=1 := by
    have eqn := (existingRemainingTraceLow tr) 11 10 (by decide) (by decide)
    rw [c,l10] at eqn
    exact eqn
  have h11 : H 11 11=1 := by
    have eqn := (existingRemainingTraceHigh tr) 11 11 (by decide) (by decide)
    change H 11 11=(A 11 11+H 11 12)/10 at eqn
    have bit := (existingRemainingTraceHighBits tr) 11 12
    omega
  have h10 : H 11 10=1 := by
    have eqn := (existingRemainingTraceHigh tr) 11 10 (by decide) (by decide)
    rw [c,h11] at eqn
    exact eqn
  have h9 : H 11 9=1 := by
    have eqn := (existingRemainingTraceHigh tr) 11 9 (by decide) (by decide)
    rw [b,h10] at eqn
    exact eqn
  refine ⟨?_,?_,?_,?_,?_⟩
  · have eqn := (existingRemainingTraceStep tr) 11 (by decide) (by decide) 8 (by decide) (by decide)
    change A 12 8=(A 11 8+L 11 8)%10+(A 11 8+H 11 9)%10 at eqn
    rw [a,l8,h9] at eqn
    exact eqn
  · have eqn := (existingRemainingTraceStep tr) 11 (by decide) (by decide) 9 (by decide) (by decide)
    change A 12 9=(A 11 9+L 11 9)%10+(A 11 9+H 11 10)%10 at eqn
    rw [b,l9,h10] at eqn
    exact eqn
  · have eqn := (existingRemainingTraceStep tr) 11 (by decide) (by decide) 10 (by decide) (by decide)
    change A 12 10=(A 11 10+L 11 10)%10+(A 11 10+H 11 11)%10 at eqn
    rw [c,l10,h11] at eqn
    exact eqn
  · have eqn := (existingRemainingTraceStep tr) 11 (by decide) (by decide) 11 (by decide) (by decide)
    change A 12 11=(A 11 11+L 11 11)%10+(A 11 11+H 11 12)%10 at eqn
    rw [l11] at eqn
    have bit := (existingRemainingTraceHighBits tr) 11 12
    omega
  · have eqn := (existingRemainingTraceStep tr) 11 (by decide) (by decide) 11 (by decide) (by decide)
    change A 12 11=(A 11 11+L 11 11)%10+(A 11 11+H 11 12)%10 at eqn
    rw [l11] at eqn
    have bit := (existingRemainingTraceHighBits tr) 11 12
    omega

private theorem sixteen_clock_12
    (A L H : Nat → Nat → Nat) (tr : existingRemainingPrefixTrace A L H)
    (a : A 12 8=12) (b : A 12 9=5) (c : A 12 10=6) :
    A 13 8=3 ∧ A 13 9=8 ∧ A 13 10=11 ∧ H 13 9=0 := by
  have l8 : L 12 8=0 := (existingRemainingTraceLeftLow tr).2.2.2.2
  have l9 : L 12 9=1 := by
    have eqn := (existingRemainingTraceLow tr) 12 8 (by decide) (by decide)
    rw [a,l8] at eqn
    exact eqn
  have l10 : L 12 10=0 := by
    have eqn := (existingRemainingTraceLow tr) 12 9 (by decide) (by decide)
    rw [b,l9] at eqn
    exact eqn
  have h10 : H 12 10=0 := by
    have eqn := (existingRemainingTraceHigh tr) 12 10 (by decide) (by decide)
    change H 12 10=(A 12 10+H 12 11)/10 at eqn
    have bit := (existingRemainingTraceHighBits tr) 12 11
    rw [c] at eqn
    omega
  have h9 : H 12 9=0 := by
    have eqn := (existingRemainingTraceHigh tr) 12 9 (by decide) (by decide)
    rw [b,h10] at eqn
    exact eqn
  have h8 : H 12 8=1 := by
    have eqn := (existingRemainingTraceHigh tr) 12 8 (by decide) (by decide)
    rw [a,h9] at eqn
    exact eqn
  have out8 : A 13 8=3 := by
    have eqn := (existingRemainingTraceStep tr) 12 (by decide) (by decide) 8 (by decide) (by decide)
    change A 13 8=(A 12 8+L 12 8)%10+(A 12 7+H 12 8)%10 at eqn
    rw [a,l8,(existingRemainingTraceEvenBulk tr).2.2,h8] at eqn
    exact eqn
  have out9 : A 13 9=8 := by
    have eqn := (existingRemainingTraceStep tr) 12 (by decide) (by decide) 9 (by decide) (by decide)
    change A 13 9=(A 12 9+L 12 9)%10+(A 12 8+H 12 9)%10 at eqn
    rw [b,l9,a,h9] at eqn
    exact eqn
  have out10 : A 13 10=11 := by
    have eqn := (existingRemainingTraceStep tr) 12 (by decide) (by decide) 10 (by decide) (by decide)
    change A 13 10=(A 12 10+L 12 10)%10+(A 12 9+H 12 10)%10 at eqn
    rw [c,l10,b,h10] at eqn
    exact eqn
  refine ⟨out8,out9,out10,?_⟩
  have eqn := (existingRemainingTraceHigh tr) 13 9 (by decide) (by decide)
  change H 13 9=(A 13 9+H 13 10)/10 at eqn
  have bit := (existingRemainingTraceHighBits tr) 13 10
  rw [out9] at eqn
  omega

theorem returning_phase_eight_seven_seventeen_eighteen_pair_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (ha : cell (fullRow k R 8) 8=7)
    (hb : cell (fullRow k R 8) 9=17)
    (hc : cell (fullRow k R 8) 10=18)
    (hd : cell (fullRow k R 8) 11=18) : False := by
  have tr := existingRemainingActualPrefixTrace k R hk h hw
  have row9 := seventeen_phase_eight _ _ _ tr ha hb hc hd
  have row10 := existingRemainingNinePrefix _ _ _ tr
    row9.1 row9.2.1 row9.2.2.1 row9.2.2.2
  have row11 := existingRemainingTenPrefix _ _ _ tr
    row10.1 row10.2.1 row10.2.2.1 row10.2.2.2.1 row10.2.2.2.2
  have row12 := existingRemainingElevenPrefix _ _ _ tr
    row11.1 row11.2.1 row11.2.2.1 row11.2.2.2.1 row11.2.2.2.2
  have row13 := existingRemainingTwelvePrefix _ _ _ tr
    row12.1 row12.2.1 row12.2.2.1 row12.2.2.2.1 row12.2.2.2.2
  have crop := returning_first_cap_before_crop_profile k R hk h (by omega)
  rcases crop.2.2.2.1 with three | seven
  · have first := row13.1
    omega
  · have reverse_zero := row13.2.2
    omega

theorem returning_phase_eight_fifteen_prefix_late_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (ha : cell (fullRow k R 8) 8=15)
    (hb : cell (fullRow k R 8) 9=6 ∨ cell (fullRow k R 8) 9=16)
    (hc : cell (fullRow k R 8) 10=18)
    (hd : cell (fullRow k R 8) 11=18) :
    (cell (fullRow k R 8) 9=6 ∧
      cell (fullRow k R 11) 8=5 ∧ cell (fullRow k R 11) 9=10 ∧
      cell (fullRow k R 13) 8=3 ∧ cell (fullRow k R 13) 9=3 ∧
      cell (fullRow k R 13) 10=9 ∧
      highAt (fullRow k R 13) (rightFrameAt 13).highIn 9=0) ∨
    (cell (fullRow k R 8) 9=16 ∧
      cell (fullRow k R 11) 8=5 ∧ cell (fullRow k R 11) 9=12 ∧
      cell (fullRow k R 13) 8=3 ∧ cell (fullRow k R 13) 9=8 ∧
      cell (fullRow k R 13) 10=11 ∧
      highAt (fullRow k R 13) (rightFrameAt 13).highIn 9=0) := by
  have tr := existingRemainingActualPrefixTrace k R hk h hw
  rcases hb with six | sixteen
  · have row9 := six_clock_8 _ _ _ tr ha six hc (by omega) (by omega)
    have row10 := six_clock_9 _ _ _ tr
      row9.1 row9.2.1 row9.2.2.1 row9.2.2.2.1 row9.2.2.2.2
    have row11 := six_clock_10 _ _ _ tr
      row10.1 row10.2.1 row10.2.2.1 row10.2.2.2.1 row10.2.2.2.2
    have row12 := six_clock_11 _ _ _ tr
      row11.1 row11.2.1 row11.2.2.1 row11.2.2.2.1 row11.2.2.2.2
    have row13 := six_clock_12 _ _ _ tr
      row12.1 row12.2.1 row12.2.2.1
    exact Or.inl ⟨six,row11.1,row11.2.1,
      row13.1,row13.2.1,row13.2.2.1,row13.2.2.2⟩
  · have row9 := sixteen_clock_8 _ _ _ tr ha sixteen hc (by omega) (by omega)
    have row10 := sixteen_clock_9 _ _ _ tr
      row9.1 row9.2.1 row9.2.2.1 row9.2.2.2.1 row9.2.2.2.2
    have row11 := sixteen_clock_10 _ _ _ tr
      row10.1 row10.2.1 row10.2.2.1 row10.2.2.2.1 row10.2.2.2.2
    have row12 := sixteen_clock_11 _ _ _ tr
      row11.1 row11.2.1 row11.2.2.1 row11.2.2.2.1 row11.2.2.2.2
    have row13 := sixteen_clock_12 _ _ _ tr
      row12.1 row12.2.1 row12.2.2.1
    exact Or.inr ⟨sixteen,row11.1,row11.2.1,
      row13.1,row13.2.1,row13.2.2.1,row13.2.2.2⟩

#print axioms returning_phase_eight_seven_seventeen_eighteen_pair_impossible
#print axioms returning_phase_eight_fifteen_prefix_late_profile
end NeutralNineCap.EightBulkPostSevenPrefixRestrictions
