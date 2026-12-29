import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. A concrete counterexample to the proposed all-width
elimination of the earlier010 arm with final outer columns [10,9].
This is a positive seed62521 example, not an occurrence claim for seed196.
The failed proposal omitted next-index low carries. No provider is reproved.
-/
namespace P196.Direct196Nongrowth.Earlier010TenNineCounterexample

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def sampleDigits : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 5
  | 3 => 2
  | 4 => 6
  | _ => 0

def sampleU : Nat → Nat
  | 0 => 7
  | 1 => 4
  | 2 => 10
  | 3 => 4
  | 4 => 7
  | _ => 0

def sampleV : Nat → Nat := nextColumns sampleU 5
def sampleR : Nat → Nat := nextColumns sampleV 5
def sampleG : Nat → Nat := nextColumns sampleR 6

private theorem sample_canonical : Canonical 62521 sampleDigits 5 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i hi
  have hCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem sample_admissible : Admissible 5 sampleU := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro i hi
    have hCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro i hi
    have hCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro i hi he
    have hCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · decide
    · omega
    · omega

/-- Every raw010 hypothesis, together with the final [10,9] head, is realized
by a canonical positive-seed row. The third final coefficient is1. -/
theorem actual_raw010_ten_nine_counterexample :
    Canonical 62521 sampleDigits 5 ∧
    (∀ i, i < 5 → columnSum sampleDigits 5 i = sampleU i) ∧
    Admissible 5 sampleU ∧ sampleU 0 = 7 ∧
    carry sampleU 5 = 0 ∧ carry sampleV 5 = 1 ∧ carry sampleR 6 = 0 ∧
    sampleG 0 = 10 ∧ sampleG 1 = 9 ∧ sampleG 2 = 1 := by
  refine ⟨sample_canonical, ?_, sample_admissible, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩
  intro i hi
  have hCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl <;> decide

/-- The corresponding literal reverse-and-add steps, independent of any
reachability assertion from196. -/
theorem sample_numeric_steps :
    step 62521 = 75047 ∧ step 75047 = 149104 ∧
    step 149104 = 551045 := by decide

#print axioms actual_raw010_ten_nine_counterexample
#print axioms sample_numeric_steps

end P196.Direct196Nongrowth.Earlier010TenNineCounterexample
